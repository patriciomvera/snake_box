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
private def s2749861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080144436) (lf 57349) (lf 57349)) (lf 1384489) (lf 15906513101) (lf 1728691)) (node (node (lf 92919001325703) (lf 16644751446) (lf 92919001325703) (lf 92919001325703)) (lf 35737416622121) (lf 1761367) (lf 3227943)) (node (lf 117108257235091) (lf 4094124085) (lf 69825364451415) (lf 3490145)) (node (lf 846764701413228684) (lf 125908377247941) (lf 136904835915977) (lf 117657945423896))) (node (node (node (lf 2483101701) (lf 117660629778496) (lf 2483101701) (lf 2483101701)) (lf 1044931881915957412) (lf 14027448463) (lf 1720444884832075870)) (node (node (lf 24740152582149) (lf 2031851) (lf 24740152582149) (lf 24740152582149)) (lf 11879686289) (lf 136903762043093) (lf 3375413)) (node (lf 1237015) (lf 864795044787617948) (lf 193520556818512) (lf 3309933)) (node (lf 123705863905425) (lf 98531217785703672605851654) (lf 876643) (lf 116558702215196))) (node (node (node (lf 4764803079) (lf 15301640259) (lf 4764803079) (lf 4764803079)) (lf 1532079) (lf 14027432137) (lf 3162371)) (node (lf 7674638256168252850316) (lf 1387141674136125460) (lf 136903761928345) (lf 3342661)) (node (lf 13745439023113) (lf 1441187619047702576) (lf 125909316706469) (lf 3416479)) (node (lf 29139809902597) (lf 57729259970569) (lf 69826438291503) (lf 1335363))) (node (node (node (lf 13745036271623) (lf 15772221512) (lf 13745036271623) (lf 13745036271623)) (lf 15906218125) (lf 14698602707) (lf 3457297)) (node (lf 29138736029715) (lf 12752142486) (lf 794701) (lf 3375445)) (node (lf 1269787) (lf 1859779) (lf 1071984270166999206) (lf 9664225296)) (node (lf 8412490009117514285188) (lf 12175328519692063703106) (lf 1941681) (lf 1335403)))) (node (node (node (node (lf 1106053) (lf 117659824472116) (lf 1106053) (lf 1106053)) (lf 57727649128457) (lf 1062963875027648652) (lf 2056315)) (node (node (lf 92918464454789) (lf 15033262176) (lf 92918464454789) (lf 92918464454789)) (lf 35737416572945) (lf 1540282755446259734) (lf 3408169)) (node (lf 86321931657349) (lf 4362575917) (lf 6376054863) (lf 3391845)) (node (lf 6375530511) (lf 7822338331541218279556) (lf 15638241481) (lf 10201423896))) (node (node (node (lf 4630683653) (lf 12885778496) (lf 4630683653) (lf 4630683653)) (lf 1044931881915941000) (lf 16040845519) (lf 17114816703)) (node (lf 112710479126669) (lf 1466419) (lf 123709622509721) (lf 3506485)) (node (lf 5838675991) (lf 4362592303) (lf 1859683) (lf 3309935)) (node (lf 303139) (lf 127008023060679) (lf 1925347) (lf 126454307012636))) (node (node (node (lf 4764917767) (lf 1925187) (lf 4764917767) (lf 4764917767)) (lf 1053944579064430754) (lf 15101206729) (lf 3227907)) (node (lf 1543675923) (lf 103915996995749) (lf 778331) (lf 3424585)) (node (lf 153933305790472) (lf 175926223011888) (lf 1044961022799544484) (lf 3359103)) (node (lf 55528894275589) (lf 12101532526851584983048) (lf 17114718439) (lf 14227767331))) (node (node (node (lf 13745036271621) (lf 123159530176596) (lf 13745036271621) (lf 13745036271621)) (lf 3288719375) (lf 1744981) (lf 3326229)) (node (lf 29139004497941) (lf 94905178124558541550665754) (lf 630813) (lf 3539285)) (node (lf 102814874558611) (lf 42336097181701) (lf 1908841) (lf 16644177936)) (node (lf 56628003282983) (lf 1925325) (lf 1071986469257216176) (lf 17046683683)))) (node (node (node (node (lf 1204359) (lf 12080472116) (lf 1204359) (lf 1204359)) (lf 10920940888539839889416) (lf 7449747535) (lf 17114816731)) (node (node (lf 110512261111941) (lf 15772450916) (lf 110512261111941) (lf 110512261111941)) (lf 11879702697) (lf 122609976533143) (lf 3522857)) (node (lf 117108257235077) (lf 106115557187765) (lf 123710025162959) (lf 3539301)) (node (lf 1288081174635429902) (lf 47834058006599) (lf 128108474212521) (lf 10469269532))) (node (node (node (lf 13221568645) (lf 13422362691) (lf 13221568645) (lf 13221568645)) (lf 385059) (lf 44535523123217) (lf 17114800353)) (node (lf 5301739535) (lf 12550840499) (lf 136904298930389) (lf 3375425)) (node (lf 10268893331) (lf 8523341871) (lf 1876069) (lf 3391859)) (node (lf 1351843) (lf 127008023044231) (lf 7315693613) (lf 139648446742556))) (node (node (node (lf 13355786375) (lf 2031811) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 1728595) (lf 3326211)) (node (lf 10134659219) (lf 99517749035156) (lf 14698569883) (lf 3162443)) (node (lf 119307280490633) (lf 1597507) (lf 13208364209916567371814) (lf 3506559)) (node (lf 99517145063557) (lf 119310502125705) (lf 17114718383) (lf 15033172003))) (node (node (node (lf 22541666230281) (lf 15772319828) (lf 22541666230281) (lf 22541666230281)) (lf 12819243183) (lf 119311307530389) (lf 3473689)) (node (lf 46732801155093) (lf 12819325083) (lf 69825498701915) (lf 3473751)) (node (lf 1286173) (lf 55531042021381) (lf 57731139051561) (lf 10939990040)) (node (lf 11745435815) (lf 1794243) (lf 811091) (lf 11274838056)))) (node (node (node (node (lf 1597587) (lf 12885450816) (lf 1597587) (lf 1597587)) (lf 128104447402149) (lf 7449862223) (lf 1007725)) (node (node (lf 7379382255801213173892) (lf 15772467302) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 97318390276241) (lf 999917878962077846) (lf 3309867)) (node (lf 117110136348821) (lf 106115557138589) (lf 1144037465621479630) (lf 3457383)) (node (lf 123705863938201) (lf 56629748359175) (lf 136904835670185) (lf 105563585773596))) (node (node (node (lf 13221666949) (lf 14362001475) (lf 13221666949) (lf 13221666949)) (lf 1417379) (lf 12396576851988690042896) (lf 2040033)) (node (lf 1187857) (lf 12550824083) (lf 136903762026649) (lf 3506497)) (node (lf 14429642899) (lf 17114325179) (lf 13134568224772871192612) (lf 3187075)) (node (lf 1351717) (lf 1646665) (lf 15906480301) (lf 12885426211))) (node (node (node (lf 11208417415) (lf 117661166649416) (lf 11208417415) (lf 11208417415)) (lf 12684992677) (lf 102157552558725185994768402) (lf 3547567)) (node (lf 14161207443) (lf 12819259543) (lf 745557) (lf 3293515)) (node (lf 972865490711134356) (lf 811075) (lf 128108608413863) (lf 9663963152)) (node (lf 125906229502117) (lf 8560226109437932765320) (lf 1958121) (lf 15435874339))) (node (node (node (lf 79791760605864921497911300) (lf 125358687682646) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819226767) (lf 118761551708308) (lf 3359007)) (node (lf 83418980732527781374738436) (lf 9224227824150620029082) (lf 6510338135) (lf 3318163)) (node (lf 103914386186381) (lf 125907840344261) (lf 128108608659625) (lf 10201096216)) (node (lf 11745419399) (lf 663629) (lf 2056419) (lf 15771959336))))) (node (node (node (node (node (lf 286725) (lf 13087703092) (lf 286725) (lf 286725)) (lf 26940786663461) (lf 15906480325) (lf 137454121795762)) (node (node (lf 110511187370119) (lf 139652339056726) (lf 110511187370119) (lf 110511187370119)) (lf 35737416622097) (lf 1540282755446358086) (lf 3309863)) (node (lf 99516339626131) (lf 35738221977645) (lf 6376087639) (lf 3514795)) (node (lf 846763051944411276) (lf 117111747289221) (lf 136904835915945) (lf 123155503644696))) (node (node (node (lf 4630585349) (lf 123158187999296) (lf 4630585349) (lf 4630585349)) (lf 8560081976655523119240) (lf 14966972615) (lf 1720444884832075838)) (node (node (lf 86321394720901) (lf 17046683755) (lf 86321394720901) (lf 86321394720901)) (lf 12953460905) (lf 119311441764505) (lf 3391797)) (node (lf 1677910035) (lf 1564735) (lf 15101321377) (lf 3211631)) (node (lf 123708011454617) (lf 118211393167559) (lf 1007723) (lf 117658213859356))) (node (node (node (lf 1543626759) (lf 15302418532) (lf 1543626759) (lf 1543626759)) (lf 1925295) (lf 114912724066449) (lf 3187075)) (node (lf 7674638256168252850312) (lf 1387137825643986964) (lf 8265118743802991411352) (lf 3227975)) (node (lf 1261021641035644936) (lf 175926223028284) (lf 128108474179749) (lf 3441021)) (node (lf 55528894308389) (lf 57729796874249) (lf 69826438094895) (lf 1597603))) (node (node (node (lf 22541666164743) (lf 16644636744) (lf 22541666164743) (lf 22541666164743)) (lf 1433647) (lf 14430134419) (lf 3522833)) (node (lf 46730922074131) (lf 11946737814) (lf 794653) (lf 3391829)) (node (lf 3959660571) (lf 1613893) (lf 1044962122311188646) (lf 13087408144)) (node (lf 8412526037914533249156) (lf 1695949) (lf 1908945) (lf 1925283)))) (node (node (node (node (lf 1204357) (lf 123157382692916) (lf 1204357) (lf 1204357)) (lf 10920688686960707141640) (lf 1695823) (lf 1040507)) (node (node (lf 110510650499205) (lf 15772418144) (lf 110510650499205) (lf 110510650499205)) (lf 11215841098488869093392) (lf 122610110881991) (lf 3424553)) (node (lf 99516339658901) (lf 4362575901) (lf 8523604055) (lf 3424613)) (node (lf 6375858199) (lf 8412634141899923931268) (lf 15638241449) (lf 15771828248))) (node (node (node (lf 4630814725) (lf 15772155968) (lf 4630814725) (lf 4630814725)) (lf 385069) (lf 14966972559) (lf 17114587327)) (node (lf 112711552966797) (lf 3959857203) (lf 136903762043081) (lf 3522869)) (node (lf 47830433718279) (lf 69823350956079) (lf 6913040483) (lf 3342703)) (node (lf 319523) (lf 118210990497927) (lf 2056427) (lf 10469859356))) (node (node (node (lf 9597689991) (lf 1597547) (lf 9597689991) (lf 9597689991)) (lf 1417261) (lf 123709085524113) (lf 3252619)) (node (lf 1812111379) (lf 103915996881045) (lf 745555) (lf 3457353)) (node (lf 153933305774088) (lf 12953575613) (lf 1062977070777794724) (lf 3383707)) (node (lf 88253503491431971867082756) (lf 12101532530700077023240) (lf 16040911055) (lf 14228414548))) (node (node (node (lf 22541666164741) (lf 125358553464916) (lf 22541666164741) (lf 22541666164741)) (lf 4228243495) (lf 5704818709) (lf 3375385)) (node (lf 46731190542357) (lf 12819341499) (lf 12839366270349736509468) (lf 3359063)) (node (lf 120407060603027) (lf 55531042054213) (lf 57731273498697) (lf 139647641436176)) (node (lf 56627600613383) (lf 1695939) (lf 1007715) (lf 17046986878)))) (node (node (node (node (lf 1335431) (lf 15772057652) (lf 1335431) (lf 1335431)) (lf 10920940892388331929608) (lf 5436465167) (lf 17114816699)) (node (node (lf 92919001391241) (lf 16644866148) (lf 92919001391241) (lf 92919001391241)) (lf 106114751783057) (lf 999917878962176198) (lf 3162411)) (node (lf 117110136316053) (lf 106115557187741) (lf 140202833862871) (lf 3359079)) (node (lf 1288081174635397134) (lf 56630151028807) (lf 16712016073) (lf 10940022812))) (node (node (node (lf 11074117765) (lf 13423370312) (lf 11074117765) (lf 11074117765)) (lf 876591) (lf 53331750412305) (lf 17114800321)) (node (lf 9961593105863934074886) (lf 12148170899) (lf 123709622493337) (lf 3408193)) (node (lf 10268893319) (lf 12953575611) (lf 13134568226422340206660) (lf 3506547)) (node (lf 1368227) (lf 7896134315035445444742) (lf 13429720636300764741676) (lf 11274616867))) (node (node (node (lf 10134610055) (lf 17046683715) (lf 10134610055) (lf 10134610055)) (lf 7315234853) (lf 5839167571) (lf 3350935)) (node (lf 12013707411) (lf 846776247694688404) (lf 16846119067) (lf 3195211)) (node (lf 119307817394313) (lf 565315) (lf 13208337187768711561254) (lf 3539327)) (node (lf 125906229469349) (lf 119311039013061) (lf 140203773452495) (lf 15033720928))) (node (node (node (lf 40133852274697) (lf 16644735060) (lf 40133852274697) (lf 40133852274697)) (lf 12819226791) (lf 117112149942421) (lf 3490073)) (node (lf 29139004465157) (lf 16845889723) (lf 6510338139) (lf 3490135)) (node (lf 1946378261) (lf 97926090784102505085681668) (lf 15638257893) (lf 92369177608216)) (node (lf 127005338443943) (lf 1925339) (lf 811059) (lf 116559507521576)))) (node (node (node (node (lf 873787397950718084) (lf 13087801408) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104984289447) (lf 7449731087) (lf 892989)) (node (node (lf 7379454313395251101828) (lf 16644882534) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879686313) (lf 999917328870719638) (lf 3326251)) (node (lf 117110136283269) (lf 106115557073053) (lf 1144036915530088654) (lf 3506535)) (node (lf 106113677893777) (lf 56630687948871) (lf 1925227) (lf 10469531676))) (node (node (node (lf 13221798021) (lf 14362894422) (lf 13221798021) (lf 13221798021)) (lf 1532077) (lf 12396644407632502292496) (lf 2040001)) (node (lf 10035389073414974177288) (lf 1482805) (lf 136904298930377) (lf 3522881)) (node (lf 14429642887) (lf 17114325167) (lf 13134568226422339960868) (lf 3219847)) (node (lf 29140078370853) (lf 44535120453701) (lf 1067481769849749676) (lf 12886237248))) (node (node (node (lf 13355901063) (lf 123158724870216) (lf 13355901063) (lf 13355901063)) (lf 11611185293) (lf 14430150867) (lf 3383707)) (node (lf 14161240211) (lf 12013854871) (lf 745501) (lf 3342667)) (node (lf 972861642219094152) (lf 1614019) (lf 127008828350631) (lf 10939924496)) (node (lf 125906229436549) (lf 8560262138234951729288) (lf 1958097) (lf 15436374118))) (node (node (node (lf 84122371432583) (lf 126458199326806) (lf 84122371432583) (lf 84122371432583)) (lf 16040583343) (lf 972894631594852500) (lf 3522847)) (node (lf 83418980840616371454885892) (lf 1548349) (lf 69825498701903) (lf 3375457)) (node (lf 88521223348365) (lf 125908377215173) (lf 16712016103) (lf 13087473688)) (node (lf 15503581351) (lf 630853) (lf 2056371) (lf 16644374568))))) (node (node (node (node (node (lf 286739) (lf 109963242962996) (lf 286739) (lf 286739)) (lf 22542605918217) (lf 13758931085) (lf 16712016089)) (node (node (lf 110512261111943) (lf 125359358771296) (lf 110512261111943) (lf 110512261111943)) (lf 35737416605737) (lf 1540282755446358038) (lf 3326247)) (node (lf 117108525670547) (lf 35738221977629) (lf 8523604059) (lf 3539297)) (node (lf 846764701413179532) (lf 125907840311429) (lf 128108608430249) (lf 125354526933016))) (node (node (node (lf 1409392645) (lf 125357211287616) (lf 1409392645) (lf 1409392645)) (lf 1044928033423917192) (lf 16040714439) (lf 1720444884831944766)) (node (node (lf 95117487743109) (lf 17047576702) (lf 95117487743109) (lf 95117487743109)) (lf 11879653521) (lf 123709622509769) (lf 3424565)) (node (lf 47830433718291) (lf 4362592315) (lf 15101272273) (lf 3244399)) (node (lf 1008911880453030032) (lf 127007486189767) (lf 1941739) (lf 123155772080156))) (node (node (node (lf 2617368583) (lf 15435874371) (lf 2617368583) (lf 2617368583)) (lf 1532067) (lf 15101206733) (lf 3195139)) (node (lf 7674638256168252833928) (lf 11363464594523139899412) (lf 9150593986187843141784) (lf 3375433)) (node (lf 1261021641035644936) (lf 1441187619047702576) (lf 1062977070778040516) (lf 3506557)) (node (lf 55528088969221) (lf 12101532530700077023300) (lf 13503516619794991923246) (lf 13422362659))) (node (node (node (lf 40133852209159) (lf 139651399532616) (lf 40133852209159) (lf 40133852209159)) (lf 3288719399) (lf 14698569875) (lf 3178773)) (node (lf 29139004465171) (lf 12752044182) (lf 696397) (lf 3473749)) (node (lf 6107144219) (lf 46734412161093) (lf 1071984270166769830) (lf 116557896908816)) (node (lf 8412526040113556504708) (lf 1679555) (lf 1908913) (lf 2031651)))) (node (node (node (node (lf 1335429) (lf 125356405981236) (lf 1335429) (lf 1335429)) (lf 10920940892388331929636) (lf 5436465223) (lf 1007675)) (node (node (lf 92919001325701) (lf 16644833376) (lf 92919001325701) (lf 92919001325701)) (lf 11215908654132681342992) (lf 122610110881943) (lf 3457321)) (node (lf 117108525703317) (lf 4094074925) (lf 8523604047) (lf 3457381)) (node (lf 1288081172219478030) (lf 8412670172895966150788) (lf 136904835899593) (lf 16644243480))) (node (node (node (lf 10000343173) (lf 16644571200) (lf 10000343173) (lf 10000343173)) (lf 368675) (lf 1712209) (lf 1148555359906676926)) (node (lf 918828892453707908) (lf 3557187603) (lf 136903762043033) (lf 3359035)) (node (lf 5838659603) (lf 8523358271) (lf 15504023779) (lf 3482023)) (node (lf 417827) (lf 127007083520135) (lf 1941613) (lf 15771861020))) (node (node (node (lf 10134560903) (lf 1925315) (lf 10134560903) (lf 10134560903)) (lf 3288703013) (lf 14027399313) (lf 3260675)) (node (lf 1812127763) (lf 103366241173668) (lf 16846151899) (lf 3490121)) (node (lf 119307280507029) (lf 12953575585) (lf 1892455) (lf 3408255)) (node (lf 99517413531813) (lf 12101532530700077006856) (lf 16040911023) (lf 14362001443))) (node (node (node (lf 40133852209157) (lf 126458065109076) (lf 40133852209157) (lf 40133852209157)) (lf 7449468967) (lf 1531270608053633044) (lf 3408153)) (node (lf 29138736029701) (lf 12685107355) (lf 1826911) (lf 3408215)) (node (lf 120409073885339) (lf 46734143692805) (lf 57731273498665) (lf 85772107743256)) (node (lf 10846892702916925472774) (lf 1794255) (lf 1007699) (lf 98967321215016)))) (node (node (node (node (lf 1597575) (lf 16644472884) (lf 1597575) (lf 1597575)) (lf 10920940892388331913224) (lf 6375989319) (lf 16846119099)) (node (node (lf 110511187435657) (lf 139653278580836) (lf 110511187435657) (lf 110511187435657)) (lf 12953460911) (lf 999917878962176150) (lf 3195179)) (node (lf 99516339626117) (lf 103916399665309) (lf 140202699612375) (lf 3408231)) (node (lf 88521223381137) (lf 56630687899719) (lf 16712016041) (lf 92369446043676))) (node (node (node (lf 13221601413) (lf 14227767363) (lf 13221601413) (lf 13221601413)) (lf 10994736881380318609442) (lf 53331750395977) (lf 2089185)) (node (lf 96216999387271) (lf 1532083) (lf 136903762026697) (lf 3440961)) (node (lf 118207768879239) (lf 12953575599) (lf 13134568226422340206628) (lf 3252619)) (node (lf 1466531) (lf 8486430125394151096454) (lf 15906676941) (lf 12080021539))) (node (node (node (lf 11208351879) (lf 17047249022) (lf 11208351879) (lf 11208351879)) (lf 11879686309) (lf 6107619411) (lf 3416479)) (node (lf 14161191059) (lf 103366241058964) (lf 1126021967331868826) (lf 3244363)) (node (lf 720660063086346376) (lf 581699) (lf 13208364209916567142438) (lf 83572547584016)) (node (lf 125905424130181) (lf 8560262142083443769540) (lf 9372022478413690945710) (lf 15301640227))) (node (node (node (lf 40134926016521) (lf 139652204838996) (lf 40134926016521) (lf 40134926016521)) (lf 11745419407) (lf 119311307415701) (lf 3522841)) (node (lf 46732801122309) (lf 12550824091) (lf 53332690001999) (lf 3539287)) (node (lf 88521223397517) (lf 97926681115943859833552900) (lf 136904835916005) (lf 98966247473176)) (node (lf 11342766215) (lf 1053962173398220994) (lf 679987) (lf 117659019165736)))) (node (node (node (node (lf 1089541) (lf 109964048269376) (lf 1089541) (lf 1089541)) (lf 128104447402121) (lf 14027448519) (lf 208915397443644)) (node (node (lf 7379454317793297612932) (lf 139653412798566) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 106114751766673) (lf 123709622509781) (lf 3178801)) (node (lf 6641530511650192507012) (lf 103915996946589) (lf 1843297) (lf 3539303)) (node (lf 123705863938193) (lf 56630687883271) (lf 893035) (lf 13087506460))) (node (node (node (lf 1105927) (lf 15033172035) (lf 1105927) (lf 1105927)) (lf 1925293) (lf 14027448521) (lf 1843393)) (node (lf 6493974569610265067656) (lf 29140480991253) (lf 123709622395033) (lf 3547567)) (node (lf 963853893275631750) (lf 1144019871287689390) (lf 128108474425541) (lf 3375485)) (node (lf 24741763391493) (lf 57729796874311) (lf 1957999) (lf 548899))) (node (node (node (lf 13356032135) (lf 125357748158536) (lf 13356032135) (lf 13356032135)) (lf 15906218149) (lf 14698586323) (lf 3178761)) (node (lf 7748434236364146507923) (lf 12819161239) (lf 794709) (lf 3178833)) (node (lf 972865490711134344) (lf 1630403) (lf 131407143297191) (lf 98965710602256)) (node (lf 6641602578041397330052) (lf 8560262142083443769480) (lf 1958065) (lf 876579))) (node (node (node (lf 92918464454791) (lf 14362173526) (lf 92918464454791) (lf 92918464454791)) (lf 8781505959783715618958) (lf 117112082825364) (lf 3227941)) (node (lf 86321931657363) (lf 35738222026805) (lf 6510338127) (lf 3408225)) (node (lf 720662262378037388) (lf 117111478853765) (lf 15638257865) (lf 109961363914776)) (node (lf 15503515783) (lf 893005) (lf 1859795) (lf 139649252048936))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116560312827956) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786647049) (lf 15906480269) (lf 16712007896)) (node (node (lf 84122371432581) (lf 126458870415456) (lf 84122371432581) (lf 84122371432581)) (lf 35737416605713) (lf 1540278906820018198) (lf 3375401)) (node (lf 117110136283283) (lf 4362575925) (lf 69825364418639) (lf 3375461)) (node (lf 4228046863) (lf 125908377182341) (lf 16712016101) (lf 126454038577176))) (node (node (node (lf 2483200005) (lf 126456722931776) (lf 2483200005) (lf 2483200005)) (lf 1044931881915957384) (lf 13893165199) (lf 1720444884026638398)) (node (node (lf 95118293082253) (lf 17047683198) (lf 95118293082253) (lf 95118293082253)) (lf 12953460881) (lf 136904298930391) (lf 3473717)) (node (lf 1677910023) (lf 69823350956091) (lf 1013431976446263456) (lf 3285391)) (node (lf 1335331) (lf 113812943986823) (lf 1958123) (lf 125354795368476))) (node (node (node (lf 2617434119) (lf 15436636262) (lf 2617434119) (lf 2617434119)) (lf 1925307) (lf 14027432081) (lf 3219847)) (node (lf 1204243) (lf 1387141674136010772) (lf 9150593986187708924056) (lf 3408201)) (node (lf 153933305790484) (lf 175926223028272) (lf 1062977070778040484) (lf 3539325)) (node (lf 55528894341157) (lf 12101424440460528091144) (lf 13503584176538449985582) (lf 13423108168))) (node (node (node (lf 40134925950983) (lf 117661971955796) (lf 40134925950983) (lf 40134925950983)) (lf 4228259887) (lf 8043744303020015894674) (lf 3277077)) (node (lf 46732801122323) (lf 104465551376534) (lf 696349) (lf 3490133)) (node (lf 10404369013426366930962) (lf 55530505183301) (lf 1071983720075411622) (lf 123154966773776)) (node (lf 1368103) (lf 1794253) (lf 1712305) (lf 2031779)))) (node (node (node (node (lf 1597573) (lf 126455917625396) (lf 1597573) (lf 1597573)) (lf 89464347790445215167578120) (lf 6376005711) (lf 8523833403)) (node (node (lf 110511187370117) (lf 139653010145376) (lf 110511187370117) (lf 110511187370117)) (lf 97318524493969) (lf 119311441649815) (lf 3506473)) (node (lf 99516071190661) (lf 4094074909) (lf 123710025195735) (lf 3506533)) (node (lf 1288081174635429910) (lf 1630279) (lf 136904835899561) (lf 139648178307096))) (node (node (node (lf 11074084997) (lf 139650862661696) (lf 11074084997) (lf 11074084997)) (lf 483373) (lf 53331750412361) (lf 2089209)) (node (lf 3154255887) (lf 1482931) (lf 123709622493385) (lf 3350935)) (node (lf 5838659591) (lf 8523341883) (lf 8634112179769926238370) (lf 3359091)) (node (lf 811043) (lf 127008023109831) (lf 7315693645) (lf 16644276252))) (node (node (node (lf 11208302727) (lf 2031683) (lf 11208302727) (lf 11208302727)) (lf 4094042157) (lf 15101206673) (lf 3293443)) (node (lf 5570224147) (lf 103366241173652) (lf 14967070875) (lf 3539273)) (node (lf 119307817394327) (lf 869299194305052832) (lf 13208364209916567371846) (lf 3441023)) (node (lf 125905692598437) (lf 119310502125765) (lf 17114718415) (lf 14362632278))) (node (node (node (lf 40134925950981) (lf 14227955796) (lf 40134925950981) (lf 40134925950981)) (lf 7449600047) (lf 119311307530437) (lf 3424537)) (node (lf 46730922074117) (lf 16845873339) (lf 53332690034775) (lf 3424599)) (node (lf 119859250946194) (lf 55530236715013) (lf 57731273269289) (lf 10200834072)) (node (lf 10847144907794593103878) (lf 1925327) (lf 1007667) (lf 105564391079976)))) (node (node (node (node (lf 1335443) (lf 139650057355316) (lf 1335443) (lf 1335443)) (lf 97318121824421) (lf 7449731143) (lf 1144052309766652090)) (node (node (lf 110512261243017) (lf 15435915366) (lf 110512261243017) (lf 110512261243017)) (lf 11879702673) (lf 972895731106496662) (lf 3244331)) (node (lf 117108525670533) (lf 106115557138605) (lf 140202699579599) (lf 3424615)) (node (lf 106113677893785) (lf 47833655336967) (lf 15638012073) (lf 98966515908636))) (node (node (node (lf 11074183301) (lf 14228676692) (lf 11074183301) (lf 11074183301)) (lf 1433773) (lf 53331750363153) (lf 2089153)) (node (lf 113261375774854) (lf 1466515) (lf 119311307448473) (lf 3473729)) (node (lf 14429659287) (lf 17114341567) (lf 13134550210374361710628) (lf 3449251)) (node (lf 1859747) (lf 8486466157489704943750) (lf 15906676909) (lf 12080930868))) (node (node (node (lf 13355835527) (lf 116561655005256) (lf 13355835527) (lf 13355835527)) (lf 12685025453) (lf 5839151123) (lf 3449251)) (node (lf 10403111059) (lf 12819259559) (lf 794715) (lf 3260747)) (node (lf 7969714099905612644488) (lf 680003) (lf 13208364209366475784230) (lf 85771570872336)) (node (lf 99517413499013) (lf 7969930299079227113608) (lf 1958125) (lf 15302156388))) (node (node (node (lf 40134926082057) (lf 123159664394326) (lf 40134926082057) (lf 40134926082057)) (lf 16040452263) (lf 118761551708356) (lf 3326235)) (node (lf 83417800140907063963435012) (lf 16845856923) (lf 69825498701911) (lf 3178845)) (node (lf 103914654638235) (lf 117111747322053) (lf 128108608659657) (lf 105563317338136)) (node (lf 15503532199) (lf 1679437) (lf 1666398938913718322) (lf 123156577386536)))) (node (node (node (node (lf 1409359877) (lf 116561118134336) (lf 1409359877) (lf 1409359877)) (lf 792726454291169416) (lf 14966989007) (lf 2089087)) (node (node (lf 1155085) (lf 2031723) (lf 1155085) (lf 1155085)) (lf 12953460909) (lf 119311441764553) (lf 3326257)) (node (lf 7822122132367603810436) (lf 864795044787683500) (lf 6510338129) (lf 3178861)) (node (lf 106113677861009) (lf 98530627489893313900199942) (lf 909419) (lf 109961632350236))) (node (node (node (lf 2617319431) (lf 15033983072) (lf 2617319431) (lf 2617319431)) (lf 1433763) (lf 15101206735) (lf 139654621561024)) (node (lf 7674638247921714299016) (lf 1387141674136125476) (lf 136904298930329) (lf 3178821)) (node (lf 1253401) (lf 1581121) (lf 130307497681093) (lf 3391869)) (node (lf 55528357437477) (lf 44535120437257) (lf 69826438291535) (lf 1597475))) (node (node (node (lf 1122313) (lf 126457259802696) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 14295916691) (lf 3293455)) (node (lf 1220629) (lf 12752142502) (lf 6510256157) (lf 3277139)) (node (lf 972865490711117960) (lf 1728707) (lf 1071984270166999238) (lf 105562780467216)) (node (lf 8412526040113757855906) (lf 8560262142083443753096) (lf 1941713) (lf 1925155))) (node (node (node (lf 110510650499207) (lf 15772336214) (lf 110510650499207) (lf 110510650499207)) (lf 1450033) (lf 118761551593620) (lf 3211559)) (node (lf 99516071190675) (lf 4362575931) (lf 8523620447) (lf 3440993)) (node (lf 846764701413228692) (lf 125907571875973) (lf 15638257833) (lf 116558433779736)) (node (lf 8486285992611741450374) (lf 14027432133) (lf 1859763) (lf 105565196386356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x120a454c3950905 0x1bfa455c39b09ea 0xb52456c66f0e6e 0x75e08a81d7063a) (w 0xb52457c2af05c1 0x1892458c11503a2 0x114c24248b38c16 0x22de2f68624916b)) (q (w 0x1222384c7410e11 0x524335865b0dd6 0x122245dc4f91173 0x145c24948bd89f2) (w 0x23063a586ea917f 0xf2424488c38d8a 0x1cfa462c3950ade 0x10140c148c78e82))) (q (q (w 0x18c03580069193 0x23362ff85609197 0x5f40c282ed02dd 0x233e460866a85db) (w 0x17d424248d1890a 0xe4082801a91a7 0x1d2246ac47708f2 0x236639e88d78e96)) (q (w 0x236e08d837d08f5 0x153a45ec1291179 0x12d440348dd8a56 0x207a46fc815100a) (w 0x2386416881d096a 0x238e25c84c110ad 0x238c43184b710e5 0x1df425a877e91cb)))) (q (q (q (w 0x216a473c8e50f1a 0x218a474c4c1097e 0x23a6474888d097a 0x1e343be84bb0f05) (w 0x1d2c37048e991d2 0x1d0435948eb8dd6 0x23be39d86d291db 0x1d24478c74b0df5)) (q (w 0x11b247ac52111e7 0x1cbc2fb48eb91d6 0x1cdc352472f8cb6 0x1c6439686f08d4b) (w 0x1b8e3a086e291ef 0x1baa47cc5910a89 0x1c0c38048f191e2 0x1a8a47dc6b90e03))) (q (q (w 0xea424b48fd91da 0x24062f6862091ff 0x11da481c7410df9 0x2244124490586ee) (w 0x241e0d881cd03a6 0x922484c74b0d61 0x44c3d0490b839a 0xddc23f490d8f2e)) (q (w 0x20540898872921f 0x205c08988749223 0x1a6437c86d89227 0x92248ac23507c2) (w 0xb8a48bc5a70ba2 0xacc167491983ea 0x6a48ec1071237 0xeac00d491f820e))))) (q (q (q (q (w 0x248e0e682d49243 0x1a6e11a86530d35 0xb82492c45b08f1 0x17cc29b4927856e) (w 0x42c08688069253 0xabc167490d921a 0xf6c1ff83dc9257 0x24be12a8248925b)) (q (w 0x6a498c7410d45 0x1aa2428c7e710a2 0x1b92499c6e70e06 0x14dc236870d0e5a) (w 0xddc082847e8dcb 0x24de0fb8564926b 0x92249cc1f105c9 0x24243a4493b8672))) (q (q (w 0xd2249fc347127b 0x1c0c373494191fa 0x24861ae89208dcf 0x1c1c4a1c74b0e25) (w 0x251e30082e2928b 0x8d24a4c5f508d9 0x10942ea46998d32 0x11940b584d48bab)) (q (w 0x1d2445b848489ab 0x6a4a5c65b0dd6 0x89a4a6c1330262 0x25324a7c5970546) (w 0x1a943a1494d90aa 0x1d0e39b87428d4b 0x220a48fc11b123d 0x45c23f49518c5e)))) (q (q (q (w 0x117c1fa801b06ee 0x20824a9c8d508ba 0x16b42f449558c76 0x25662a3886a92af) (w 0x21d246cc8d90c39 0x18bc3c7495b8c5e 0x257e31d881e92bb 0x56a476c8ed0e7d)) (q (w 0x4240af496181be 0x1a2c39b86b492c7 0x259e1bd854892cb 0x181a4b4c6150c05) (w 0x25b62ac896b896a 0x125401c80d10035 0x116c266847708f2 0xf84477872292df))) (q (q (w 0x116c46a48ef8b8a 0x1740d9835d0766 0x25c639b86ee91ab 0x156430349738e9e) (w 0x25de196834692eb 0x1bfc4bcc7370d91 0x25f629083cb12f7 0x1a5c4bfc7350c91)) (q (w 0x1cdc3454981800e 0x261619688b29307 0xf14362865b0e92 0x261e3c084f7071e) (w 0x261627b874f1309 0xf84003897f0da9 0x19c0378455019e 0x1bbc1e484830912)))))) (q (q (q (q (q (w 0x10d44c286570d92 0x1e243b7838f130e 0x25fe3c084f70ef2 0x22cc310832b0b89) (w 0x4bc00349878c16 0x18724c4c7790ede 0xac108498b8b5a 0x1b5432586491312)) (q (w 0x122422a80cf07c2 0x195c34586ef0906 0x79c21a83bf130a 0xefe27b87790f12) (w 0x8c1e589791309 0x1b541fd83e0931b 0x33c4c486490c96 0x263e3bc878908aa))) (q (q (w 0x264637786571309 0x2644241898f0911 0xe3c4bf83bf131a 0x82a1dfc78109ee) (w 0x148437f86570d16 0x5d406e497f8512 0x2fc08382b3015a 0x6c04e81dd0186)) (q (w 0x25fc3aa898f003a 0x17840dc84510242 0x152424184890b6e 0xd8c1e089910a8a) (w 0x79c0d9838f06ba 0x15c43c284f700ba 0x261a056c77d0ee6 0x1914323872311ea)))) (q (q (q (w 0x33c2414175800e 0x1224033806f02ea 0x195c36486ef078e 0x1dbc1c780ad130a) (w 0x13dc3be87790f12 0xbcc30b40678ee6 0x2b615b860305c2 0x19244c4801d0036)) (q (w 0x4841f086d50c96 0x1224228845508ae 0x261432b86ef0906 0x1dcc1df8067086a) (w 0x1e243c581b3071e 0xfb41f1877d0ef2 0xecc20e84270816 0x13dc30f805d06ba))) (q (q (w 0x18ec3bb81f70f02 0x25b44ba84a10a9a 0xb42033c5590ab6 0x17ac29a40cf9216) (w 0xefe15782d082eb 0x120a033c06712b9 0x13743bf43c189ee 0x14da033c0670bc3)) (q (w 0x23cc31246478386 0x1b2619684ff0a42 0x6a328c6530ca1 0x194e16781150206) (w 0x1bca3aac2b50c05 0x40c48d46f38e06 0x242e15a82488ee7 0x1a8a48dc7230b89))))) (q (q (q (q (w 0xdac40e49039206 0x16d42a2495d904a 0x23f647e834292db 0x184c12449758582) (w 0x2616476861c92ff 0x22ea4c3c3070692 0x262603b88bb8252 0x1c0c366498d8fda)) (q (w 0x263e1e5868f0d9b 0x25624c8c98910c9 0x1a8c15f81b90386 0xd242d686b30caa) (w 0x19d24c3c307130e 0x7dc3f946758cb2 0x15c44c782109327 0x192c3248006931f))) (q (q (w 0x265e2b883c8932b 0xe224ccc0710291 0x151c2f4803b07fe 0x267623089689337) (w 0x16dc2da824907ea 0x1dc4cb499f8b4a 0x268634d872a932f 0xb824d1c42d12ad)) (q (w 0x26960d981fb1216 0x7ec4d282d7133d 0xb5e2d285b70366 0xb324cdc99b0a89) (w 0xbcc301499f855e 0x1a4632c8690934f 0x1ffa4d4c1f30491 0x18ec41249ab8c76)))) (q (q (q (w 0x196632c86aa935b 0x20ba355c9810469 0x18bc41749818c76 0x26c63178816935f) (w 0x8d24d9c63b135d 0x1dc1e449b58d2e 0x26e636a83e0936f 0x9224ddc3110491)) (q (w 0x1e644dec31d062a 0xbbc06749bf9056 0x19b2067c5ab0bf6 0x1b1a351c6a30e82) (w 0xdc16749c18e12 0x271612c82ce9387 0x1b2a4e3c0f10585 0x272633886cb8e5a))) (q (q (w 0x18924e5c6b5068d 0x190400349cd8bde 0x26f432946418c86 0x3643014643855e) (w 0x1a36396868c8ca7 0x4a40a349cf8ce2 0x196c37588bc93a3 0x2756090848893a7)) (q (w 0x22ba4e3c659138d 0x25fa4ebc1210646 0x7ec321497f8b56 0x1cdc33746438366) (w 0xbe24edc6b513b3 0x22f444142f9856a 0x171419389a093bb 0x2686310862504de))))))) (q (q (q (q (q (q (w 0x277e0a586a30585 0xd24484c9090dd5 0x263e0e1898e93c3 0x12244ebc9d7116d) (w 0x13dc37587490782 0x190c271879493c7 0x7dc3fc805d06ba 0x279e1c3854893cb)) (q (w 0xd244f4c9db0291 0x216441089eb80ee 0x1dc4b2820a93db 0x27be41788650692) (w 0x23824f8c0770291 0x19ac35889f10692 0x27b44f789e30cb6 0x76c2dd85e904fe))) (q (q (w 0x22bc22f81210036 0xbbc175862d0c06 0x107421182490622 0xbec1d983e307de) (w 0x6e412c84a1096a 0xabc1df8607059e 0xd7448f89e503f6 0x1740f381b3071e)) (q (w 0x19c2ad855d0ab2 0x190c3d0431189ba 0xd7402e887109c6 0x2562188c31109ba) (w 0x3b40a546438372 0x1c465866f123f 0x192c37f86490cae 0x8d420886970a42)))) (q (q (q (w 0xcac4c382851342 0x15344598621064e 0x207c43788350f92 0x18bc43a860b0c76) (w 0x187413f89a28c97 0x1bec39e83490a42 0x4ac325466f8d62 0x120c24485f508ae)) (q (w 0x19bc32d86eb0e92 0x21d4183860b09ee 0x1fcc31d862f103e 0x15742ac838f03ee) (w 0xc4440380670ab6 0x263c435464b89ba 0xd742f4899b085a 0x842337c857071e))) (q (q (w 0x21aa34bc1c30ae2 0x524090869705ae 0x1cfc32a866d0d12 0x1dc0f385ad0c3a) (w 0x182c31d881f060e 0x82a16bc62f10ea 0x195c34586970c86 0x19bc13f83490d6a)) (q (w 0x18ec40f830705ae 0x15640f3835d00ee 0x201c033855b0aba 0xea442b83af0622) (w 0x264c26e864b10ce 0x12d44a942d789ba 0x1740d9835d0766 0xea425088d48c87))))) (q (q (q (q (w 0x23c429046438c86 0x27240a4464b8912 0xe944c4881c8cab 0xe3c27187990c86) (w 0x1fbc41582d700ce 0x190e31d882103ee 0x190c32bc4a10c0d 0x11fa321c2d70ab2)) (q (w 0x62c1a1466f870e 0xcb427f88b28317 0x1bac3a489dd0d17 0x264444146eb871e) (w 0x16b430e860b0ffa 0x1cf41a4827f0bd2 0xe3c375865b0d62 0xc1c0fb855d0ab2))) (q (q (w 0x19c1d783a5083a 0x1bae03b86968cb7 0x180a32dc62f0cb5 0x201239fc45f056e) (w 0xe3c32d8809131a 0xe941d7831100ce 0x1fba033c1f70c86 0x195c1d9431183ee)) (q (w 0x156416b806706ba 0xb5c2ac896b00ba 0xb5e25c860680cf 0x181a321c74b0d89) (w 0x5a419e465b895a 0x232e26086068e93 0xafa46ac74b0d0d 0x116c24a48f191fa)))) (q (q (q (w 0xbdc17a860291fb 0xfbc46583b285eb 0xcc448d42f786ba 0x1b4c31088b30e76) (w 0x135c39b83e10e9e 0x182c24486ef09c2 0x13fc26e883510de 0x254e196895e9237)) (q (w 0x1cd436a84e107c1 0x6c00e80070c92 0xf042288455015a 0x18943a787370dde) (w 0x21bc27f860b12a6 0x4b409087c9106a 0x6cc26e891b025e 0xbdc2ad838f0a9a))) (q (q (w 0xecc20583ed05ae 0x19c2ac86070982 0x219a056c05d06ba 0xb5c05682f789ba) (w 0x156432d80670ab2 0x25c424140ad80ce 0x192626e88748ab7 0x19c2ac80ad05ae)) (q (w 0x2b604b815e80cf 0x19a2acc2890691 0x137440340678c5e 0x1bbe18b89ba8dab) (w 0x1e8248dc2590641 0x100c2a3495389c6 0xd8c23f49598a92 0x262631c888e930f)))))) (q (q (q (q (q (w 0x116c23d498d80ce 0x2636317898c931f 0x2646285832d0c49 0x4f24c9c5930c0d) (w 0x12224cdc0170026 0x5124d1c3950a16 0x59448a49bb919e 0x8ec19e416582c6)) (q (w 0x14b42b149c9846e 0x2409e49dd8aea 0x96449549e38016 0x278c4cd81e303c2) (w 0x18743a1870a93cb 0x1d0e17583208e17 0xabc4e1c9c3133d 0x4e4231849693db))) (q (q (w 0x27ce09c885093df 0x27d6189831b0491 0xb324aec95d08d9 0x27de11d82b103c2) (w 0x27e602d805d05c5 0x27ee2df85c11229 0xf7a4fec5f10aa5 0x230c1e449ff8892)) (q (w 0x280e29685609403 0x7fa502c5810c0d 0x18044a382e104e6 0x2826027815c940f) (w 0x1c3a505c59310c1 0x1cb438c4a0d8e06 0x235646a87128e33 0x258a507c59310ad)))) (q (q (q (w 0x2bc0b24963811e 0x59619188b2815f 0x28460f3812105c5 0x562386c72d0e19) (w 0x181a509c15d005a 0xbac48d4a158aea 0xb7a48dc2d1059e 0xcdc16f4a1783f6)) (q (w 0x286e24e88fc9433 0x24ba50ec5bd0abd 0x44c23d492f84e2 0x19463288006943f) (w 0x288629685730ac5 0xcf2511c1fd05c5 0xcec49d4a2585d6 0x289e12083209277))) (q (q (w 0xb7a514c1db05a1 0x9cc171427784ee 0x2894515c2af115e 0x27141684a25915e) (w 0x28b631a88a6938b 0x1aea517c2ef0c05 0x1d4c1a286bb8d7a 0x28ce49d88ae9463)) (q (w 0x154a51ac44f0189 0x121251bc3950a56 0x28e6285899112e6 0x28941674a3b8c16) (w 0xcdc4574a3d855e 0x28365068672947f 0xf22520c0d50c05 0x28dc1b587130c86))))) (q (q (q (q (w 0x1c4e02c82de8c87 0x287238bc7370e2d 0x159c44d4737871e 0x2876296855e8acf) (w 0x156e3a7850b0ab5 0xcb43058a311321 0x19ee35e867a9487 0x188a46cc8d91165)) (q (w 0x182c4c84a458c16 0x292618587a8948f 0x292e523832d127d 0x782526c50b1165) (w 0x293e0d8803304b6 0xeda30bc5ab0c2d 0xd741da43b786ba 0x14be1b0852e876b))) (q (q (w 0x119a1d9c35d0765 0xd6c1c6446786be 0xe261ad8388871b 0x7fa1c5c35b0715) (w 0x16942dd41ff8366 0x7860d881e08b77 0x78a0eec1b103b9 0x6c40f241e38362)) (q (w 0x77e0d881de83cb 0x24ba2eac5a70ba9 0x16742d9492f8362 0x7b60d581ec8b67) (w 0x11620f7c1ab03dd 0xd4c1ba445986ae 0xe7e1aa839e86eb 0x72a1d0c3550741)))) (q (q (q (w 0x167c2e341cb8352 0xdce1a983728b8f 0x25322e2c59f0b89 0x1eec4df494d8fd6) (w 0x28de2b58a36937f 0x268a528c4ab0c0d 0x9144fb49a38252 0x25be1f8896e93ef)) (q (w 0x1a4fdc59f13f5 0x1914003464f8c9e 0x1e32680068c8b 0x8d2326c6930469) (w 0x1ab417442358d2a 0x1a4e36883e085d3 0xf8234ac6d307c1 0x1b641f046ad8dae))) (q (q (w 0xf8636d83e08da3 0x17da22cc6df08b1 0x1ccc2fb46d38e62 0x19e63a586788bef) (w 0x1b4a174c74b05d1 0x1cb433046d38e82 0x19ce38186728cc3 0x1932331c6bd0cc5)) (q (w 0x1ce4349464d8e72 0x191639d86448d27 0x1a5211ac73b0469 0x1cd433e46958e76) (w 0x1a0639a86808cfb 0x1a35ec7350d85 0x1c9c35640078e4e 0x197e37c865e8d5b)))))))) (q (q (q (q (q (q (q (w 0x1b42327c6f90c9d 0x1abc33b46c38df2 0x1a1635786848cef 0x1a7a334c6af0cd1) (w 0x213400d469f8d5e 0xfae1f5801a8d5f 0x6a1afc35f0035 0x1efc00d435b86b6)) (q (w 0x1b5e425801a8da3 0x6a1a8c3510035 0xd8400d435d86ba 0xf961f2801a86c3) (w 0x6a1f8c3f10035 0x20cc00d46d99086 0x1b7e41b801a8db7 0x6a37cc81b0035))) (q (q (w 0x20ec00d470390aa 0x1cb6423801a8e4f 0x6a398c77b0035 0x200c00d4733907e) (w 0x1ce63b1801a8e6b 0xfd200dc79d0035 0x1f0c1fa40198032 0x3e00783f48e77)) (q (w 0x1cea00ac01507e9 0x1f8c35743f58fc6 0x14be0db852e8d5f 0x1b5a368c1a70da1) (w 0x1f041a846d78fc2 0xd860db836086a3 0x1b6a36cc7d70db1 0x1f2c36f46db8f8e)))) (q (q (q (w 0x1be63dd86f88dbf 0x1c9a381c7eb0e05 0x1f6c39647278f9e 0x1cc63b887308e5b) (w 0x1cd2399c7d30e65 0x1d6c39c47358f6e 0x6e3c9801a8e73 0x1be239dc9a505c9)) (q (w 0xafa3a0c1330262 0x1aaa3a5c1c31252 0xb040e082ad0556 0xdec1ef475b858e) (w 0xbc0f047638b12 0x1d2a3b8c2d1138a 0x21423a5c9310e12 0x228400780150032))) (q (q (w 0x4cc098835a8ef7 0x4cc09888508f3b 0x1f0e0fb85628f7f 0xb3a3ebc91b05bd) (w 0x17ec30989c50642 0x1f8e49d82e08c27 0x200e4028395101d 0x122422b83971329)) (q (w 0xd741ed481b890a 0x20ce09881330f3a 0xabc41bc1d105a1 0x251c0fa835e9077) (w 0x210e22f835a907f 0x2c40c780af0325 0x250415f40af8326 0x211e21680c48163))))) (q (q (q (q (w 0x9e613882790179 0x27dc15880370599 0x1afe35f83729097 0xb02426c1b90a6d) (w 0x215649886e31292 0x1aae0f481eb0d55 0x24a6158884b059d 0xa4e14e82930491)) (q (w 0x8324a0c1030dbd 0x51a106c1ab0352 0x1dea4a4c0e30246 0x6e416949a58a2a) (w 0x294e15789f781be 0x11e2003c0070ccd 0xe8c45f4a558232 0x295e08d8478917f))) (q (q (w 0x3c00a80190df1 0x1dc1b583cc94b3 0x3c00a870294b7 0x22c0624a5d914a) (w 0xcbc312408b8146 0x18c0938148865f 0x298646b866a94bf 0x298e3a9867b031d)) (q (w 0x299608c849f08f1 0x52a4f9c13b13e5 0xabc1694a6781be 0x524023821094d3) (w 0x29ae348867500c6 0x1936146864d0d39 0x10e436ec6930db9 0xdcc32886c08873)))) (q (q (q (w 0x1252536c3530052 0x52a537c45b093e 0xd4c4cb40298052 0x168429a4a7186aa) (w 0x29d634f83e094e7 0x29de0d581a90421 0x154a003c00701f5 0x3bc0a540498092)) (q (w 0x10642a74a7980d6 0x1ac0144419882a 0x52406486508053 0x81e10381c50296) (w 0x14ca024c0470091 0x1dc1084a7b8a56 0x81e52f820694fb 0x168e2d1859f0c41))) (q (q (w 0x29fe193860f0c49 0x157a540c44d0bd1 0x14ac0244a838752 0x2a1e22d847c950b) (w 0x1882544c2fb0685 0x13ec2908a8b8822 0x29ce2ce8a72951b 0x93e2d8824f0c39)) (q (w 0x2992547c3270685 0x10bc1e54a6588b6 0x2a4e06480069523 0x14ea54ac03b06b5) (w 0xc9411a4a978c36 0x186c0f783430cfe 0x84429b853b0a56 0xa6539806b0052)))))) (q (q (q (q (q (w 0xd0a11ac0770295 0x93a29dc2ff064a 0x52a127c5b102ea 0x19d40318a6b13ee) (w 0x714035821493ef 0x52c0238a9294d7 0x29ce10682130292 0x189254cc673028d)) (q (w 0x159254dc8d709fe 0x294c10a4a9d8b92 0x46423e4a538296 0xc8c3124a9f88b6) (w 0x2a560d88a949543 0x294a535ca6b14e5 0x2962529c6750d22 0x1c942e24a599056))) (q (q (w 0x4840f382e68e4b 0x2a8e00c835c94e7 0x1c8636187210b65 0x2a3a552c8ad0291) (w 0xa1434c4a8f85fe 0x7ec2b04aa78502 0x4644954aa98b9a 0x6e40144aab8632)) (q (w 0x29a41408285000e 0x1aec15d8a5313ee 0x32436387090d22 0x1b3c33a81490296) (w 0xa417d818a8053 0x1b3c35d86750292 0x1374157851f079a 0x2fa0c5c07709c6)))) (q (q (q (w 0x5bc008809d016e 0x9541f183e70ed2 0x10b421b82370476 0xf340c181e10716) (w 0x29a40148a4f0076 0x213c3f28201027e 0xd8c157882d1126 0x127c4318077153e)) (q (w 0x1ebc08c845b08f2 0x1374439888109c6 0x14844bd83cc8053 0x81c539821084ab) (w 0x1ad44ec89830292 0x1f9414289150a76 0x227c1f0833b04c6 0x260c5354207909e))) (q (q (w 0x25ee1a486b513b2 0x62c103842f04a9 0x20b442787e5114e 0xd8c26b84e1055e) (w 0x127c4318077153e 0x1ebc08c845b08f2 0x1374439888109c6 0x81e35d8a8e8317)) (q (w 0x13ec1e689150d9e 0x27de26b84e10a3e 0x294e35888d70c49 0x10bc48a8327151e) (w 0x62c30589f704aa 0x26f4131897b050a 0x218c03b802905f6 0x2a7c23c8363093e))))) (q (q (q (q (w 0x21cc3d7845b0232 0x137427184e109ae 0x227c3f287e70576 0x2204449884f1142) (w 0x25941094029905a 0x29943d7418b868e 0x25ee26e84e310e6 0x18fa2fcc5f90c59)) (q (w 0x25ec431463f8c3e 0x220401488930ae2 0x25ee4f984948053 0x27de1d5813b092d) (w 0xf5a532c10708f1 0x1343bd844106ee 0x22fc24984970a2a 0xd0a1ebc3ab08b6))) (q (q (w 0x116c24d4a698d76 0x294e529834294d7 0xd8c33a8a67150d 0x299e29082550e0a) (w 0xd0a539ca7f1229 0x52a53fc9d90d6a 0x235c3134a9f93b6 0xd1c49e8626955b)) (q (w 0x2ac631b88a6955f 0x2ace33886cb0799 0x1eba55ac36f0791 0x137427188731556) (w 0x28c06040298052 0x2ae626e8856956f 0x2aee03b857b0cae 0xd7430b82ef13d9)))) (q (q (q (w 0x180c09d813912de 0x128431784950926 0x2ae44b7c2af08b6 0x21843e38abb0a5e) (w 0xbbc49447c780ee 0x14bc30184cd0c2e 0x116c32b862f0af6 0xabc3e38ab91253)) (q (w 0xa403b820110c2 0x15ec297896e8f8f 0x2ae615786571252 0x8fc122833d05bd) (w 0x16a44b74abb8366 0x1ad4544496f9572 0x52436f89d913da 0x2a26090813b0272))) (q (q (w 0x28f4512884b0679 0x2a24425c8af1456 0x25bc512c875065a 0x804157862f1576) (w 0x267c4f681e09513 0x2aee2e685649573 0x2af62bd8607091e 0x2a2255fc12113d1)) (q (w 0x2a7c1a34a8989ba 0x2b0e26e886a9583 0x2652562c9cf0421 0x252652f894914f2) (w 0x297e01487c71511 0x25bc53cc4dd103d 0xa41008a5f0f76 0x16ac2d4860292df))))))) (q (q (q (q (q (q (w 0x24a6157845b1252 0x24a43178a25103d 0xa44b784dd0402 0x26141a147c78f8e) (w 0x13ec27886c29253 0x229400c8a5c89e3 0x2616562814892df 0x289622d84a108f1)) (q (w 0x50a52ec9cf0291 0x18ec3e3414393b2 0xa5412447c78052 0x6c41664295853e) (w 0x22b42904a5f836a 0x46c00d48ad8296 0xc6452f4a898232 0xeac55147938f26))) (q (q (w 0x116c46d43ab8746 0x23b647683489547 0x24b6496838d07b5 0x272a544c1071511) (w 0x11341ee49cb93b2 0x16a4297407f80fe 0xf7401883d48a5f 0x2b16083847a87bb)) (q (w 0x1f1c4c9c4ab1325 0x182c31047c78052 0x2b263178028958f 0x1e8c08c89e5077d) (w 0xb3a4f2c84b09c6 0x219a565c119137a 0x80409f84dd13ca 0x25aa3e3c7c71592)))) (q (q (q (w 0x23cc45949e58b26 0xa431d87c691e7 0x1f1e53a828a8053 0x10bc1e284150a41) (w 0xd9c2d7853294eb 0x10bc27e852086cf 0x106620c85208a67 0x2b26208840d0a9d)) (q (w 0x1c8c2e344198832 0xe2c0eb85ba8e47 0x7c416f41d78806 0x2b3e28a8492959b) (w 0x2b462e4857d0abd 0x187c2af898d0ac1 0x2b4e183861c931b 0x16c21184910765))) (q (q (w 0x2b5606b816e8923 0x18a631482f30c2d 0xb3a56bc4370a41 0xe544be4ad98216) (w 0xb8c027815a95b7 0x2b7e09b849495bb 0x181a570c5870c0d 0x251c24b4ae38af6)) (q (w 0x20c1af4947826e 0x125421183b495cb 0xec2a181e095cf 0x2bae2c382d695d3) (w 0x2bb60ac804d02bd 0x2bbe16889c503c1 0xb7a578c45d08f9 0x27f44544af3919a))))) (q (q (q (q (w 0x16dc0ec854693fb 0x2bde21680c295eb 0x19e2af80670ac1 0x151a57cc4f90a41) (w 0x19a41f04afb8a5a 0x15d429685448cd3 0x9de13d827695fb 0x277257fc45b092d)) (q (w 0x1c4c45749dd83fa 0xe542444713855e 0x2c0e02c81fe9603 0x2c162ba852d00cd) (w 0x206c092812b0ca1 0x153a583c9b907c2 0x26e2584c48911ee 0x154a0e5c1cb0cfa))) (q (q (w 0x4840f3848911ee 0x11da33ec2e105be 0x116c23b4b0b86c6 0x29462c68a50961b) (w 0x1b92502c4ab1409 0x14ac2b58b0f86d6 0x2c4e24e89249623 0x180a58ac13b15fd)) (q (w 0x2a643544b178a5a 0x1b4a58cc2c11533 0xe423c4b1b8c16 0x16541144b1d88ee) (w 0x45c1be847e963f 0x2c8e1d2855e9643 0x11ea592c25d03b9 0x11241ee4b2786f6)))) (q (q (q (w 0xd4c3234b298752 0x19643884b2b86b2 0x12542118496965b 0x2cbe25084948847) (w 0x89a598c6bb0691 0xa241a34b33854a 0x1c6c3668996966b 0x2cde2ca87f08e37)) (q (w 0x2ce6249805b0929 0x152259dc45b0942 0x16424b4b3d8712 0x26362e4898c967f) (w 0xe345a0c43d07bd 0x44c1bd847e9687 0x2d1e22f8478968b 0x5fa5a4c45f164d))) (q (q (w 0x118459c4b4b85f6 0x2d3608083509673 0xafa5a7c5830c0d 0x250c2a94b51860e) (w 0x2d5647a862696a7 0x28925a6c1111699 0x2a40624b57821a 0x2d6e1da849296b3)) (q (w 0x24925a2c4b71689 0x2c325aec1130946 0xc8c1734b5f86f6 0x2d8e230849496c3) (w 0x15125b2c2b705c5 0x17f4592c549164a 0x2da627c883c96cf 0x2d225b5c1f70449)))))) (q (q (q (q (q (w 0x4cc56e4b498202 0x2db60cc815895bb 0x152a5b4c1a116d1 0x142c2414b6f8b6e) (w 0x2dce26e883496e3 0x19f215ec2bd0da5 0x182c19186d30552 0x1bb437987511166)) (q (w 0x18bc42984f70782 0xd661ac835706aa 0x15a433ec2d716e5 0x18bc429435986b2) (w 0x21142bd867c96eb 0x212a1acc84f06b2 0x19f609b863b0c5e 0x20e442784ad1619))) (q (q (w 0x20f21accb7306b2 0x2cda1acc3590c72 0x2c362b488411656 0xb8a1acc359109d) (w 0x44c1684b3783ee 0xc401c815a96e7 0x13c028894696ef 0x2de61f38518928f)) (q (w 0xb1a5bdc8d71321 0xf2432c805f12c2 0x1d2c41887110d8e 0xb5c2b48593161a) (w 0xd540e1884f0972 0xb5a388c53106a6 0x2c3642789618b2a 0x782388c7110fe2)))) (q (q (q (w 0x2dcc4e2803b161a 0x1c4440082af0226 0x213a388c53106b2 0x24344954b7d8c76) (w 0x11a4183830b1002 0x2df440c4b7f85f6 0x213a388c71116fe 0x1c46388884115d6)) (q (w 0x1d825bdc60b16f5 0x12241e48b6900ea 0x1c1c38788c10d9a 0x15a458687f11656) (w 0xefc16b815f1002 0x2104418884f0972 0x2d341c3803106fa 0x4c43ce8839152a))) (q (q (w 0x1c4409081370266 0xd641a987c106aa 0x1c3e26e883c86b3 0xd661ac88350c72) (w 0x213a388c3ff0bd1 0x5ac06e435986b2 0x16dc2a3476188ca 0x1fc60e983be8f83)) (q (w 0x1b7a418c3070685 0x196a420c0ff021e 0xa441134b0d8b0e 0x8141e44b4d83e6) (w 0xf825b4ca37072a 0x772264c3fd0992 0x151412c8b7d8076 0x154c13681ec96ff))))) (q (q (q (q (w 0x14b43e14b818a9e 0xabc08c82d09707 0x5400c8730970b 0x2b3a5c3c78b001e) (w 0x15e45c14acf88c2 0x2e2631787e89707 0x2d460d481ad16a1 0x13dc2fb86f31169)) (q (w 0x17de0d781ad08a6 0xe5451b88f70911 0x17de30585f691ef 0x52406f81211479) (w 0x1a3c3398b8b8296 0x16543d980770422 0x187c0d481ab0ad2 0x12244eb8482971b))) (q (q (w 0x1c1453b8521077a 0x19d446088d70d1a 0x1dc5c5866b0ce2 0x275e19f84f70c3e) (w 0x51c546866901f5 0x1bcc33a86fb0ea2 0x138427186f51182 0x1ef40028003090a)) (q (w 0x135c30584f70fba 0x16388838a8007 0x1ecc3f8829103ae 0x12d43e28b8d13ae) (w 0x9dc23e84790076 0x69c5658119170a 0x75e19f82af0fbe 0x11440eb84e30f21)))) (q (q (q (w 0x17dc3e482bb0006 0x1f2456587908007 0x1aec1a184dd0616 0x28ac19188b30ea6) (w 0x69c0018121115e 0xe27b82af0fbe 0xa20ebc10f1451 0xbcc52045f78006)) (q (w 0x7dc12486d10a5e 0x1f7c0d381cd03ea 0x18c43e84669855e 0x114c51d87e909ba) (w 0x1f24368813b0f9a 0x3440908119022a 0x1c4653f81468c63 0x1e4418580df0242))) (q (q (w 0x275e38983230c62 0x1f22001c0031711 0x1b4408d8a4189ce 0x344318879113ae) (w 0x1dc52e8a768c63 0x275e2b485950f66 0x92406c82ef0ea9 0x76c29681fb0da2)) (q (w 0x1f543ec871305be 0xd0c2b8856f0646 0x19cc34686b90422 0x6ac03b81490ce2) (w 0x27140d487df034e 0xefc15782cf05f6 0x2e2a3aac1210c62 0x1ad411389d900be))))))))) (q (q (q (q (q (q (q (q (w 0xbac49d8343125e 0x1f7c0d382df0646 0x29fe17d833f055e 0x1b44067852f0ca5) (w 0x29fc02c81f103ee 0x1d543d987f103a2 0x271416789d7034e 0xabc0908631077e)) (q (w 0x12ac00187cc8c63 0x18c43e285930c0e 0x29da001c6390fa2 0xe5445d4631939e) (w 0x1ee23aac0770ca7 0xe00189cf8c76 0x29024ebc3351599 0x26f448d8791020e))) (q (q (w 0x28ac3ef86ef115e 0x29061578003034e 0x2904368802d163d 0x26f448d82e303ea) (w 0x96412b86ef055e 0x69c45782eb0492 0x29063ef80031456 0x1f7c4de84e70f21)) (q (w 0x29de0d380031456 0x15bc1ca8b530d61 0x195c3e287cd0686 0x29fe0d781ab12d6) (w 0x18c603b86310295 0x29fc2b485930f8a 0x46c36881fd0fb2 0x1ecc53b87c9020e)))) (q (q (q (w 0x1ee448d80df1482 0x69c17d86ef137a 0xabc1718a2b0fbe 0x290600188af0646) (w 0x1f12318c0df0c61 0x15a43188a778b26 0x19a210cc2190f66 0x1b243e8463183a6)) (q (w 0x2b02292c42d0a4a 0x2fa334c0710512 0x1f420bdc0c302f6 0xd1c31c86b11536) (w 0x154292817b04fe 0x1d6408186d1009e 0x1ecc10c86070cd2 0x27b416682e30c62))) (q (q (w 0xabc52082cf01be 0x28cc3f4860b0646 0x22bc3ef8a2b034e 0x138c3e840558006) (w 0x76402a87910c72 0x1561578a41059a 0x18bc3e885f70fd1 0x18c43d980550c72)) (q (w 0xb3c4f682cd05c6 0x22bc51582af1482 0x154a001c9cf0006 0x1560d781ab072a) (w 0xdac3e484b9143d 0x1b4c29b845106c6 0x6bc0d481ad0e12 0x15433e87cc834f))))) (q (q (q (q (w 0x1f543e281a70e2a 0x15a42ca85870b26 0x1f6430580030ede 0x1f220d3c62f0fd2) (w 0x69c10cc2d709ba 0x18e43e880030ede 0xc10c876e834f 0x69c2bd86390fa2)) (q (w 0x6a40d58a7c8007 0x86608d8836834f 0x1f92292c13b1231 0x127c55140038006) (w 0x18c61b585368bef 0x89233ec10f1075 0x24e2016c1d1005a 0x114c58d47df866a))) (q (q (w 0x280e0fd8a02906f 0x1f52480c9010909 0xf7c1b1837b0a6e 0x6a422987c9095e) (w 0x16f45404a1f835e 0x1c40a54a4184fe 0x251e4a3815c94fb 0x29de2b4805514ed)) (q (w 0x259a53fc60105a1 0x100c1c44a818bfa 0x182c27b86208807 0x7ce0f98aba9537) (w 0x2a8e2b084250765 0x2d443dc863b0fc9 0x2aee00187b51262 0x2b060018b510f69)))) (q (q (q (w 0x2b0258dc37b08f9 0x2a6c3e84ac19262 0x11342c98a1f1482 0xa243e2805f0eb2) (w 0x6ac10681a70422 0x1c343a686890352 0x6b439787e50d4e 0x18742d686a1035e)) (q (w 0x2d4432c87470c16 0x6a600187b5060e 0x37c1a482090295 0xf1a106c4b508f2) (w 0xd8c1c885071516 0x1f6438f8afd0d26 0x15c42b787d50b66 0x8b410687c500ee))) (q (q (w 0x6a42d687dd0f7a 0x187426583fd08a2 0x18bc3f4860b0e5e 0x19b435981af035a) (w 0x1a84183874d0d8e 0x1f945a886590e8e 0x1f2400187b51576 0x8362bd82d6835b)) (q (w 0x8343ec8a770c0d 0x1f9455d87150972 0xc8c57945b38f92 0x1c7e1a185bd03ee) (w 0xc1c0d48a9b0f66 0x18ec31787b90fd2 0x1f642bd86390fa2 0x1ed44f287c500aa)))))) (q (q (q (q (q (w 0x1d3438a86b30006 0x1dbc3e487e51576 0x6b43dc40558b66 0x2a6a0d4c7e50c76) (w 0x1ee43f483070e3e 0xc3da863b0c5e 0x1ecc55d874d0d66 0x181c25887d10352)) (q (w 0x1f243f280550ad2 0xd2427087c6835b 0xf041838ad708aa 0x1f443dc85bf09ee) (w 0x18bc258863b0fd2 0x1ef4118822d0c0e 0xe5400187b50fba 0x6b43ec83950aae))) (q (q (w 0x6ac0d4896b0f8a 0x1bb435987c9035e 0x1f9455d87150dfa 0x1dba001c0550ad2) (w 0x1542b4800305ae 0x1f42001c7c90fca 0x1f9402ac63909ba 0x12f405640038006)) (q (w 0x6a60948148815b 0xf020d5c0df130d 0x6b6546840d0bda 0x26320d7c42d0a41) (w 0x15bc0d3422d8af6 0x27dc1d887c50fb2 0x4143b786d1162a 0x1e445128b1d021a)))) (q (q (q (w 0x1f44560868909c6 0x1f24250845b0c72 0x69e00187cd00aa 0x1ecc118c5950c0d) (w 0x1543e484a1034e 0xe4e780030f9a 0xe2202ac13702b1 0xc3f241a78076)) (q (w 0xd661ac87788007 0x21022d9c45b165d 0x127c5af46d18226 0x1cbe25b8b488e3f) (w 0x2d323acca7106b1 0x1674264476f8afe 0x7ce2bf81f28993 0xf5a3bcc57114b5))) (q (q (w 0x93412743d7893e 0x1e4622f8a64849f 0x1ece3fd808510a1 0x191a3dac4050301) (w 0x72416146478a56 0x7ac03182108f73 0x1f1649982c68f7b 0xe5422b8125090d)) (q (w 0xb0c59685368f8f 0x51c46788b48f93 0x1f4608787408f9b 0x14ac3eac3950a9d) (w 0x5240648a6c8fb3 0x12123eec0030296 0xe5424347e5824a 0xf3e1e784788fd3))))) (q (q (q (q (w 0xc320866501ed 0x210609088f681ef 0x233e25981a302bd 0x11f210cc2af0431) (w 0x13e4441493386b6 0x138c3d7498789fe 0x24ac25c8319131b 0x273e25c888d0226)) (q (w 0x44c040813302b5 0x180423c4a1f939e 0x44c52dc2d11483 0xd7c4994a65939e) (w 0x29940d88a1f0f22 0x8660898219139e 0x24ce02c805d0931 0x140e09485030909))) (q (q (w 0x14824e7c5fd08f9 0xc4d043f987f2 0x27ee00189fa9343 0x1aaa3adc0030eb5) (w 0xc32046ab8006 0x191600186448c83 0x2652328c0030ca1 0xc32749958006)) (q (w 0x1a6600186988c9f 0x1a6a057c003015d 0xc4da469b8006 0x206e001881a936b) (w 0x245250fc00314e5 0xc55349158006 0x1936001864c94cb 0x1a4a4c0031291)))) (q (q (q (w 0xc54940078006 0x29b60018a6c94e3 0x2452001c003160d 0xcb41a14a73885e) (w 0x2a2e2c7860694ef 0x2a4e3c684a31101 0x2a4c25084b90f01 0x2a9e0fa82269527)) (q (w 0x1dfa55dc9c903c9 0x2142560c867095a 0x642579c0fd0212 0x259a021c18f0086) (w 0x193c34c4b078b12 0x324065818e963f 0x10e41438914831f 0x2b065498ac0965f))) (q (q (w 0x15825a4c8cd05c5 0x15e629681f70af2 0x14ac29b83bb0aa5 0x1c5c3a687090ad6) (w 0x29a43a943bb8e9e 0x60a345c32d0d16 0x190432e4a6982de 0x1a040f6407980f2)) (q (w 0x14ac587465d936a 0x2d3632883e0961f 0x8825a8c1c30585 0x26a25a9c227005e) (w 0x23f24d4c5650366 0x1bdc27548fd826e 0x29405e44eb8d26 0x1f32149c0870526))))))) (q (q (q (q (q (q (w 0x49c4ca46f78252 0x3de06480f68f9b 0x2d7e27a84ef1371 0xb84485c1f11215) (w 0x242c3f14b8985ca 0x24ec316490b85ca 0x2e361b28b4c9717 0xdf408884b708fd)) (q (w 0x2e4608d847c971f 0x2e4e28581290909 0xfa42a281a70a8d 0xeca0d3c5a90b4a) (w 0x70c10a4b9580a2 0x26e435e83a0972f 0x4d609a89468743 0x251e0ae80d102bd))) (q (q (w 0x188c459850513f5 0x2e6e31d88a09733 0x2d6e59d845b16b5 0x2c0e16f8b0305c1) (w 0x57a467c111119d 0xac1634b9d8222 0xb9c1c789d48057 0x151c5be854493ab)) (q (w 0x2e7e22b86d296fb 0x222a504c0591411 0x169c0338ba18c72 0x6a25d1c8a10b52) (w 0x15ec4504ba580ee 0x241c2a34ba39746 0x169412382431122 0xabc16f49078b52)))) (q (q (q (w 0xd401c82ec974f 0x2eae31788a09753 0x222a5d6c6391141 0x2eb44388baf89ba) (w 0x122418389e09763 0xb9415781211026 0x2e6c415827f05be 0x235c45b88a893c3)) (q (w 0xd1c3588bb39182 0x13dc1ca89e10646 0x128425a887f10c2 0x9fc5d6888b1762) (w 0x2e8c44c8b9b1056 0x181c5d588a51142 0xab435549e19142 0x13744384bab8556))) (q (q (w 0x2b6e27b8ada975b 0x2ec643f84a11759 0x24525dac1c1057d 0xe544fe4bb78612) (w 0x2ee609488b893fb 0x2cfa4f0c5e513c1 0x250c4fe4b3f80ba 0x85c2a349fd9182)) (q (w 0x27842d485a50436 0x2ef602e83b49777 0xc825dfc1b9057d 0x180c06a86af022a) (w 0x8f4157899f077e 0x2e6c2d482470b56 0x27840fa89e1042e 0x28dc598871c842f))))) (q (q (q (q (w 0x278410d86068d5f 0x12ec5d7471d9142 0x21c42538bae9663 0x22844f0821b0cae) (w 0xc1c35788608437 0x9fc26e8871096a 0x27840f38ba31132 0x85c4098b9b1056)) (q (w 0x21fc4508bbb1122 0x1c744508ba10436 0x21c426e8ba0842f 0x2294345888a8437) (w 0x2284183862f0c72 0x222a357cb9b1056 0x179431c86071762 0xabc30184670902))) (q (q (w 0x16ac23486af1026 0x7fc00885a907e6 0x2e8c4f08243042e 0x27f434342439142) (w 0x15bc03b84f70426 0x25ac30388611762 0x18e444581e704fe 0x1e2c44c862f114a)) (q (w 0x90c43885e505ae 0x1fe44508ba313c2 0x16942a34213842e 0xb5c5d642178b52) (w 0x1796183868a8487 0x1a0a121c2431741 0x1c765c086af8c9e 0x1b403b8943024a)))) (q (q (q (w 0x2b6c37d864b00ca 0x148429583950ad6 0x17a427b8899085a 0x222c43f886100ce) (w 0x169c258865712d6 0x84c42485a90b4a 0x278645282430f16 0x2e843178607175a)) (q (w 0x10b42b7825495b7 0x17a427b80771132 0x222c43f886100ce 0x169c258865712d6) (w 0x1e2c10985a90b4a 0x17a2121c8a50486 0xd8c12181a707a6 0x224448385450ff2))) (q (q (w 0x16a42d285a715b6 0x90e303862f0426 0xafa10dc9e10435 0xaa421685211206) (w 0x21fc30185e909ee 0x12c432b846f1116 0x229410985a70b56 0x151431d882b060e)) (q (w 0x85c0dc85a50b52 0x90c409821b1122 0x69a109c62f0c0e 0x224410988711662) (w 0x69e303862f0436 0x1f52109c4d713f5 0x25c438b88a90be2 0x85e27b8a9b0e9e)))))) (q (q (q (q (q (w 0x86e0d385950ff1 0xdbc29b89c1132d 0x135c4dc8995038a 0x22e4270812b024a) (w 0x90e424859b00ee 0xd418f8ad50305 0x2ba41c58b8516ee 0x138c3d6810d08fe)) (q (w 0xfcc1f48247047a 0x21c430285930402 0x16fc121878b09ba 0x22941ca84f7042e) (w 0x14ac31c888b0c5e 0x161c448857b1132 0x15a431d821b1416 0x4340ac4035834e))) (q (q (w 0xfbc28c8b5a8437 0x18e4302859307e6 0x21fc31781a70af6 0x18e44458bad006a) (w 0x69e0e182be806b 0x8f61a489650429 0x11b2121c0570769 0x27ec310424786d6)) (q (w 0xf4e15582be84ab 0xfa627d85bf0c41 0xfbe078836b10a9 0x72a1f9c24f163d) (w 0x140424141cb8b62 0x852280c39508aa 0x10ea0dfc1bf050a 0xdc429b443b8dba)))) (q (q (q (w 0xfec1e64371838a 0x9c29b43cd886a 0xd601a88a087f7 0x26522cdc44b0a4d) (w 0x4ac32845a588ae 0xc0430e45a7824a 0x16c1d945a98c1a 0xcac19386988b57)) (q (w 0x19be08b866e8c0b 0x9ae135826f0aa1 0x86a2a8c11102b5 0x105c563421b832e) (w 0x187236ec5070906 0x9940f7478b8b62 0x24aa3d6c211042a 0xc243c547f98632))) (q (q (w 0xdb41c88b4c9027 0x21260fe85629057 0x21863048aa105c1 0xccc19a81b30491) (w 0x21c601a82e105c6 0x2a7243fc2af05c5 0x19fc3d6488b8afa 0xcbe307832e8cff)) (q (w 0x183e27284d91371 0x26d21e9c30107a5 0x7ba448c3250652 0xe441ca83e10d0a) (w 0xd941cb882a9133 0x121e097848686cb 0x20ae0da81b305bd 0x121a450c2ad0ca1))))) (q (q (q (q (w 0x15cc2a24487872e 0xd412448a58a5a 0x1cee01a873a8493 0x1bba481c0351379) (w 0xd44fa46ef806a 0x24be01a892e920f 0x28ca49dc0351275 0xd43f14965806a)) (q (w 0x3e01a800e8fc7 0x6200ac0350029 0xd45654019806a 0xa5601a8294937b) (w 0x2e221d5c0350755 0xd45c549c1806a 0x26a601a89a893c3 0x242a149c0350525))) (q (q (w 0x3c39a4035806a 0x6400a872c9217 0x7c437749f5801e 0x6400a890a9417) (w 0x162c0e787c09217 0x162c0e78b6e8f83 0x2a8629585349467 0x1a62024c0491701)) (q (w 0x1e5234cc2fd0606 0x3c440547958616 0x6c41684acb8f06 0x14ac29b4ad5836a) (w 0x26fc49d8acc95b7 0x26fe3dd82af063a 0x24ec0e6829b043d 0x248a58fc04d05be)))) (q (q (q (w 0x248e19d893b1206 0x2cc607e81090e65 0x2d6e148829b0491 0x21c25b7c1d3133d) (w 0x2e2e16a8b89839a 0xd25cdcb831139 0x13410f40359276 0x6640d087569743)) (q (w 0x2e8e19982488eaf 0x2cdc2ff857f0f85 0x2ebe1578b36975b 0x161459b85ff0f85) (w 0x2eee0fb82de9763 0x2e8a5e0cb5b044d 0xdb45c64ba3866a 0x38c077865086db))) (q (q (w 0x171613785c481c7 0x2cdc1e882b51781 0x2e362cb81f71762 0x39c07a89950c1d) (w 0x28042414bb188da 0x6d459b87da9403 0x28061ca8a008fb7 0x1eda3ebc2af0fad)) (q (w 0x158a5e0c1b1077e 0x2f0e2c18aa39546 0x2f162cc84bb0c0d 0xb7c0f889031255) (w 0x248e15788a71246 0x27e42b14bc78c72 0x1ec4075878e9793 0x253606f8a3d129a)))))))) (q (q (q (q (q (q (q (w 0x28ea33ec67d0f7d 0x28f45e5c12108a6 0x2f3606f833f0c3e 0x2f3e5e686391029) (w 0x2f345e784dd1015 0x2f3e26e888e979b 0x7c416f833b178e 0x2f1e15782cf1206)) (q (w 0xd7a5e8c7bf12c9 0x2f4e297860301b2 0x24ec38982df03ee 0x7444a6861312ca) (w 0x1fc45e383bf138a 0x253619f80df055e 0x25345eac9b11029 0x253606f8bc1179a))) (q (q (w 0xc8c37987510c49 0x182c09082df116a 0xc644818a3d03e2 0x2f3615782cf0c3e) (w 0xabc4e288711479 0x1e6450582de97af 0xabc45984e70646 0x48445a86f30ea2)) (q (w 0x142c1678bcd17ae 0x187c06f8bc1055e 0x282c4d588149417 0xc644df882e9357) (w 0x1d043bb49bf82e2 0x20bc3cc896501d6 0x275e4eb86ee8e83 0x27140e889bf0e82)))) (q (q (q (w 0x37c15783bf059e 0x205c31987fe8e83 0x25344d58741102a 0x2802319c0df1782) (w 0x218c285805f06d6 0x114c0cc80ad02aa 0x2ebc44d87f11126 0x1d0626e888c815b)) (q (w 0x28ea056c67d015a 0x2b43c6867d8252 0x114c33e40ad88a6 0x2b4085878d129b) (w 0x26ae27387ae815b 0x2c7c17140ad815a 0x40c08a885103ea 0x229c3f382af1246))) (q (q (w 0x246442840ad815a 0x3444f1811e9247 0x2b605689aa9403 0x4cc19d8a3b0e05) (w 0x28ac16f81210262 0xefc48181d103e2 0xabc0858ad91782 0x9c45d0813c9417)) (q (w 0xabc48181f105be 0x20fc1b089a695b3 0x2f5c0818115067a 0x28ac17181b303ea) (w 0xabc30f8bcb115e 0x2f045e3483f867e 0x40c1658ad8934f 0xf642f3822695b3))))) (q (q (q (q (w 0x1b9443283630b32 0x15922f3c52b161e 0x22742c182270bba 0x13449d88950bce) (w 0x4f438981f513f2 0x267c5b781b9039a 0xabc229848115b2 0x179e240899b0206)) (q (w 0x1c0c4cf81cd12c9 0xb8c0d981f51206 0x40c08a85e71456 0x114c505883f134e) (w 0x20fe05682af0c66 0x7c40fb80cf17a5 0x266e273801a819f 0x8fc122833d1055))) (q (q (w 0x137431c87a4847f 0x2b641f80ad09ce 0xb3c3f880cf0fad 0x33e1df81d1055e) (w 0x166444e8b0f10c9 0x24bc44a82270b06 0x7d402682eb1276 0x27140dc80cf0e26)) (q (w 0x2f043f883bf059e 0x47a067c2af08a6 0x47e06880090266 0x11b41b5894f10c5) (w 0x142c45a86ed0dc6 0x7d40268a19114e 0x4843fc810310a2 0x224c45882af08a6)))) (q (q (q (w 0x2e2a3ebc31916de 0x7345d147f9855e 0x1fe40818922907f 0x20b418c88b10fae) (w 0x142c5e647d7855e 0xabc5e082cf137e 0x1bcc3a888b28ff3 0x1c4c191850b116a)) (q (w 0x4f2458c1210df2 0x12044588ba30e26 0x2b644cf85e7039a 0x454081810b0902) (w 0x1e4e3c987ba8bcf 0x7d44cf883f0df1 0x22bc51582e31206 0x40c08a87930bce))) (q (q (w 0x18cc0b887d70ff2 0x24e22f3c0ad055e 0x1e4e18b86ef1746 0x1e4e3c98b89133d) (w 0x208c3718bc512b9 0x142c45a84df0dda 0x48422987f1019e 0x1f4450040cf8f32)) (q (w 0x26ac2408469019e 0x1bbc5d18acc819f 0x137e15782cf138a 0x266a3e8c2af13ad) (w 0x34408f87d113da 0x33e23480cf09be 0x1eec415834b14bd 0x139c3cc40cf819e)))))) (q (q (q (q (q (w 0x33c17181b30f26 0x18cc15780ad0bce 0x137431c880a815b 0x89a08fc815019f) (w 0xa6c5c6834b972a 0x181c13d84250492 0xb942c188cd0f86 0x9ee17182b50bfe)) (q (w 0x47a26fc55b148d 0x92c48a40ad815a 0x156e31d8814823f 0x1daa2f3c5cd0ac1) (w 0x18bc4474633854a 0xedc1f18b428f27 0x151c01c84028fa3 0x73412444038a92))) (q (q (w 0x1f5e16782d50562 0x272c0a447f99206 0x20fe55981489057 0xd2a458c1f510a1) (w 0xad4466842516b6 0xd2e0fb8b37175a 0xf6c1ef841d076d 0x248e0fb827a876f)) (q (w 0x141e283839b1611 0x229a2e9c5d30765 0x7dc5e149398cfa 0x25764fc835c929f) (w 0xf124cdc45309bd 0x17745a943c59186 0x269e31e882c9187 0x24524dfc63b1045)))) (q (q (q (w 0x1dea4e5c4e509b2 0xd945d849d7884e 0x1b8c4b884830722 0x4bc3a6874f09b2) (w 0x28ec523850b025a 0x28062f288a686cb 0x2232505c9951121 0x2a7c1a14ab38c6a)) (q (w 0x6c40d98220953f 0x1f0c1e88226959b 0xe6c5a643d183ee 0x841e44ad9873a) (w 0xa6414782488043 0x179e2f38248851f 0xb8a587c57b101d 0x26ec45a4b1f81a2))) (q (q (w 0xdb25a1c1290a16 0x1dc5a1436d86a6 0x20e04188509687 0x2d361bf81db0a91) (w 0x78a5adc54b1125 0x17ec4304b89806e 0x2e2e35182c690c3 0x25ba5a1c0f11685)) (q (w 0x218a4b7c5c90b96 0x2aba5c6c57b0afa 0x23c04145c38b86 0x2c8e2e58b228107) (w 0x2732550c56d1541 0xc9c4fd4ba1927a 0x19a5d6c6250c42 0x2aa41244bc192de))))) (q (q (q (q (w 0x2dc61ca8b709787 0x52257dc57315f5 0x1c642aa406380c6 0x2f160dd82be8aab) (w 0x5ba5d0cba112e9 0x134423344cf899e 0x128c47e40db81b6 0x75e15781d689a3)) (q (w 0x2c8a323c56d0c8d 0x115428148fd8afa 0x3de1ac80f68a07 0x1f5a3fccad50ff1) (w 0x3414947d794be 0xe861aa83a08527 0x2b621e8c58507a1 0x15fc1a5458586aa))) (q (q (w 0x2b662b58b688697 0x268244cc3971131 0x15ac3ec49a18b46 0xa4e0cf82928fb3) (w 0x52a44cc3551131 0x17ec1734b2380e6 0xd2c21285aa8bf7 0xb0a2d5c5791706)) (q (w 0x2e841a14b698382 0x1cde39b86269707 0x82a415c0711055 0x27145e8420b94ca) (w 0x2e863f382af03ae 0x28e25e3c08702ad 0x17fc1704a398252 0x14b45bf8afa9797)))) (q (q (q (w 0x142c39b848295f7 0xc8c3134737865a 0x15942ff85bd05ce 0x12141c781210ac6) (w 0x13dc46088d70782 0x1fac2e4856096ff 0x26a25e6c1b3036e 0x9042e6876f172a)) (q (w 0x82610483488edf 0x1da24d4c32d1705 0x15c44064b9580e2 0x70c4ef4bd18fda) (w 0x2346468814693bf 0xab40928a990585 0x2a6654689a08587 0x234622b812511a1))) (q (q (w 0x11fa32fc65f0d05 0xe1c4f38bd3806e 0x2f6e0e087ac97b3 0x2f7605181170309) (w 0x15de296857712cd 0x9ea5efc41f0185 0x9ee0fb854d0fb6 0x160c4a7805b0f85)) (q (w 0x9c613882488fb7 0x230446b85bd1201 0x14841c786fb0aca 0x27524a7c4f70c96) (w 0xc8c2de8565119a 0x2dfc2f688b70c42 0x275646b88c109ee 0x2dfe1b0835d0f85))))))) (q (q (q (q (q (q (w 0x27520bcc1790179 0xb025f0c1f70afe 0x41439a4be38556 0x2f9e082885097cb) (w 0xc0c163824d0691 0xc0e2c0896a849b 0xfd400a801906b5 0x27522c0c3870702)) (q (w 0xd5c2414be983ee 0x105c392435586aa 0xd5e24489011036 0x22e220bc05b05c9) (w 0x19fa1cbc065072e 0x4ac03146458c8a 0x19fe095839680c7 0x2404242826f116d))) (q (q (w 0xd5e46088d706ae 0xd241a1832714c9 0x190433280f88e4b 0x4bc40d40f986b2) (w 0x6ac1634641932a 0x2e8c39d41ab8e96 0x1cee01e875a8ccb 0x1d6e16382ad14d9)) (q (w 0xb025f5c45d08ed 0x19ac49888c111a6 0x2bea5f6c1470cda 0x17c42414afb8ae6) (w 0x1da4039886297df 0x274e4e9866a97e3 0x21025f9c5f50781 0x210616f82e103ce)))) (q (q (q (w 0x2192326c2650c99 0x1a5a5fac78f0eaa 0x52a46aca3711aa 0xc140748b8b9716) (w 0x195632a83ca97ef 0x218a596cb2d058d 0xdbc29b4bf9974a 0x28da0e2c571038a)) (q (w 0x23044a184891422 0x4a45f64a11872a 0x4725fec0df17f7 0xfd41af4bff81a2) (w 0x2ee62858bb887eb 0xd1a532c6c314c9 0x922195c32b0502 0x12dc23b4297852e))) (q (q (w 0x297c3db4c0186f6 0x206c096864094bf 0x69c3ad874a8c83 0x1ac2d3474b8386) (w 0x300e035891e8eb7 0x235c46081ad0a41 0x2d465368b50835b 0x10343a789710781)) (q (w 0x2d9c23b4a8d951a 0x17162e28620980b 0xe542288b0b0791 0x7f42b24b0b9152) (w 0x30261988626980f 0x302e2cf87d9112d 0x28dc34a826d0e45 0x2e6a34acc0b0fb2))))) (q (q (q (q (w 0x1942391c38f072a 0xf625cdc0ed01c2 0x1c0a606c59106f6 0x16444b34c0f820e) (w 0x6be38081ae9823 0x22a24dbc395136d 0x23044c8850b0bda 0x4445b34c1391ae)) (q (w 0xf7c02883d4982b 0x30661828342982f 0x2ad260dc6af0091 0xe742444ab580da) (w 0x115c3f2439d8256 0xe543e3871c8fcb 0x166e0ce859a8e3b 0x2e9a17cc33305f1))) (q (q (w 0x250c38e47c783ee 0x19403686fb1182 0x1c761ca897d0a42 0xe545d3c0771771) (w 0x307618389289773 0xdac3e485f50dc9 0x28a2372c1c30ae2 0x18bc44f47c98236)) (q (w 0x172c50e4c1f9146 0x30761968c1c943b 0x2f5a610c639113d 0x13744374c238242) (w 0x2c5458e86d6984b 0x309422d84a113de 0x15a432b4c25913e 0x168c3a787170a9e)))) (q (q (q (w 0x4141ad83b1112e 0x12845128b1d08ee 0x138c43787ab08b6 0x16842cf87e109ba) (w 0x227c61284ff071e 0x21f460f8c211112 0x168e2d68ad28b43 0x26e430784db01f1)) (q (w 0x11da3f0c359132a 0x2fba60ac47f182a 0xeca207cac9081e 0xb8c2e5848f13f2) (w 0x19424fcc5610ac6 0x2b261f08123024e 0x8525f7c05d05cd 0x70c03b869704ca))) (q (q (w 0x30861b58a7a983f 0x30962a3825b16f9 0xed2613c5fd0925 0x2a92614c41d002a) (w 0x4e41ad4aa580ee 0x7c0a34c2b8276 0xc2411e401f8292 0xa84062423d850a)) (q (w 0xc345e24c2d889a 0x30be26b83e0978b 0x2c4a141c2830871 0x4e406e4b138232) (w 0x29da618c463056e 0x30d61f78c338d66 0x1dc452782791205 0x24340ca82d1059e)))))) (q (q (q (q (q (w 0x2b5c27187650f42 0x13e44208a110df6 0x21ac15782bb0f96 0x1d9631c886884f3) (w 0x212a13cc86d04f2 0x2824315834d161a 0x22bc368893303ea 0xd36157813705c6)) (q (w 0xd344e2893b17ad 0x219c5608137115e 0xd36157813f0f96 0xd342bd8279141d) (w 0x4c436f81d703a2 0xb4456e862f17ae 0x243213cc607055e 0x21a415d827909c6))) (q (q (w 0x7436f42798c72 0x2f5c32081330262 0x138c26b890d1372 0x1d3c217843512e2) (w 0x207c3058a470d92 0xaec43788350c76 0x21a427b813f11ce 0x18bc1a688750c72)) (q (w 0x15d42a4427984f2 0x18e42f28868869b 0x257c4ad8279100e 0x1bcc3a88a4684f3) (w 0x256a368c4f90912 0x10dc4be47718d16 0x1dc618387709097 0x2be427c89fd0df5)))) (q (q (q (w 0x8c45dc87f290d7 0x130c3bf862f10ea 0x9e424083b90a3a 0x130c571886c9267) (w 0x9e424083b90a3a 0x2daa499c7651266 0x12044f14a098b06 0x28462dd85e8941f)) (q (w 0x1094582838b08f9 0x16c1d983e30016 0x2dae06c80d1096a 0x30de37285f1048d) (w 0x30e60d981b70ac5 0x30ee28b85151215 0x8fa592c5871649 0x2a8a11fc7e70c5e))) (q (q (w 0x1f9e0db81b30026 0x2a8e0db81b10a8d 0x2c1a20ac4151229 0xed2583c1b70362) (w 0x18ec11f4c3d883a 0x3400b823f90a2 0x6c44ac40138026 0x3c461b41b7836e)) (q (w 0xb4408c832092b3 0x6c40da823914be 0x11ea0dac7b7048a 0x1bbc16742398942) (w 0x2a2423e4321855e 0x12d423b4a5f89c6 0x30fe25c8476986f 0x30ba620c4b308fd))))) (q (q (q (q (w 0x13e445e83f90722 0x28fc02c8a189887 0x43c3934059855e 0x4cc39340ff81fe) (w 0x44c1674c458262 0x109621285e8988f 0x1066295856d0831 0x290625c8a41188d)) (q (w 0x11fc574cae90c0d 0x12e4520ca4104b2 0x205c43a891312c2 0x13bc4a186949227) (w 0x22e421784350cd6 0x15ac2a686550292 0x165459944ef872a 0x7b432f80b28cab))) (q (q (w 0x1aba059c06500e6 0x51455a81ed031e 0x2cc33a86cb008a 0x9b433d81930836) (w 0x2c2437a86f10646 0x4a445e884111ee 0x15ac1ca82af130e 0x8043c788530a56)) (q (w 0x12d44328895102e 0x128444184b1111e 0x26f448d404590ea 0x15940a2827701be) (w 0x192c382838f0cea 0x2ce157843715ae 0x15940268b6b0e05 0x9241478277044e)))) (q (q (q (w 0x248c2c184b1111e 0x205c0fb82af0942 0x1f432a418f8fd6 0xbac3eb81070e06) (w 0x2cc3b5818f0482 0x160c44184b510ca 0x2e8c491812103ee 0x261c3f588170f8e)) (q (w 0x2ce258888f0942 0x17c0398633044d 0x12d443281f70166 0x8c4022889d0b06) (w 0x21d40e981d1039a 0x229c489878f102e 0x7845078028808b 0x1e3c3fe82590a62))) (q (q (w 0x1c4c39f87028167 0x26f4124891b05de 0x14b458282770642 0x964059889503b6) (w 0xb2c3f58bd70592 0x2ce4538989114e 0x219403b8c2309dd 0x214c2c38593112a)) (q (w 0x116c3038883111e 0x1ff4574878f08f6 0x63e12c82cb0c72 0x12d42508bf51105) (w 0x18e444787fd031e 0x2ce45380b3113a 0x63e09089d30289 0x4a44fe866b0289)))))))))) (q (q (q (q (w 0xb8c0f38883130e 0xabc16780df031e 0x12c4447856f072a 0x219403b84a11106) (w 0x8520c7c7fd096a 0xef43d6428f94ba 0x1c1462185210d0a 0x19c433a88c10d1a)) (q (w 0x6a445d83970cd6 0x1ff403b88531146 0x63c4c38129111e 0x1284432888f1106) (w 0x1e3c0dc84b50962 0xb261d78a1c831f 0x195a165cae31139 0x220c01483218b0e))) (q (q (w 0xb2c2c98bf488f7 0x1ff43c7847b0c0e 0x244c02280b3031e 0x262443a88a7102e) (w 0x150c0f14045914e 0xdec0f140b38076 0x11fa0c7c477163a 0xb2e059858d1712)) (q (w 0x2d9a23dc03b17a5 0x78c0c782cb06f6 0x29a43d8418f88f6 0x11cc31d882f17ee) (w 0xb2e3c7845f08ba 0x2604239c3071715 0x3014165847901be 0x96c43280770b0e)))) (q (q (q (w 0x7740c7823b04b2 0xaec0dc847b03c6 0xb2e453878f0ffa 0x97457e87551139) (w 0xdc23a81e303ba 0x220c31c888f0576 0x1e3c25a88650942 0x2fd444e44ef8ffa)) (q (w 0x12844418afd0b1b 0x2772319c25d096a 0x5ac38188bb071e 0x2fd444e806712de) (w 0x1e3c4328077111e 0x1dc4178bf70f62 0xe040c1878f10ca 0x96c31980b30a82))) (q (q (w 0x223c15d81dd04b2 0x13bc25088830c72 0x6e44178bf70f62 0x1e3c25a886500ee) (w 0x2f042c640b38ffa 0x273c22e85450b6a 0x223c2c3838708fa 0x128444186390166)) (q (w 0x2ce3fe84b509de 0x11f40c1845d02dd 0x8ec12c800b0076 0x2cc52781df03c6) (w 0x6e44178bf70f62 0x12d443280770576 0x18ec27787fd0f1e 0x167))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,465523892125557326400555437718122614956036),(2,589330793883514454853947883652),(3,207993875794555023565875363844),(7,119860593524869),(9,163),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,153933305790469),(16,99135754459968184181366789),(20,8412530502476195242009),(21,11363505130768278126597),(22,8560104494653659848837),(26,1148512474322190486),(33,1288081174635429895),(34,1144005023517802548),(36,886453928013460644046087454743),(42,972895727750684820),(44,140200686035079),(49,1261055727171215367),(51,9187550532977523703905),(60,178283314408939000453610389508),(63,8560262138234951311495),(65,1117003218775326857),(69,62871559003799854209179781),(86,761165517469425716),(87,47522051017484428944849675546773340177),(88,2398346974700297912356),(89,5152348599059173190823991896424501),(103,136901277950004),(109,117661972979867),(113,15089819494548301324294),(123,15717068780757343856017412),(124,25388475337673277540712452),(127,7896021699202881994838),(143,428359293447726618612752400430),(154,972895727750684807),(161,1896029188494884872),(178,210019539738718),(186,13134635782615975370788),(188,467994533489602041545992814728),(189,62870636581021727692275848),(197,31434469665959508711882760),(199,75263602223827742281236645),(211,11363649245956354228265),(212,153937466564616),(213,69292256797301140698157940413340917796),(214,124834577955048839111696463),(215,235859270705246),(218,117110874595380),(219,127558718431395),(223,89464348029149190027550728),(226,13134536697924534214661),(229,148380726297219542958095070402592029057028),(235,125906229338245),(238,810742502202318980),(240,1026915284316102788),(241,1026919682362613892),(242,1026919682631049348),(246,1324083581899038726),(247,1324114368627269638),(249,127006881996969),(255,1035923583082487942),(259,238052790771771),(260,11806389120873141706761),(261,8194826372417464354146006098804744),(262,136904701550745),(265,314470321470447065917869735980),(267,38387453524891685003911241),(268,8265100717857529208985),(269,7969952812676565639318),(278,140204444541154),(280,16711876777),(282,1261048030589820948),(284,9187446939739324186772),(286,3837215526049129201672),(287,89619996655748),(289,1035941177416278159),(291,12544240880419607224340),(292,102266259734690),(294,11807303351597028188180),(295,14021128834667986165805),(298,63473212966837899587181743815665336364),(309,13208337187768711503919),(312,860289795288826018),(315,16040476847),(316,136903425990740),(317,1121523315170943126),(321,17614096561584327188257083269163917359),(327,31433842382078812268707848),(329,58337533764408135539343493),(330,106115355779234),(331,837766849014022289),(350,126035018141776923609833493),(353,3209972179398599802899),(356,1044962122512654543),(357,628938829810302040481767342133),(363,136904768659609),(372,124826092160020613624643610),(374,8043501078399339872396),(378,124258908332187),(379,117661972045910),(380,1126006022332702874),(385,136904701550793),(392,1040437078246555688),(400,136904567349461),(405,1441221704109383721),(407,210015244501051),(421,8523359642336575635606),(422,9187519006130528878756),(424,80273342496835),(426,188022797295683),(427,8376949633909195151592244694401028),(428,548888),(429,887298196832829572),(430,896305396087570564),(431,950348591616016516),(432,124804368744580),(434,2576128489249363536905600749805621),(435,13134550210374361784393),(438,262470492295739760873408970758),(440,107598235323386772274356229),(441,11953868503918762827780),(442,11953940565911115702276),(452,954875284611965060),(453,1026932878649892996),(454,1026937276964839556),(459,3468379739158829252615),(462,12618036868861837647879),(463,12027664488512367419398),(464,262474119257666047147497807878),(469,65894390187793823386845316),(473,963883583378350214),(474,1035941177416278150),(475,574473699433001609407595872390),(477,115758447712288025130352676),(479,12148048020),(480,12618144956902162448454),(482,12654934852911363571780),(486,12101532540046194319368),(487,7859258841836291661972),(488,8523413694880100516009),(489,169328750534692),(491,9408956488511255027847),(494,8560262142083443769477),(496,15053020595190753755202),(498,923326993851793540),(500,14093884496543895789647),(501,932334193106534532),(503,126034243319974085320417305),(504,986377388634980484),(505,4237626167425694378096510758657176719948038148),(506,65894242622850078675615876),(508,193520556818509),(509,107598235323386771133341701),(513,70126147164364328548991125),(519,886468435123296013549608493126),(522,2150170653798176453410861072367660),(523,109414159007879),(524,108211847827263496127111209),(529,972895731106570390),(530,8707908152267560771760),(540,262470492148165809933201719312),(541,262472305868950137102397882384),(556,14757800630218742456338),(563,981902380739747986),(569,2398315440155379531784),(573,118761551339653),(579,1540278906820042759),(584,122608969900183),(612,1837528577726857282),(615,122608030015634),(616,122060220833945),(618,1126021967331434643),(623,572004986935361601),(629,262472305868963647901279993884),(632,122408425186410819356295234),(640,12618144960200965808201),(641,188022595969049),(643,314470019275912684101796749334),(658,118209446748295),(663,15436906723),(665,193520556695625),(669,21475369019),(680,7969952790685863182469),(682,15680227915793647058982),(684,1441187618913329169),(685,12953485364),(691,9150657041529354633318),(699,1040457422299799716),(700,130857387729065),(704,1031444175731146949),(706,262474421489161483201370275844),(717,8302034751047320445073),(720,876630),(721,1711498158716493877),(722,14647106653327127003140),(723,15089828501747556081668),(724,208914457518133),(725,8523427204029648019618),(729,1121518367436087446),(733,130307430383788),(737,38386863116470442543939631),(738,945896811412547758550583722047),(739,1648386740299874350),(745,77077839584549018143350918),(746,1144045712428294318),(752,116558433886232),(754,69825498456117),(755,70126220951326327857004706),(763,968391031363379333),(764,1148548762098712766),(765,138001461330070),(770,14905541226988472623148),(775,1783483732259881026),(777,9408969986663605567636),(779,139654822838458),(788,16846110911),(792,107598235323386772274618404),(799,136354475802751),(800,119998505593084561551015940),(801,2109625644956453574011460675485704),(802,49183545467200383874201322732220628996),(803,13134545706772720951337),(804,139652204839009),(805,3579091736498750930966),(806,32038895664264827327799312),(807,1823994134176776196),(808,1842008532686258180),(809,3800466176181677531144),(811,136904768676053),(812,3547445),(813,136904768675993),(814,32038674249289998237229062),(816,3481873),(817,3547409),(818,1040437628338716822),(820,2398355975300804935697),(823,1031443076219117701),(825,3514649),(826,3547417),(827,3350811),(828,3383583),(829,3547423),(830,572004986935320601),(831,423386198627786759),(832,3252519),(834,3350823),(837,69825498456124),(838,3481897),(840,3547433),(841,14352044320389790793794),(843,89464237222577360865640456),(844,14905446628856040955950),(845,1842030525603495980),(847,3350833),(849,2531609),(850,3121461),(853,2150190453584585897409895756611588),(854,14794766178158820032578),(861,3547457),(862,3252551),(863,14315051745353585434628),(865,14942340130748496445506),(868,572024229395562561),(869,3481929),(870,3514697),(872,4685909891719535009814),(873,1878068121400131634),(874,116560312934452),(875,80273342496875),(876,1026900988382969956),(877,900800198816596040),(878,14094852773211485651023),(879,954843394345042004),(881,3416405),(882,30528992889953937791459348),(883,3514709),(885,89464237222577360865640473),(887,869298644079460514),(889,3514711),(891,423386199433093140),(892,864771401797632064),(896,3514721),(897,1143994578694602878),(900,3416421),(901,196271013724220),(902,3481957),(903,15033081923),(904,2398355985746165415956),(905,12752167047),(907,3449191),(908,3481959),(909,108504818881517118028062745),(910,141574580437472461531079393268395602673689),(911,125908511531209),(912,269902968788186869195566759980),(913,76775238915492323665715271),(914,122113314269300151913250857),(915,963850593599782998),(918,1035908187637710950),(919,1031441426146336915),(920,684627416702812184),(921,1008886589873487968),(922,810728206269186100),(923,7748727289708030253349767551270977),(924,657604719426961424),(925,51178016225478991900676069276831260692),(927,137454121820307),(928,16644833365),(929,864796144500572316),(932,76773873955536453938405523),(933,567642165411583764375971453972632524103686),(938,3800466176181677662233),(939,1013398437112283152),(940,1477236208014221353),(941,123615875086324775648419849),(944,8080475631340185878675),(945,8449581680390435315848),(946,136903425523796),(951,574474001590633507421867573417),(952,9187433365160310874165),(953,103366241001619),(956,99135643833552435346219033),(957,136354073264332),(965,1711434935388569645),(968,118761551470739),(969,136904231075936),(970,756690503667785768),(974,887298197302730884),(985,9150490364358582894632),(986,7564052382712339865754),(988,11363649242107861958661),(990,89464348038143194538647559),(991,136349710737540),(992,125909249401001),(993,1044962122311188649),(994,1535760461839237140),(995,127006345175209),(996,1031441424804364421),(998,14647012045846229434372),(1000,315820256432433954840263435291243008016516),(1002,108202919607636519910301769),(1004,13208364209366677250121),(1005,75264155684703896891367575),(1006,693271812246254257468029861894),(1007,106114617516182),(1008,262466865185996300688509943812),(1009,1148515773058400406),(1010,1540282755445891091),(1011,1044962121505898659),(1012,12618036865013211799574),(1016,125906229469332),(1020,815247201408360596),(1025,8486403092793753395252),(1033,1711434935388610605),(1037,983027757818548728225922727940),(1045,19647332181198187853430801),(1048,175926223028277),(1049,574469467638996422422275620996),(1051,15385156568508351029298),(1053,99517144924293),(1055,31435023117832309941911560),(1056,57430543936511419664228425),(1057,7859263343234412232836),(1059,6493974569610130817105),(1060,1044962122311188615),(1061,31435650401709160040374280),(1062,13134824931601100324932),(1064,136349240836228),(1066,15384967400829514850324),(1072,1720513056432185438),(1077,31435871776156540690047014),(1080,106114818867350),(1087,12148064406),(1093,1148544912062988454),(1096,1783483730917580844),(1100,262470492369517729969126883367),(1104,15089733919010300411908),(1106,129757876101316),(1108,12618036868861838114889),(1109,12618036870511105556559),(1110,3579091732646768836616),(1111,12752167062),(1112,1116985627528806532),(1113,210015244501054),(1114,1540282755446382614),(1115,1720444882952806462),(1116,3468379737509561810952),(1117,436896997308571656),(1118,1540284404713701401),(1119,9408812373322977894601),(1120,3383639),(1121,1076487865633128581),(1122,255044061059611549399232200712),(1123,3416445),(1124,7564052382712138514580),(1125,136904768561305),(1126,1071984270166614182),(1127,8301994206003068993669),(1128,423386195406520339),(1129,1540282755446104086),(1130,255046176679795866753950859272),(1131,3383679),(1132,4686022493256701952060),(1133,7969952822025367494789),(1134,13208364209916567396422),(1135,977380080823631924),(1136,977386677893398592),(1137,1121515614495211592),(1138,119307279958088),(1139,119302649348120),(1140,119303454654488),(1141,1544781406935744532),(1142,209461327659056),(1143,274854729019115366590001463342),(1144,2398355985748044693540),(1145,194072325898302),(1146,210562987049040),(1147,31133566520765789206003734),(1148,8707894651363880632489),(1149,2892097),(1150,127008761307337),(1151,8523368657784919367830),(1152,115465033918161135642271766),(1153,851279847053607069),(1154,972894631594926281),(1155,869298643609600157),(1156,2810177),(1157,981897982156111924),(1158,689132662241525788),(1159,972894631259349140),(1160,1116976830227316788),(1162,262470492037476332793191841836),(1163,1148549309102653602),(1164,97867877499015),(1165,7084410011351044554900),(1166,117110606307475),(1167,1261037034399662085),(1168,7933005284632488460420),(1169,9187518997880366186646),(1170,118761685950612),(1171,12751913107),(1172,549498532529684540),(1173,12617949332),(1174,574473094970082794893887996036),(1175,105015844151461),(1176,3416373),(1177,1121512861286957129),(1178,7969952819276588228755),(1179,1071984270166769833),(1180,9372062929986299371545),(1181,140200551743650),(1182,3137857),(1183,210560839303216),(1184,64079746868077093224218708),(1185,3383655),(1186,2941285),(1187,972865490711109768),(1188,14647975849154721423385),(1189,15237582613719651172374),(1190,572004987136647193),(1191,574473999819390235344433184790),(1192,136903559987286),(1193,116558702321748),(1194,136903559659584),(1195,1071984268623085677),(1196,102762421292392473237463065),(1197,136903425769556),(1198,896314193254432900),(1199,136903425425472),(1200,136903493230745),(1201,7969898751339095335045),(1202,1148517422325842070),(1203,8560320698775009566884),(1204,1017933926403367090),(1205,136904768659657),(1206,1044961022799618244),(1208,3449175),(1209,3137879),(1210,2398355985748044693524),(1211,175930383802416),(1212,3449161),(1213,9150584978438899777668),(1214,31435650401713008532832264),(1215,1148555905367113890),(1216,139654687866944),(1217,3449129),(1218,31433584114150981452873736),(1219,139652338819167),(1220,139654687866976),(1221,208923115077692),(1222,16644276321),(1223,972895731307806868),(1224,1720444884831887425),(1225,16711868617),(1226,1787965337157812228),(1227,99135643779503741924089881),(1228,1261030437330010129),(1229,572004987136688193),(1230,1017933926738911410),(1231,12617949348),(1232,945824577910268267328631742508),(1233,12618144960200697258009),(1234,9408956492909435797708),(1235,16644841536),(1236,4685896368825353805844),(1237,16644276309),(1238,136904499298368),(1239,136902083592256),(1240,136901278285876),(1241,16711139392),(1242,1783483730447679532),(1243,812120101642940573180854870041),(1244,14610298737421724516418),(1245,1544748417559986184),(1246,7859128224801036189853),(1247,136904230830144),(1248,855778498543108246),(1249,103366241173637),(1250,99517749108884),(1251,15975263202941212065817),(1252,139650863194285),(1253,32039670517597262464794668),(1254,1720444882952634419),(1255,124808865546388),(1256,153937466564628),(1258,124830151204883445431672919),(1259,1117012568047149199),(1260,3449113),(1261,2629913),(1262,1121523316177813639),(1263,30527332525343722908581896),(1264,9408965508355497230498),(1265,117657945956485),(1266,16711852233),(1267,8560320698775009263749),(1268,176473294159880),(1269,22065294554938933353062422),(1270,12617949317),(1271,118761685827731),(1272,1261048030589820950),(1273,136353871487108),(1274,1035947774888738918),(1275,972895731106521223),(1276,70126220951343372166381734),(1277,314470321470415540720478142508),(1278,124825428261900238379884582),(1279,8560302678878136598664),(1280,1144050651304042549),(1281,1071984270167023791),(1282,136904701567177),(1283,8486452625797618516102),(1284,1121523312151003272),(1285,262463238002884740209226858500),(1286,2924825),(1288,71939646583255715068379308),(1289,972865490711134341),(1290,136904701681880),(1291,127006345150639),(1292,140200686010534),(1293,1013431976379195542),(1295,519972560299795235629690440237428496515116),(1296,127008962560166),(1297,127005539614855),(1298,136903627808916),(1299,864795044049420444),(1300,1031423832416747653),(1301,12148138134),(1302,16644841598),(1303,1017928977191755954),(1304,1724914395572043824),(1305,125907236135081),(1306,8301827554674377588872),(1307,13208332683068834390054),(1308,4686022481711024578585),(1309,572004986935320598),(1310,1144019870616305812),(1311,140200686035094),(1312,616559429417506786178071994516),(1313,572004985794428976),(1314,210015244632126),(1315,210015244443713),(1316,1035913683047817277),(1317,69824827367472),(1318,210015244443710),(1320,136904567349449),(1321,4686022485558174400572),(1322,972894631594729629),(1323,972894631594729605),(1324,981897982156210240),(1325,972894629648433300),(1326,163279154626568),(1327,7859258839086304116833),(1328,3137817),(1329,1724930338490368022),(1330,2150158270771006118245676664365097),(1331,4361245458677495114858774585876488),(1333,999917329072046230),(1334,25390246441303524251942918),(1335,999917329072070806),(1336,207993875794555024665588318212),(1337,17614238560735380151456110419145769004),(1338,106397573658627413702680644),(1339,175930383802428),(1340,116561118240832),(1341,13134568226422474448964),(1342,1261030437329993745),(1343,116010624778388),(1344,8560320691628049768612),(1345,8781695141208057897161),(1346,13208337187768912502791),(1347,118211795779732),(1348,959366236432547868),(1349,136904567357609),(1350,871548175553122928988525305935),(1351,175930383802427),(1352,99135754568059523376398344),(1353,119311306506264),(1354,108312969494662),(1355,13134550210372348387364),(1356,7748752016770491247400335016730668),(1357,1720444884026662999),(1358,1148545463832068262),(1359,2398355985746165399560),(1360,13134568225872583925796),(1361,129757943210147),(1362,1589810803387867158),(1363,1044931881915711623),(1364,127558852821167),(1365,117110941851805),(1366,1860056472475123774),(1367,4685968442362645954608),(1368,16644579454),(1369,17114792032),(1370,99135754586070623149301765),(1371,62870636594536924620898437),(1372,1026924081281597608),(1373,76775202125622708045914244),(1374,9187518998430524686487),(1375,176481749901320),(1376,1121515609998917656),(1377,125358553464929),(1378,7969952822025031950483),(1379,210015244632158),(1380,262470492037476332790977060868),(1381,8264952076524132671509),(1382,127555161366691),(1383,1148538315999994054),(1384,1148544913740734662),(1385,1711434935858372661),(1386,12148039828),(1387,1585320401457192977),(1388,7261914757906635710466344683380773),(1389,13134550211474074664996),(1390,972875386315767943),(1391,999917878962176153),(1392,16711983320),(1393,16711999704),(1394,63778253305456582278062212),(1395,569517707998579934010404946054),(1397,136904567333017),(1398,972865490711117959),(1399,8412530547011919970436),(1400,120410819035284),(1401,1116979029519540358),(1402,1044961022799421613),(1403,6493974569610265034833),(1404,193520556761168),(1405,8707903660211597377704),(1406,1121526065091354820),(1407,972895731307823254),(1408,12618036868861838041110),(1409,1035932379846656168),(1410,1121527164602982497),(1411,125908377215139),(1413,56831149985009627423102254061472784392),(1414,136904567349401),(1415,1121524412400320564),(1416,31133566480230643780583444),(1417,1013428127954018461),(1418,972895731307823239),(1419,1126026915805282482),(1420,2213848007114865426452),(1421,1031441426750709908),(1422,118761551708293),(1423,97867676164243),(1424,972894630990553221),(1425,1261048029516038161),(1426,75264081897717705106325636),(1427,8449581680390569533588),(1428,70126220946839223790018693),(1429,13134550210372281212969),(1430,1607818055877165076),(1431,144294679032498808326202026140991415001134),(1432,8264848494286016135264),(1434,1441187619047546897),(1435,127005539770518),(1436,999919528296767623),(1437,1121518367436087431),(1438,574473397570472581674774593668),(1439,972895731106242695),(1440,8560262141533687939208),(1441,38386604889079405816913945),(1442,1031441426146566297),(1443,118761551200403),(1444,1071984270166507670),(1445,720662262378037309),(1446,8560320698774204096645),(1447,136904701575337),(1448,419244659253953566905695262797196106547206),(1449,1044931881915957381),(1450,4685968444013859700798),(1451,1121514519010713753),(1452,62871706577752443885592712),(1453,9150648037628500541540),(1454,118211795656857),(1455,119687567288493311217205314),(1456,97867676172351),(1457,999919528296767638),(1458,11141300371),(1459,70126147096801536703266948),(1460,11363433067675876753413),(1461,5050891985199537661183181553033313),(1462,8302007697010741919892),(1463,125906699329705),(1464,12618144960200697331785),(1465,959366238378950809),(1466,16711139395),(1467,972885831676248197),(1468,1144037465621381325),(1469,227057674674241),(1470,71335183677961894102401192),(1471,70126220694607953212260484),(1472,886453928013460644046087454726),(1473,38386863053418398359134228),(1474,117110136406173),(1475,981897982155882520),(1477,2213847999418284015624),(1478,15638257736),(1479,117111478493317),(1480,959382182505652357),(1481,1540300897388216345),(1482,1116971875176751113),(1483,89464348029142593159110664),(1484,7748194942240954458372908090081324),(1485,15089733919008555704326),(1486,7969952794534355206277),(1487,15385134050510213890067),(1488,9408956496205688545428),(1489,106115691282594),(1490,1261055729318830105),(1491,4685864848026679713817),(1492,8043667713235424002181),(1493,2150190453584401461496005454520324),(1494,63473212966837899587181743815665393708),(1495,127005741097110),(1496,6896281734222595728917461140414470),(1497,124826276812127629019258942),(1498,11363464594523139940357),(1499,2150158270771006118245676865765422),(1500,4685936913317500362777),(1501,127006345150633),(1502,1035941177416278183),(1503,1387199398966370354),(1505,8560329705972452130978),(1506,1387137825644060713),(1507,65287897906426778783719557),(1508,8560329705971915210887),(1509,15235268758),(1510,127558852305022),(1511,139653010145365),(1512,8412526037910505988148),(1514,12080627764),(1515,139650124660884),(1516,8560320698775210991749),(1517,6004321182859828933574743132520453),(1518,7859159740101682143365),(1519,67405252188283597323616392),(1520,15238051029315268386903),(1521,1387141674538803220),(1522,64381941429492603098791988),(1523,9150544413602230616196),(1524,124830151204885094699114583),(1525,120411020501188),(1526,28412966764657727445843988),(1527,896320791397974151),(1528,1117002668414541833),(1529,12618144956902162350131),(1532,10331293683941938372633),(1533,3468379732013882744852),(1534,5497553120163201982489),(1535,6641530511650326749316),(1536,1031441426750709913),(1537,1261037035473543173),(1539,1071984270166769799),(1540,1720444884026638383),(1541,13208904643520984965193),(1542,69218862422772157221511304),(1543,76774648673737808026828926),(1544,8449626716386238996644),(1545,15237582618667453587521),(1546,574473397201542199400822276249),(1547,8560262142083443753095),(1548,1441187619047645213),(1549,487301631484059930168359169164893738811396),(1550,572024230133637173),(1551,732891939054826197901163962393),(1552,107598382910852910686052425),(1554,71335183677961894102368397),(1555,1022439175701061830),(1556,8486484173537817460935),(1557,968382232652865668),(1558,7416370328337436999816),(1559,15053020599039044452418),(1560,118207835963539),(1561,228706941935676),(1562,314467298491707150252615573529),(1563,1121513419298119876),(1564,127558852591779),(1565,9408843898519966613556),(1566,1035942826683719814),(1567,1121513419298078873),(1568,1013427027301310612),(1570,963854443031330902),(1571,959370086871089305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749861,get4 s2749861 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749861 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2a0b5c58712d9 0x11ea059c8a70166 0x2bac0f1416f8972 0x23c20b7c2bb02de) (w 0x5bc05941df860e 0x258445340b3914e 0x10bc325416f8166 0xdc11c41e389ea)) (q (w 0x25aa11cc45b0076 0x242446942cb8b32 0x1552277c1df1062 0x227437883c30b8e) (w 0x22f445c864b03c6 0x278c0f287230b56 0x22440f6824b1382 0x1a0c27783230652))) (q (q (w 0x19444ca864f0e56 0x2fb41cb80e101da 0x220c4c388650252 0x1fac2ca86570596) (w 0xaec0dc88531146 0x20bc183878f0402 0x2cc45389890c76 0x128411840b382de)) (q (w 0x21d4059804482df 0x1940238148808b 0x1dc52e86968167 0xe5e22f8ac483db) (w 0xd321e1c50f16c5 0x4343d8434d8a5a 0x15060868c4089df 0x57c23c80311085)))) (q (q (q (w 0x15560cc854115da 0xe8e1d583a3001d 0x11e21d5caa50a41 0x163623484e3121a) (w 0x2d3a2d5c2891495 0x2408e45c7895a 0x15bc38d85528c67 0xec458a464f8a56)) (q (w 0x197e26e88de8cab 0xbd430184d30c2d 0x1a5651888b285eb 0x180a06ec2b901b9) (w 0x3440698495099a 0xae62da88a481a7 0x7f451044cd8b02 0x2ce41da46af8762))) (q (q (w 0x1944ca471b959e 0x754608472380da 0x2ec012814a8e57 0x116c249402580d2) (w 0x16dc45247ad8942 0x1fae45589148faf 0x126a421c4ff0a41 0x2b9216dc60105b6)) (q (w 0xf8c5bc408f811e 0xb262b982c8914b 0x125a2e2c5c50c49 0x4e417148df8762) (w 0xe9c60648f1856e 0x41423e4909810a 0x26e2489c37b08be 0x13dc2df88a90b4a))))) (q (q (q (q (w 0x127c22d89f68b4b 0x13cc48a4961900a 0x67c15380c489e7 0x18e42c6880a92df) (w 0x128e22d84a3102a 0x1a340df84d71759 0x1384335867111ae 0x22941c5458d8c16)) (q (w 0x187c22d8b1d08ee 0x45c5f249c18c72 0x138c3cb847913a7 0x116c4e083b912c2) (w 0x2ffa4e0c6391016 0x16cc49289d3163a 0x128c22d89c11676 0x270611887ec924b))) (q (q (w 0x2cec2d980d106b9 0x2b8449245b38f5a 0x249619687108f5b 0x2052319c0110c65) (w 0x128440a47ad8f5a 0xe1c54347ad8f5a 0xddc4e9847e941f 0x25864028961093e)) (q (w 0x30ec4b084e30f2d 0x1eb440b85131016 0x2ad453a81ca92c3 0x1c1453d8537132e) (w 0x19c433a87090d96 0x72e295856b0cda 0x5ec3f682990069 0x2c8c0a5875d00ee)))) (q (q (q (w 0x203c0e580df0f6e 0x237c1c7805700a2 0x30ac1ff8b15101a 0x11dc4e983630702) (w 0x20042508b1d144a 0x30ec1fb87b71022 0x258422d84a30eea 0x202c271879709ae)) (q (w 0xd63d688170a26 0xd1c1a48329176d 0xd440a41cb8a76 0x2c742d98a24806b) (w 0x149a14cc45b0942 0xa6440a43f7833a 0x26e201ac7b7006a 0x245c4f044a38a66))) (q (q (w 0xbc617882708b67 0x103a3d6ca9308f1 0x13dc0d6440f881a 0x4cc09886de835b) (w 0xbac12b827091bf 0x160c01683be84af 0x2842016c1d103ee 0x7cc3b783e3083a)) (q (w 0x19c2ff89bd0522 0x9c618185950cae 0xdbc22a8a850b49 0xd9c29b88a90912) (w 0x1d3c38489710e2e 0xe5429584f70e9a 0x823b7c56b042e 0x11c22a85a506de)))))) (q (q (q (q (q (w 0x22a43ec848906ce 0xe543b7856b146e 0x25c43a6870909ee 0x14ac3a7871712f2) (w 0xd9e26e88e68043 0x15341b38c0b0041 0xd9e3a7871706b2 0x122011c02306e5)) (q (w 0x230424484830be2 0x49c50540499286 0x48c3e643738246 0x1f361d688488edf) (w 0xb3a232c46512d1 0x22ba3ecc2af05d6 0x36606a87d901b2 0xbcc49580d1115d))) (q (q (w 0x14b406c860305de 0x2bd412440d9855e 0x36400b852d03f6 0x1f641578b1e8fb3) (w 0x151c12f82d2915f 0x291c43b425f83b2 0x22bc12f85e6922f 0x14b400b80d90fb2)) (q (w 0x100c51440d9855e 0x28ba2f3c1db169a 0xfb4169824908ce 0x151c1d984030b6e) (w 0xd7400481db169a 0x157c50181b303fa 0x364157852d0ac2 0x100c3e6835a88cf)))) (q (q (q (w 0x76412f85490072 0xe606c82af0a5a 0xabc29681fd1791 0x100e2eb854484bf) (w 0x364296825f06b6 0xabc29685e708ce 0x6c42eb854684bf 0x97e296846704be)) (q (w 0x52233cb070fcd 0x180c22e858112da 0xecc02d82e705e6 0x2bd412482af0aba) (w 0x97c233852d1552 0x279c1ad42f38b96 0x2a5420143b38a92 0xbcc2b181fd0766))) (q (q (w 0x97c23380d90a5a 0xd740ed83b285e7 0x14b42b0855f03fa 0x157612f846701b2) (w 0x1574179837b0805 0x157a12fc52d04be 0x2a541ae85450bae 0x14b406c83b303b6)) (q (w 0x2a8c2eb856085e7 0x6ce29682f30366 0x3a179c3b11091 0x100c1ad83850b96) (w 0x7ec01c8249133a 0xabc2b1855f1872 0x97c17981b301b2 0x26745e143b38a5a))))) (q (q (q (q (w 0x76c2a48385001e 0x364157803906ba 0xebc29682f30366 0x2cf201cc25f0766) (w 0xe400681b1036e 0xbcc0d983b30752 0x362b9852d04be 0x219201cca470ff9)) (q (w 0x288a06cc859148e 0x1f8c51e41b38276 0x25da0dbc2af138a 0x180423b425f93d2) (w 0xebe15a892e870b 0x26521d9c37b0fad 0x303c23e440380c6 0x157643a88171722))) (q (q (w 0xfe429084d714e5 0xd04128861c8abf 0x9bc56345738612 0x1f14236426f9166) (w 0x179e09b8c448baf 0xa4a3e2c11913a5 0x12bc48242938476 0x63e25a818e8faf)) (q (w 0x141a3ecc56f136d 0xe440f145078b7e 0x6de56a81b683c7 0x20aa40dc3551035) (w 0x384161482b8512 0xd561aa86408587 0x1d2a119c2330505 0x8cc59742839262)))) (q (q (q (w 0x241c0b682f88467 0xde415c416d8c2a 0xbe615b87608573 0x289a320c1f30ff1) (w 0x191c443474b846e 0x24f453b4761910a 0x16e420447f9948e 0x2e8c16f40ab8156)) (q (w 0x60605381808813 0x294a2dcc105168d 0xda43614849865a 0x12141ab872908aa) (w 0x235c46083530b8a 0xad43e0824886a7 0x23ac3f443698bfe 0x114c12347c188a6))) (q (q (w 0x23ae2b88b96915f 0x1b9437485f3138d 0x17ce07881c312b2 0xf460fb83d113f1) (w 0x19ac33a87050359 0x24160ea82288dcb 0x62a497c9e315dd 0x3c437b49598512)) (q (w 0x1364272843a8def 0x24be49781b68877 0x1d6e0a3875b0295 0x16ea0afc10d02bd) (w 0x9ba130c261080e 0x1a4c35f440789ee 0x1d6c36080228b77 0x8e0318a6d0fba))))))) (q (q (q (q (q (q (w 0xd626e8035100d 0x2a4235fc1290911 0xe0c23f49618722 0xa5e150829692d3) (w 0x202a150c4531471 0x2c3a01ac639006a 0x201c1e5851f1616 0x1b2c33588c109ba)) (q (w 0x202403b814b0ce2 0x15a431c880b006a 0xf2c2bd88028797 0xd8c23f80df0772) (w 0xd440484dd100e 0xd4a1e5c6391016 0x205c3f4860b09ee 0x25841f0862f0b4e))) (q (q (w 0x2d9c4068bd106de 0x19c446086cb0796 0x37c08b814b0cd6 0x11dc23f879708a2) (w 0x1dc26b84e109c6 0xd8c40488011022 0xd426e88070402 0x16ea1a9c6391016)) (q (w 0x8c372858d00d6 0x18bc40b84f711a2 0x2d9c407880d0ada 0x80440088110f9a) (w 0x17f427084d71012 0x11fc3e280df186e 0x138c3cb8b2106c6 0x156c3ff84dd100e)))) (q (q (q (w 0x201431c880b006a 0x2fac485402386a6 0xf6c3ae841d0886 0x201c02f807107be) (w 0x164c31c880b09ba 0x30dc0c78a808797 0x20142c98022831f 0x287a011c9c106a6)) (q (w 0x235c19588130dba 0x1bec35d88c71182 0xd4e30587050dfa 0x287c48a82070ea5) (w 0x13dc5468520840f 0xa14476881287bf 0x24f419544438612 0x181410388b30a3f))) (q (q (w 0x135c1a983df0d86 0x13dc27088011022 0x18e4405860b0886 0x101a1a9c55b0ffe) (w 0x6b21efc32b127a 0x163635886b90e02 0x1ac0a580df08f1 0x163454789b5132a)) (q (w 0xf7c10386e500c6 0xd4c228845508ae 0x182c27b84e10886 0x201c40488011022) (w 0x1ffc11887ed09ba 0x18e440580350ab6 0x6f411e458d97aa 0x10d448a85a5037b))))) (q (q (q (q (w 0x13dc1ce856f12fa 0x63a2d2c3c108aa 0x1694402818f86f6 0x23041ef88011022) (w 0x203c1f488b3064e 0x13dc56385bd160a 0x205c46b860b1012 0x163440685870c5e)) (q (w 0x8c43f684dd100e 0x202c01a855b0ffe 0x63c40143278c72 0x2b1c2de8b05064e) (w 0x18bc40b84f711ae 0x201c2c6880d0b0e 0x18e4405823109ba 0x2c120c7c0351012))) (q (q (w 0x543ec880f0b96 0xe0439a845d100a 0x742dc847906f6 0x37c538879708fe) (w 0x18c0a4814b09c6 0x20040c7866b0d8a 0x201c2c6880d0046 0x202c11887ed09ba)) (q (w 0x8e01a88090c72 0x1dc402837b0795 0x201c2c6880d0046 0x202c11887ed09ba) (w 0x164c16b40238c72 0x8c60118775031f 0xc9e31c86d51015 0x18e440582310da9)))) (q (q (q (w 0x8c16b87748463 0x2642011c0cf100e 0x18bc40b860b0042 0x161c2bd880d101e) (w 0x1ffc40088110046 0x202411888050ab6 0x8631c880b006a 0x8e01084b9064d)) (q (w 0x2a3c01381ef0415 0x4342875b07be 0x1fb43ed8922819f 0x26e40018723019e) (w 0x148421783e10d86 0x1a444b887010fca 0x135c27086bb0cea 0x2a6c3a9874f0ea2))) (q (q (w 0x13dc2bd80670b7a 0x1edc404822d102e 0x1dd440288011022 0x156c3ff86391016) (w 0x2132001c0350a9a 0x12241b78221077a 0x1d744b8881b054a 0x1c1c21b874f1372)) (q (w 0x253c45984d709c2 0xc8c0f184f717d2 0x18bc5dd8121102e 0x20443db81f71246) (w 0x15ec31c880b1002 0xe444be40cf9012 0x81e10381ef885e 0xf7c22184e108aa)))))) (q (q (q (q (q (w 0x204430584f706a6 0x1ffc31c880b1002 0x2f444d880770ab6 0x20343ba80cf0fda) (w 0x14a429680351012 0x8c40280030bfe 0x205c09486d08007 0x8c3ba88030c5e)) (q (w 0x156c3ff86391016 0xd440440038006 0xee432f40038006 0x18e440580210006) (w 0x8621785208007 0x1612011c109178d 0x22f409487e5003e 0xda4170403589f2))) (q (q (w 0x24448240cf8fbe 0xe00188148213 0x2a0a105c4d711dd 0x109c1214231984e) (w 0xc9e37780028487 0x8c21a9c4f90755 0x2692118c3a9094a 0x184c00143cb8a2e)) (q (w 0x11561578b72884f 0x2c922adc60b11b1 0xdec5938967006e 0x24822c6c4b50b26) (w 0x1356308851509aa 0x2e7a1d3c3a707a9 0x13417242ad855a 0xd741ea45a5809e)))) (q (q (q (w 0xf5609d81391856 0x4e44f783c30745 0x2aac00143c3894a 0x7e405a827c8b77) (w 0x9f6198891483f3 0xcc622f813d17ad 0x84a309c4dd12a5 0x2fcc15f421389c2)) (q (w 0x1d4c3a7865912e2 0x1a64392465f9536 0xda41e846998656 0x15d455485dd159a) (w 0x105c4ee43698a5a 0x77c54a832303fa 0x3400182a9056e 0x179402241df8372))) (q (q (w 0xc11684178a8e 0x1b462ba852d001a 0x130a232c4650031 0xe1c1bf800f133a) (w 0x16d4124846506b6 0x2aa428e86d10b6e 0x15d429680670b96 0x1e8a1bfc4dd027e)) (q (w 0x6e402281830cbe 0x16b42a38afb184a 0x1824269892909c6 0x11d42378581162e) (w 0xb9c261838f0646 0x1f3417989dd00b6 0x16f428e837f03fa 0xda418385cb045a))))) (q (q (q (q (w 0x4fc2ba852d00ce 0xdfe006800309ba 0x117446b8a9b10cd 0x185456986030e7a) (w 0x3c124860b133a 0x5ac2d685b7008a 0xdfc57e834d164a 0x172c554822d0b7a)) (q (w 0x15d4296806706d2 0x5ae006800309ba 0xad412485b7082d 0x14b4554822d02d6) (w 0x3400184dd0aea 0x1f2c250846682d7 0x5ae2ba84dd02d6 0xc25c85e50f1d))) (q (q (w 0x105e13c877e86ff 0x1794441437f86fe 0x5ac26e837e88cb 0x181c006852d045a) (w 0x1f6c13d416b8aea 0xdfe31d8a7884f7 0x2e921b4c3691515 0x208454d87530cea)) (q (w 0x19c3f785bd0942 0x14b4116882f0aea 0xdfc16b8777142a 0x14b40338369103a) (w 0xdfe31d816b0aea 0x137440f845d0b19 0xda41bf82b914b2 0x19c006863b0b96)))) (q (q (q (w 0x5ae0b585750a5a 0x16b415cc5ef15a5 0x19643a285470582 0x175c37486e70372) (w 0xc1c078845308da 0x119e18387f886ff 0x208c43b846d911e 0x3400184b10942)) (q (w 0x11be296822d0c76 0xb1c56584ad122d 0x1d1c39e865911ae 0x21a4183860b15a6) (w 0x12c60018823111e 0x1cdc3c780f110e9 0x2b4c39e88c111ae 0xafc16385ef0bea))) (q (q (w 0x2e943c744d3860e 0x235c33980d9148e 0xe206cc6a10d52 0x134c35080d911ae) (w 0x3663058c1c8073 0x2b4a01cc0391106 0xe400144d38d4a 0x20bc5a188208073)) (q (w 0x1fbc3bb881f103a 0x12fc25380030072 0x16b40dc84b10976 0x18ec0068afd069a) (w 0x11bc2968575045a 0x223c5bd873c8073 0x18ec31c8823045a 0x77c301434d8a5a)))))))) (q (q (q (q (q (q (q (w 0xf9c464861701b6 0x8ec2eb838901be 0x2df457d81b90076 0xd3456985ad0a8e) (w 0x114c1bf88e90772 0x182c183857510ee 0x223c43484e70f4a 0x18e4411852d045a)) (q (w 0xe41b1863b08de 0x52a06dc00d0006 0x216c42a80770cda 0x2c3425587831596) (w 0x208c434830701b6 0xe41b186390fee 0x18ec006800308de 0xe60b585750c0e))) (q (q (w 0xe601c83690af1 0x17fc3e1848f04f5 0x181c0fb82df05ca 0x24cc42b40db8b06) (w 0x77e184869a82d7 0x17d42f684d30581 0xae4160422d860e 0x27243a18ab88477)) (q (w 0x17cc40e427b8e26 0x6aa15cc825103e 0x285a0d5c1c31262 0x240c16743098676) (w 0xda619a8a16869b 0xf7c27084d7040d 0x99444c420789ee 0xa042af426589c2)))) (q (q (q (w 0x13e429d8349050a 0xe26014800286ff 0x1cca1a9c12906a5 0x1d9c03f844d07ba) (w 0xb1c49886b30ab2 0xea425589ef060e 0x15ec2f980f110b6 0x196c3c1407f8386)) (q (w 0x30ca03fc57b00fe 0x18bc44785710356 0x1fc43484a1060e 0x216a03fc039110a) (w 0x1fe03f83dd940a 0x1fc43b862f08d9 0x30d43c1407f937e 0x195c43485c707ba))) (q (q (w 0x18bc44783070af6 0xf743fc887687bb 0x223c01c8885060e 0x26fc03f87f70c5e) (w 0x15842ee83d080ff 0x3444ae43d183ee 0x177412b89371256 0xf765d787c7055e)) (q (w 0xe3c3a789710911 0x21dc3208a470a16 0xd8406881391236 0xf441ee8227009a) (w 0x1f1c0168baf0242 0x181c15787d303ee 0x18ec411862f111e 0x5ec3b343df8af6))))) (q (q (q (q (w 0x14c2b286690bb6 0xcb40fe827b009a 0x534399895d0f06 0xe457780df01a2) (w 0x223c30382af0fa6 0x15ec31d88230c5e 0x1fc00183df0fee 0x536273886880a7)) (q (w 0x45408d817b8f4a 0x11b6090892487cf 0x216c2b880771309 0x11b4075886912d6) (w 0x139c13c40eb8242 0x79c0758783041a 0x223c3d2891b05be 0x15ec31d88230c5e))) (q (q (w 0xabc17d83df0fee 0x9e2075c3bf0372 0x4f451d820d08a6 0x240c0fd8abd10ee) (w 0x244f683e701d6 0x1f4c09080530016 0xe4442863b1046 0x1fc001862f111e)) (q (w 0x40c083817a80a7 0x6dc51183e70e66 0x2574603417b855e 0x1f4c57780d10e66) (w 0x240c07540d1855e 0x27b412b83e7142e 0x5ec02985dd01a2 0xc157863b07be)))) (q (q (q (w 0xe43e9888500fe 0xae43bb40538af6 0x3460b5886680ff 0x14a03fc07f0fdd) (w 0x138410540538c72 0x235c54d8407035a 0x3ae3a287010e7a 0x22b20b5c5cd04e1)) (q (w 0xf34278417b80e6 0x8f434c832b0abe 0x13f42af41ad80ee 0x138426b8c1f122a) (w 0x24c4346870507a6 0x8f433686710cea 0x1912105c57100ee 0x1dc2b886970166))) (q (q (w 0x1acc37e837e8167 0x1bf43a68a9884e3 0x135c13281ec8573 0x15c403b8129051e) (w 0x24ba0f6c8290386 0x138c3cc42658232 0x9961578264851f 0x99400181ed1175)) (q (w 0x15ec32b8821051e 0x1dc1008053027e 0x7b601c863b104a 0xa430384810985) (w 0xe40f6807f0006 0x18ec029851d0af6 0x1fe10083b9027e 0x2d4c0f989bd1575)))))) (q (q (q (q (q (w 0x1224152838f0442 0x138c4b8875f0f32 0x22cc37d874f15ae 0xb640908be109ee) (w 0x36c49188210646 0x18bc2bd80390cae 0xc4402983b90f76 0x36e31d807f0fde)) (q (w 0x14742bd84c30c0d 0x2d4c1ae41ed80a6 0x19c3e182f30bba 0x19e47880530af6) (w 0x123c5bf88c3126d 0x17fc3038b370a4a 0x36c0f688f100ce 0xee403f87ef0622))) (q (q (w 0x4fc31d87bb0af6 0x18ec53c805280cf 0x15ec033881d12d6 0x137413c40678c76) (w 0x19c3bb807f841a 0x14a033c63b00a6 0xd841e840db89ba 0xabc01686070366)) (q (w 0x6ce0fb88f10af6 0x215a0f6c5e50005 0x36c2bd88590cae 0x1b1c3ac80b283e7) (w 0xb660e1866d0d12 0x1b3438086b70359 0x82c059868f0d1a 0x24c438483d31656)))) (q (q (q (w 0x2e2c07080ed05b2 0xc1c03b85710386 0xe401481ec8167 0x1fca014c05300ce) (w 0x36c2bd80290cae 0xa432b84168053 0xe22014c0db0af6 0x21e43c087f50166)) (q (w 0x14c01c854d0052 0xa60f985a100ce 0x41c5b586411235 0xf74113804d16fe) (w 0x6cc30387cf01a2 0xabc01687c7175e 0x18ec029857b0006 0x19c02985e503ee))) (q (q (w 0x83413c402d81b6 0xa606d802d0052 0xb603385e500a5 0x2e144de81cd02d5) (w 0x147401c84c304ca 0xabc3f3863b00a6 0x238a059c57b0c0e 0x138c3cf80b309ba)) (q (w 0x181c01480530902 0x5ae2bd802d0006 0x14a0d6c4dd082d 0x288c544407f80fe) (w 0x5120d9c2af036e 0x17c41b783bd07f6 0x122440d85210e46 0x25c438087e5090a))))) (q (q (q (q (w 0x1d4c3a787510cea 0x78c26b89b91342 0xae438481b30242 0x1eac27080eb1026) (w 0x15343b6879b0f4e 0x2cc271860b09ee 0x181c0b5807f0986 0xa4240802d0006)) (q (w 0x14c28e857b0072 0x14a014c0670c76 0x4544a0406789c6 0x288c26e80b38f42) (w 0xabc31d8053036e 0x3ae014830300ce 0x1c4c50b80b30699 0x5ae3d087cb055e))) (q (q (w 0x402080fb0289 0x103435683a10cce 0x19ac4b887e50912 0x22cc4ea894f0e9e) (w 0x135c0b5832305ba 0x21bc41a84f709c2 0x48426e8867082e 0x2814181806701d6)) (q (w 0x14c2bd854d0576 0xa014c0290772 0x23fa014c029005a 0x11c42ae402d87aa) (w 0x9941df827b08ea 0x1fc31d80390576 0x21d425080450402 0x2b8c317802901b6)))) (q (q (q (w 0x70c10581a88083 0x220c03b80410006 0x21d425a84a110ca 0x2254451885301b6) (w 0x1fc3c78ae30072 0x18ec3178029105e 0x278c04c403980a6 0x28241a582a5009a)) (q (w 0x11425a84a10442 0x2b8c2bd8bcd10ea 0xe43fe81f700fe 0x14c26e862f0052) (w 0x8c03d835e8053 0x12e452d402382ae 0x116c25084768073 0x14e4b4800e8083))) (q (q (w 0xa033c45d08f1 0x5d4569407f859e 0x36e00783f48133 0x295c08d847b14fd) (w 0x3ee3ca87ee81d7 0x5ae410830b0f45 0x216206dc01501b5 0x1ee20bac4b50942)) (q (w 0x3b4036891f0d46 0x7b617e89748367 0x2620f9c63b1039 0x1a9c32c870d0e8e) (w 0x1c8a04cc307057e 0xeda105c14901c2 0xc64001420d86fa 0x9e6177861684cb))))))) (q (q (q (q (q (q (w 0xb3213dc58108ed 0x243a15cc1d9062e 0xa9c5ac42d9821a 0x297c00142ef8336) (w 0xc0e4e1800285fb 0xc4625b837b1829 0xa18ccb130005 0x3ec18381198232)) (q (w 0x58c17440fb8fde 0xba631787fc82c7 0x821a5c723123d 0x99c3f5402189ea) (w 0x20c41a485f50556 0x1ae4160824d09ae 0x19ac33989311182 0xa126c3070cda))) (q (q (w 0x1a2c3f7410b8216 0x1fcc174863b01f6 0x138412640fb89ba 0xd3626e87f284cf) (w 0xd761f685150e35 0xd3607d8a250699 0x2bba159c2b30005 0xe21d0c6070a86)) (q (w 0xe600184b91482 0x11fc07583a114fd 0xe8600184790c02 0xf1a126c24d0295) (w 0x1bfc2b5897906ea 0xbec3fc82e886eb 0x1fbc00182af059e 0x179417442cf8c76)))) (q (q (q (w 0x1fd431d87ef059e 0xa07dc0fb069a 0xc7400142cf93da 0x7360e6800285d3) (w 0xa166c2cd0005 0xc5c00142d185a2 0x44e0898002862f 0xa169c2d30005)) (q (w 0xaec08e42d585aa 0x45608a8002823b 0xa081c1030005 0x43c0014107820e) (w 0x46e08d8002821f 0xa0e8c1d10005 0xac400142af855e 0xc5618a80028563))) (q (q (w 0xa0e9c1d30005 0x76c00141d983b2 0x77615d81dc83b7 0xc7a0f2c2bb03c9) (w 0x267c001431d8576 0xd364818002863f 0xa1dfc3bf0005 0x271400143d1947e)) (q (w 0xf7648d800287ab 0xa1efc9650005 0x24ac00143e79456 0xfee3c8800287eb) (w 0xa236c8db0005 0x2a24001446f937a 0x11ee389800288e3 0x2d9a253cb450005))))) (q (q (q (q (w 0x17dc00144b18576 0x12fe3f880028977 0xa261cb5d0005 0x86400144d3970a) (w 0x75e0eb80028433 0xa278c87f0005 0xaec565452597ae 0x150e5b780028a5b)) (q (w 0xa2aec7730005 0x2d3400145659742 0x15e662380028aeb 0xa2bdc2bb17fd) (w 0x24740014397872e 0x16602c80028b07 0xa006c00d0005 0xaec31941b7836e))) (q (q (w 0x171e3e480028b1b 0xa2e5c83b0005 0x3fc001445588aa 0x2ce059800281ff) (w 0xa198c3310005 0x295400140eb81d6 0xe15c80028baf 0x21b215cc2bb0621)) (q (w 0xb1a15dc8730052 0x3b45b443118376 0xac418a82d28bb7 0x127422d827a8563) (w 0x1556259855484f7 0x77a11ac23510c5 0x2c845f341df85fe 0x24c4463823a8bdf)))) (q (q (q (w 0xf0c22d87d68477 0x26a44534017802e 0x2c722f9c3070787 0x21422fbc45b094a) (w 0x27dc2fb86018c72 0x5e00b84a508b6 0x22322fbc60b1731 0x18ce26e86158c7a)) (q (w 0x552320c0a70309 0x23cc56b466795e6 0x1c2454b46898ed2 0x16242a2469786d6) (w 0x22021bcc3790b6a 0x18bc23245b58c72 0x11962da88771102 0x179c48c46999042))) (q (q (w 0x3fe157810f01fe 0x3fc2e585e7036d 0x18ec44040ff8d32 0x255207fc0ff021f) (w 0xe822e5c8810bca 0x137448688671582 0x16d443b813f09c6 0x2554232888101fe)) (q (w 0x43c41040ff9102 0x23c25b8762821f 0xae21d0c72f160e 0x107406d42b98b12) (w 0x164447c83db0802 0x11742fe84b706f6 0xe843978b07011e 0x23e60084a70572)))))) (q (q (q (q (q (w 0x2e8c084857b019d 0x28cc2c4808f160e 0x472067c2a306f6 0x11fc2fe845f17b2) (w 0x1624047837b08ee 0x2145a080148573 0x1174258835f06f2 0x11dc33785b90bfa)) (q (w 0xae42c4837b160e 0xd7c21e89088573 0x2c1c22f80db0962 0xe9a1d0c58906f6) (w 0x11da1d3c015087a 0xae41cb8b0706be 0x110460b439786f6 0x17f423643a7874e))) (q (q (w 0xe9c1cb43db8aea 0x162415c83db06f6 0x36a15cc37b17d6 0xb9a06dc45f08ba) (w 0x13e1ec804f009a 0x152a1cbc05b17dd 0xe821edc5b703b2 0xe5c02743a188ba)) (q (w 0x19d44b88034809f 0x1d4c3a784cb09c2 0x23844c388b30cfa 0xc8c49d8ba3114e) (w 0xee44738b07009e 0x12bc446889f08d2 0x15dc44d837b07b6 0xae425a849f1102)))) (q (q (q (w 0xbf42c489670bfe 0xae425784b5111a 0x16244b385fd06f6 0xdec2c4854b0bbe) (w 0x107631b882c8803 0x2c6c44681191319 0x12bc220843d01b6 0x24e2220c2b9096a)) (q (w 0x117c428804f1276 0x1ebc08c8b1b08a2 0x11a41dc88e709c6 0x110415784af111a) (w 0x76c25a849f1102 0x162415c83db0802 0x26321edcb0706f6 0x22341ed882d0b76))) (q (q (w 0xf6e15c84b5095e 0x127c200c4f91101 0xae425a84af111a 0x273c1bc80da8883) (w 0x281a06dc37b1636 0xe84004872b13c6 0x273c06d837911fa 0x2c1c2208bfd1636)) (q (w 0x127c440808f06f6 0xf6c18384b511ce 0xee415c846911c2 0x21443d98aa6811f) (w 0x138c3d789130402 0x12bc44681d50546 0xae425a8589011e 0x2934530814686f3))))) (q (q (q (q (w 0xc8c19b88a70252 0x17fc11b8b028743 0xecc1d085b70a8a 0x12c458d80df03ba) (w 0x23c1bd858906f2 0x239c24f888107b6 0xae425a84690772 0x19d416184028743)) (q (w 0x135c27086f51372 0xe3c31b88a70782 0x1144205843d07b2 0xdc0178b1b01b6) (w 0xde43fd83a1003a 0x16241bd81b9011e 0x213c23483b911ce 0x2204257888d113e))) (q (q (w 0xf6c15c849f096a 0x11345ca88ac806f 0x2632027c04f085a 0x2e8c02740db820a) (w 0x214431b88a709ee 0x220406d898d022e 0x239c58387fb01be 0x12bc44684690772)) (q (w 0x152c2db85ff093e 0x162401b8967139e 0x13e15c84b506f6 0x1bb4455875b07c1) (w 0x8b426b84e104ce 0x13c47083070476 0x11a41dc88e70ff6 0x12bc446889f109e)))) (q (q (q (w 0x226c1ed849f1102 0x16b415c84b50aee 0x259c4e780df0a96 0x13e1bd8589006e) (w 0xb7c08489131161 0x12d45838ba3019e 0x273c2ff83db0572 0xdc2a585b712ce)) (q (w 0x13c151858906f6 0x18c5cd4037811e 0x140c01a404f8eb6 0x19c434687bc806b) (w 0x2402047c04f0ca2 0x33e46b88c109ee 0x36e282850d09d5 0xcba084c1d905a5))) (q (q (w 0x18e43fb41d989fe 0x2b7a07dc7fb01f6 0x14341f0422d8952 0x8cc0e5423b8a0a) (w 0x8ee0ef823a8467 0x99e4318b011101 0xae63bd802913e9 0x8c21bcc50f0ef5)) (q (w 0x12942cd42318afa 0xe862a180fa86f7 0xece2af853309e5 0xc721e0c07512b1) (w 0x18e43c142eb85d6 0x15ac610431d8f1a 0x15842e9856287b7 0xd9622983648807))))))))) (q (q (q (q (q (q (q (q (w 0x10f6076806b1715 0x3ea220ca630c49 0xa8c07d42298452 0x74e0e980fa8547) (w 0x21ca232c63b1119 0x2a2c07d446d8c66 0xe601c8612894f 0xfd4132861308c9)) (q (w 0x12c620b887288cb 0x86427180390f5d 0x22341fa826508ca 0x244201cc63d0c76) (w 0x18ec01c888d09ba 0x20407d40398c7a 0x8662ca80fa8103 0xa4c0628421016d))) (q (q (w 0x21c0cf8237053a 0x67e0868554816f 0xf7a112c22501f5 0xa443d4237826e) (w 0x1e742a088de84cb 0x6e09881330036 0x2142149c51d0639 0x5bc07d429d8c76)) (q (w 0x8fe11f835a82df 0x3ea165c2cb01f5 0x165c07d431d897e 0x2ce23880b286b7) (w 0x6da0b6c24502d9 0x45c02942458072 0xf7e1f184cc80a7 0x307a177c44705dd)))) (q (q (q (w 0xabc20443e38ae2 0x2de00480b687eb 0x23ba069c0d501a5 0x167439040d58b3e) (w 0x7be27a81ee8813 0x10ea210c00b1751 0x654011443b89ba 0xcc622d83308047)) (q (w 0x14ac1ed86190579 0x1b2c56c80fb015a 0x2b6c3e086f10e32 0x114c3f486ed0e12) (w 0x3ea056c36b0ad6 0x73407d429b8536 0xaf62c780fa839b 0x3ea1edc59901f5))) (q (q (w 0x15fc07d44478b16 0xa9615280fa88cb 0x3ea148c29101f5 0x25c07d40938126) (w 0x23604680fa812f 0x3ea044c08901f5 0x21407d407d80fa 0x7460e880fa810b)) (q (w 0x3ea10ec21d01f5 0x7dc07d41f183e2 0x73e0e780fa83ef 0x3ea0eac1d501f5) (w 0x7d407d40918122 0x88611080fa83eb 0x3ea10fc21f01f5 0x88c07d4227844e))))) (q (q (q (q (w 0x7fe10081fe81f7 0x7720f0c20103c1 0x80404d41dd8402 0x276100809c8137) (w 0x1be2100c571040d 0x9740ee4207853a 0x158a0eec5450a92 0xa8c113422383ee)) (q (w 0xa76223854884bb 0x14ac51b89450c61 0x12fe260892c88e3 0x6c41af823f05f9) (w 0x37c391824c8997 0x13842df847d1372 0x132c18382c30cbe 0x25ac36d839509ae))) (q (q (w 0x1ccc37c87030997 0x1c9c31c863b0c5e 0x8fc36b83510cae 0xfc415c835f0372) (w 0x8640d883e507d6 0x132c39342b990a2 0x1cb45c386f90e06 0x30fc31d862f0cae)) (q (w 0x1b5c1a880290432 0xf941af81b9047e 0x1ccc0d883eb07e2 0xf9615785788363) (w 0xd7c61f84dd0dbd 0x18e43998013047e 0x18e439943eb90a2 0x133642884cb89ba)))) (q (q (q (w 0x1020eec58703b9 0x133626686df047e 0x23ac1e9804707e5 0x1dc0e186eb07c6) (w 0xfce380853287c7 0x1932251c7230945 0x85610a8211049e 0x262127c4cd10a1)) (q (w 0x7bc1f08bab0b5e 0x1dc26b823d11aa 0x10f42b682c3011e 0x1b6a047c3070386) (w 0x77436c808f13ca 0xd8411f86d706a2 0x1804399824f0e4e 0x1cb410383eb0e62))) (q (q (w 0x1cf42d1408f8052 0x1a1415280490bd2 0x10dc2de83e10e72 0x1c7410b842d085e) (w 0xa7436c852b0ad6 0x182c27b84e10362 0xe5426b862f0e06 0x23c10c896b0db6)) (q (w 0xd8411f86d706a2 0x1ccc10383eb0e62 0x1c9c014872d0c02 0x1b7a024c851049e) (w 0x12642880490996 0x90418f81ff0571 0x18a430b827905be 0x6d41af83f10c06)))))) (q (q (q (q (q (w 0x1b7c157863b0c5e 0xfac39883610996 0x23e02488510052 0x28c152819d1469) (w 0x67604b82248133 0xb9439f81f5011d 0x111c2f441b19796 0x77631d8828836b)) (q (w 0x18ec4134207913e 0xa6c114423f8052 0xa6c14882488483 0x2425b820c849f) (w 0x8745b2808e841b 0x1afa10ec08d0102 0x9e64318881072a 0x11f214ec51106f1))) (q (q (w 0xae622d8383022e 0x23a1a8c1f71431 0x3e00c8015001e 0x56062804b0181) (w 0x233a00cc10102b1 0x4cc047404b811a 0x62060c94702ba 0x20404740198262)) (q (w 0x1bc5ed41338182 0x634083550002 0x284c09a80fd011d 0x4dc0cb805580aa) (w 0x7d409d82e480df 0x2c8426a8ace81fb 0x3760b480dc826b 0x8a20aec08d0aa1)))) (q (q (q (w 0x2b9c57f4169854a 0xd860ea89e686bf 0x3021bcc387131d 0x2c540474383973a) (w 0x8e41df438792ba 0x24fc31142398236 0xe9e5f583a687e3 0x2bfa1afc45b06bd)) (q (w 0x7fa21ec04d00a2 0x4e447882e104e6 0x190c4344273856e 0x87417182d703ce) (w 0x2343998131056e 0x15ac1ca805f0102 0x892265c029110e 0x250c51b81e70432))) (q (q (w 0x2c4412381b90dc2 0x114c090815b01be 0x132c0148887015a 0xb5a26ac4a7110a) (w 0x135443484eb8432 0x291c3c944d590b6 0x4843f486f30ea2 0x18ec4118029110e)) (q (w 0x12e4434845310b6 0xbac0bf44f389aa 0x7c431789c90e92 0x139c17182e10f4a) (w 0x54c0408733056e 0x21a431d84f3036e 0x249a0a9c4d50972 0x7d41a287330646))))) (q (q (q (q (w 0x54c114822504fe 0x13cc0db8307057a 0x2ec20a9c63b1046 0x1364096850906da) (w 0x1b8c24387e91152 0x54c35886b31182 0x18ec444883d036e 0x114c42d8029110e)) (q (w 0x13cc26a84b910d2 0xbae27387a482a7 0x54411281f51662 0x135425c886902a6) (w 0xebc1134151857a 0x9220a9c2e505c6 0x24ec15a82e503e2 0x73c0a842bd8fc6))) (q (q (w 0x114c26f888f057a 0xe5426a84b910d2 0x208c014888710b6 0x5463e984f30c76) (w 0x3d41a2c9431835 0x7343188b110e0e 0x3d62b5852b0372 0x3d4120c2190481)) (q (w 0x132c056812f025a 0x223c15e8151110a 0x208c3e9883d09be 0x221c42d83950c76) (w 0x12e443484530052 0xd1207ac4f309aa 0x11c40738707008e 0x15ac0568b110c62)))) (q (q (q (w 0x7440ea88850a56 0x216c1ca883d0372 0x21a42298029110e 0x3d400e84d50972) (w 0x223c12082bc808f 0x221c1ca87d309be 0x18ec41184530052 0x135425c886910b6)) (q (w 0x11c07a808d09e6 0x48451d8792808f 0xedc4348b7708a6 0x208c2408009041a) (w 0xf6c04b80290c76 0x12fa056c0470982 0x129c0fa82d70fa2 0x13041ed80970052))) (q (q (w 0xf6c04b822501eb 0x20cc07a815282a3 0xf6c26080ad02a2 0x12043e98047012e) (w 0x2b62c988ca808f 0x11e409084511475 0x208c25c81130a4a 0x3d6317888f0c76)) (q (w 0x208c07a899b10d1 0x2b442d83950c76 0x18bc4478029110e 0x161c2d1854681eb) (w 0x208c07a85290bd6 0x20dc43441518c76 0x231c0a8858705ae 0xdb20a8c62f111e))))))) (q (q (q (q (q (q (w 0xb5c1e4886901ce 0x161c0f582050b7e 0x15bc44485530a9e 0x223c0148887072a) (w 0x11c056885b0c5e 0x17c45b840e781ea 0x1bb438a850101ce 0x22140dc81510d8e)) (q (w 0xa444381a7057e 0x216c317888f01ea 0x208a023c047015a 0x3d4023863b060e) (w 0x39e2fa84de808f 0x223c0148887072a 0x18ec411885b0c5e 0x304c4434151815a))) (q (q (w 0x11c0eac6a10052 0x216c317888f02a2 0x11e31d8823015a 0x221c1ca80e70581) (w 0x11c056885b0052 0x208c183862f111e 0x223c0ea80f50c76 0x208c056885b0c5e)) (q (w 0x89a023c88d0c76 0x2da056c1f708ca 0xc045f140a5814a 0x39e0a98224816f) (w 0x88207ac1f5010a 0x10520a8c2df04ae 0x188c46e8ac704d6 0x54e305852b13f6)))) (q (q (q (w 0x1c2c2d881c70a69 0xfd20e3c30d0b62 0x75618b832703e2 0xed453584c70931) (w 0xd6c0fa825c840b 0x7341104241810a 0x64025813284d7 0x122025c4b30346)) (q (w 0xadc024c081011a 0x7d409d84f08103 0x11e0238876811b 0x302099c0a3108d) (w 0x66404b80c192c6 0x95c10f41a3897a 0x11c3c142dd85ba 0x12412780ac808f))) (q (q (w 0x2d2416f81310672 0x172423281f7119a 0xd442ff8222862f 0x88c02d84028447) (w 0x17fc0fb833705ca 0x93c135405b86a2 0x7dc16f83391276 0x422111c465055e)) (q (w 0x13841d9410985d2 0x70c23582c684d7 0x221438483070ec2 0xcde19283b285d3) (w 0xe8a19cc40b1229 0x2c8409a8921126a 0x283a1a2c013093e 0x10242d44351822e))))) (q (q (q (q (w 0x2ef4173422f845e 0x27842d985cf056a 0x7c44bf436d8026 0xdb6009836d0bf6) (w 0x2a1a088c11107d5 0x7dc54e43af8b02 0x6440668166876b 0x111c0f240cd8326)) (q (w 0x64e0cb834e82cf 0xf6e1548b611399 0xfae4fd8c091229 0x3320f6c2ab03d9) (w 0x2abc3a982690cf6 0x33611585c107d6 0x1b8c46b88b7048d 0x2fc421b8a668457))) (q (q (w 0x34a123c8630ed2 0x1eb2007c00f0a5e 0x1204069c78d021a 0x9a6439845b0f5e) (w 0x20c405581af0d71 0x2ae00983231276 0x6be4ba83731631 0x224429988fb1061)) (q (w 0x6bc07089951372 0xad412481b30496 0x2fc17380b50552 0x23c01e807d03ea) (w 0x91c152862b124e 0xffc20288930ad6 0x213c44f8a87075e 0x13b4431889b060e)))) (q (q (q (w 0x4c28b85150796 0x1c04251814a80fb 0x2c6435481230ce6 0x7d417382a90582) (w 0x11d408280ab011e 0x123415c807d01be 0x213c44f84ed0796 0x1c4203ec863060e)) (q (w 0xd2c3b740ab8416 0x14cc4dc80ab0246 0x1ad435c89d90e02 0x47a055c3071062) (w 0x29ac102836d0816 0xb6c2ee821e816b 0x1dea08fc6030c5a 0x182430881c70672))) (q (q (w 0x15ac05a848f023e 0x14bc018803b0a56 0x283c15c8a871126 0x213c44f8009022e) (w 0xc6431889b08b6 0x1c1407d8659177d 0xaa431683370bb2 0xe5c2fd824b0536)) (q (w 0x2d402e836d00a2 0xc9401889f314d6 0x1f405583230652 0xc1c427889f0a3a) (w 0x1ebc43984d709c2 0x138c1348863027e 0x15ac123403189ba 0xe041ff80bf1126)))))) (q (q (q (q (q (w 0xad41c2824f080a 0xd7c121843d072e 0x145c02989f315fe 0x218c44d84ed0796) (w 0x25ea029c01306ba 0x2ac1918053163a 0x213c44f88630062 0x116c3d784d709c2)) (q (w 0x138c453826910e6 0x243c3bd403189ba 0xf5c45f81350bde 0x14e009845b093e) (w 0x23342fc849105cd 0xc8c0fb8a9d0ac2 0x218c427889f0156 0x14c01885c908ca))) (q (q (w 0x135c27088a704d2 0x138c3d784dd10e6 0x27cc57f40318bca 0x127c34588a7068a) (w 0x13740b7895a80a7 0xdca018c5e50062 0x13f433a83ab1806 0xcdc48a8705085e)) (q (w 0x17605583250652 0x2c409082a90fc5 0x92c14281bb13d6 0x213c44f830700ba) (w 0xf7c3bd407d8026 0x6ec11e40ab8592 0x218c03e8a008163 0x1f622d848101a6)))) (q (q (q (w 0x1f424f8b2100a5 0x14e18388730f5e 0x11cc0dd8b7500b9 0x191a03ec5e500ee) (w 0x217405ac1c3165a 0x21941ae85170b02 0x17942d0807d10be 0x128401483070902)) (q (w 0x10451280df06c6 0x17203ec0130532 0x215c2b780770162 0x1f415d886f106a) (w 0x138c27084d700a6 0x23a03ec03109ba 0x17943d8810513ee 0x289458e862f08b6))) (q (q (w 0x138c3b884ab08b6 0x135c029807d09ba 0xc426e84e309c2 0x1794277878e80fb) (w 0x1f42588a250c5e 0x138c27084d700a6 0x152018c03109ba 0x26a2029c137095a)) (q (w 0x1e4a02ac4ed060e 0x37c02a807d8c72 0x1d940098299144a 0x276c2ac40558062) (w 0x4413940b194fa 0xac32840118052 0x48c264893110aa 0x1c4428686b3024e))))) (q (q (q (q (w 0x36419689a914ee 0x1e0c296883d060e 0xae01880550f26 0x1acc586893105d1) (w 0x1d9c01483070ab2 0x196a029c053032a 0xc401580530432 0x3a015c63900aa)) (q (w 0xd7c211871f06ee 0x2c742c6857b023a 0x116c02084a1144a 0x14e3b2800f8052) (w 0x14c02ac63905d5 0x2212029c02b0062 0xa444380b50642 0x37c2758363060e))) (q (q (w 0x18e44348041144a 0xc4015805300aa 0x294c1fe80da8057 0x213c44f832d01b2) (w 0xc40b8860b060e 0xac4468a2d0056 0x276c11a40538062 0x8c44314055868e)) (q (w 0x27ec204889b07de 0x291416385bd04a6 0x1ac435988d71262 0x29dc0f684ed0a1a) (w 0x22341e1832d01b2 0x1e34078884f0062 0x139426c83070c3e 0x2234516802b00a6)))) (q (q (q (w 0x2122029c02b0062 0x13b428988a70c16 0x118411640b5860e 0x149c21f84450ef6) (w 0x14c2548199016a 0x14e0158031111a 0xc1427685130785 0x2d63d7878d01d2)) (q (w 0x127405fc4e710e5 0x1ad4090814281a7 0x3a41828a77092a 0xc444680b50f1a) (w 0x1ebc273887308b6 0xf8205ac02b00a6 0xcb428689751142 0x2d403680650be6))) (q (q (w 0x5c31a8863114e 0x139c26d84e910e6 0x3a4182884f113e 0x223402987af0f1a) (w 0x1ebc069802b0062 0xac018888d00a6 0x189c20d87e0802f 0x19e446b81910086)) (q (w 0x39407981730d62 0x13b41968b831832 0x5c09f8305113e 0xac02987af09d2) (w 0x139c439801709a2 0x28b401580530f5e 0x5e018802b111a 0xf6c3108bc50425)))))))) (q (q (q (q (q (q (w 0x1b1432c88d7016e 0x1dc2b783c90d9e 0x209c1c7816f0c16 0x208c40e88190eee) (w 0x18ec6158b1513ee 0x37c02083630052 0x16e42668b3f144a 0x4c22d8b1d001e)) (q (w 0xae21b817a801f 0x5c4af84ed001d 0xc626e8822801f 0x5c00780418c76) (w 0xc6018881e801f 0x196438488c707c5 0x1bf407680e10d22 0x2b5c45683ab0e0a))) (q (q (w 0x18ec0184043886e 0x5c00784a100a7 0xa6400b8052801f 0xc42007c013001e) (w 0x5c4d94053861a 0x23d41f4400f801e 0x14412e4065885e 0x30a40da406d83ea)) (q (w 0xbe40fb83810baa 0x2a1c17a81f10a7e 0x41415b88f11862 0xa8c22d806d011e) (w 0x2e8a05ac351088e 0x7d407e8221039e 0x107c0da40d38026 0xbd43bd853f0852)))) (q (q (q (w 0xadc61882f9150e 0x2294069808f020a 0xd444f980b50936 0xa8c22d8037088e) (w 0x1da45f8884a816b 0x66c55b40d390c6 0xe3c1218c3d01a6 0x178c12e40098012)) (q (w 0x22448380c503e2 0xa8c0cd8bdd0146 0x71c0a940d98026 0x182c295856b065e) (w 0x88206dc8d71286 0x11940fb80ad005e 0x2b5c37d80db1136 0x213c44f80d90ed2))) (q (q (w 0x66c05e402f8546 0x2e8c2b4825b01a6 0x15c028806d043e 0x126c0fa80fd071e) (w 0x218c01789f3011e 0x1b600982a308b6 0x127c59089210925 0x1b6009845b00da)) (q (w 0x2f618d819b0301 0x1bec2de80db0acd 0x1da421b8ad716aa 0x133c23b848b017a) (w 0xc8c5d183330bfe 0xe2c0fa80fd05c6 0x218c01789f3011e 0x1b422d884f113e))))) (q (q (q (q (w 0x23a017c0131126 0xbc24f8b210482 0x223430f806d114a 0x27ec2ab402f9126) (w 0x1b4c1dd82ab073e 0x194422c86bd0392 0x104c1f086ad1372 0x1c5c38081911086)) (q (w 0x1d3c3a881270cf6 0x22cc22087530e9a 0x92c191889b0a56 0xb840f381f702c2) (w 0xadc4788c3110e2 0xbc06381050272 0x227c24080b51126 0x182c30f8873109e))) (q (q (w 0x5c41684ff111a 0x138c3d784d709c2 0x2c82017c88d09ba 0x10a036c863093e) (w 0x2bda021c0710ae2 0x34c4be819b054e 0xec4028889b0ade 0xe3c431807700ae)) (q (w 0x14fc61e842480a3 0xa5405583af0a7a 0x37417c8a8705ea 0x23c08282b71862) (w 0xd444f9849b00a2 0x15e009845b006e 0xee424d86650011 0x852004c0130636)))) (q (q (q (w 0x1c24463868d07a6 0x27c433686711262 0xa9c5ee80090242 0x15c402187690336) (w 0x227c00b882d00ee 0x224c0e1845b109e 0x138c3d784dd10e6 0x1ebc26e887300da)) (q (w 0x275c061400989c6 0x10b408282f905de 0x23c04e819b054e 0x1dc2b880d312fa) (w 0x126c431838f00a2 0x224c00489f314de 0x1ebc00b882d00ae 0x1374439845b09c6))) (q (q (w 0x1e3401784ff0c3e 0xfaa004c00f111a 0x24c446b80b700a6 0x2e6c0a5866d0cd6) (w 0x1dc305806507c2 0x144357889a80a3 0x15e427889f007a 0x14fc214841f0bd1)) (q (w 0xbd414a83af0a7a 0x30c406e82f9150e 0x15c0478105056e 0xdc1a8886313e6) (w 0x15e009861f08b6 0x28c18984cf02f9 0x45c005819b17ba 0x1da4021806c8157)))))) (q (q (q (q (q (w 0x1b6427889f0156 0x277c0a58a6107b5 0xf841f9868e8157 0x3b40708b9b0c8a) (w 0x14444d81fd0156 0x70c427889f007a 0x2f7a028c57100ee 0x41417c85190856)) (q (w 0xa9c028808f013a 0xee402187690336 0x27cc30f884f113e 0xe8a021c88d0f1a) (w 0x27dc2f7892105f2 0x10c431849f092e 0x15c449806d13e6 0x5c4168009114a))) (q (q (w 0x138c3d784d709c2 0x187c26e887308b6 0x22343c6802f09fe 0x20b45588013001e) (w 0x9ea004c00f002e 0x22007c50f0a22 0xbe00b882d0c7a 0xba021c017134d)) (q (w 0x1ba004c0090c72 0x138c43987af1526 0x4fc240888d09ba 0x10c00b882d0012) (w 0x5c1478822805f 0xc2021c02f0c76 0xbc31d804316ae 0xbc31c80170012)))) (q (q (q (w 0x5e00982488013 0xc9a017c0130699 0x4c48340438026 0x15e009893a80a3) (w 0x2e8a036c01308dd 0x4c332406f8026 0x2d600982568157 0x257205ec01305e1)) (q (w 0x4c14b40c38026 0x8e0098022818f 0x67a016c0130059 0x4c00d40d38026) (w 0x36e00982368037 0xe1a072c013062d 0x4c16e40e98026 0x3ee009824e81e7))) (q (q (w 0x54207ec01303a9 0x4c15e41178026 0x4e0098222823b 0x2441148a9513fd) (w 0x97a08fc35b011e 0x18e442d41238242 0xf845cd8bec826b 0x9320a1c67f03c6)) (q (w 0x2d7c1f087231736 0x5a0a5c4d709ea 0x23341b4415182da 0x54e02885cd03f6) (w 0x16b42d881b51125 0x84c216830d0c3a 0x192c30581d90b7a 0xa8c31b88a7158e))))) (q (q (q (q (w 0x1e34094882d109e 0x24440839509f2 0x1bcc46387510eaa 0x1e3444d82790dda) (w 0x24431888109f2 0x206c4b985c482db 0x1b0c4dc80ed0e52 0x135c33584e1028a)) (q (w 0x17c30589d503c6 0x7dc02d80ad114e 0x227c42782a308ca 0x13e43c68129105a) (w 0x22040b6854d10c6 0xd5c558405b8012 0x24c446088d30bb6 0x16c4f8866d0cd6))) (q (q (w 0x213c431816d0a9a 0x13e43c68129105a 0xd202dc0091102 0xc341f5416d89c2) (w 0x18dc45382c503b2 0x16140e4839b109e 0x220444f84f907f2 0xfe42c280ed0012)) (q (w 0x22f446985030fca 0x24c446088d70e0a 0x227c336866b0cea 0x226c27c878d0252) (w 0x224c004882d1102 0x66c12d8c2c82df 0x1a4114876903ca 0x74076814500be)))) (q (w 0x1f944c684e10b0a 0x4a444f88bd0a06 0xa8c1ad84f90f1a 0x2441688811136) (w 0x1a602d803702de 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,65969876607802838155950695660552364073),(1,1031430429486719028),(2,589330793883514454853947883652),(3,207993875794555023565875363844),(4,1761333),(6,15504023604),(7,1031448024693006549),(8,136903627268137),(9,140203235115048),(10,7674638256168252833927),(11,12483674284),(12,972894628239057043),(13,8301723966934272868380),(15,153933305790469),(16,1585320400987480137),(17,534853873601235722806479700113),(18,84634842762101855451463685),(20,2040039),(21,3579091728798478139409),(22,574474001664461021613125083268),(23,103915527053364),(24,123159530963008),(26,846835615589746799793427546137),(27,15369674953),(28,12953264180),(32,136904230740032),(33,106115557081140),(34,139649050722388),(35,123159664394264),(36,689131016530862120),(37,1013427027099983912),(39,123622995624126565484666905),(40,106115557081245),(41,1387137825308483604),(42,614078708174885326958870339604),(43,17114325164),(44,140200685658164),(45,9150485864054805495861),(46,144295842289531853893382979116540793004057),(49,1261055727171215367),(50,38387896242242555669504073),(51,120411020501140),(52,6937198172229450459023361689690152),(54,959364588843016244),(55,12953575596),(60,178283314408939000453610389508),(62,16711139424),(63,103366039601204),(64,806228455133192232),(65,1117003218775326857),(66,110510113611816),(68,79723788017704),(69,62871559003799854209179781),(70,118206560108584),(71,9798992004),(72,110510113595432),(73,84122371432488),(75,110511187370024),(76,8301741978034516303912),(77,7379346223155702169641),(78,7379382251952721133609),(82,869289846107152517),(85,127006546428054),(86,127005405282344),(87,47522051017484428944849675546773340177),(88,2398346968101550194705),(89,671110017394835484),(90,12819341489),(91,169328750534676),(94,105015240130715),(95,16644735005),(96,7969898751339095335048),(97,109413353537668),(99,12483698833),(102,211029054255711108461383086262315783107970575255330844),(103,15237582622516415488022),(104,1121513969188143188),(105,123709353599129),(106,33551455035463848864268334),(108,7859182256449746149416),(109,1148536114023440436),(110,7748474770410060284051),(113,15089819494548301324294),(114,1148544908840575016),(115,1044926383082504232),(116,7969961830872345886852),(117,118761551077428),(121,7047507506656709771304),(122,1044945624535982120),(123,15717068780757343856017412),(124,25388475337673277540712452),(125,12483698728),(126,106115556081704),(127,14362550358),(129,86321663205428),(131,117107988783156),(132,8449410521610939695156),(133,86321931657268),(135,14362001472),(136,959350843269857414),(137,117108257234996),(138,86321663090740),(139,8560140528398481260584),(140,117108525670452),(141,117107988668468),(142,140199276494888),(143,68010047252083025527226408),(145,5571488703150309974024),(153,53198639728292135961665617),(154,136902620217416),(161,1182071540700742933386846134506686009466626070),(165,9683596967740300872723095275014672421227149279238),(166,123159530176541),(168,986394432944570525),(169,1044962120096522397),(174,7969952790685863157800),(175,7969952794534623781000),(177,124826092160020613624643613),(178,210019539738718),(179,8596957448203126874152),(180,1044925283235332136),(181,963875883843239997),(182,103373488231170263646658585),(186,1121515618521759816),(188,467994533489602041545992814728),(197,31434469665959508711882760),(199,136903493492889),(201,7121298999746992775321),(206,8560194564996805632040),(209,1013420427614298152),(211,11363649245956354228265),(212,153937466564616),(213,1032507282617047744532183425065),(214,136903425531928),(216,9224331408039077773352),(219,105563183808564),(222,3837215526049128972293),(223,89464348029149190027550728),(226,13134536697924534214661),(227,4501473983878291431469),(229,792313664997628419433094979632),(230,95118829191208),(231,125905692565544),(232,90718635196456),(233,125905154768936),(235,125904350126132),(236,210015244525627),(237,125905155432500),(238,16710983744),(239,1842030526073380910),(240,1026915284114505769),(241,436896997912944662),(242,1026915284114505781),(247,3837359664329499680776),(248,11745419304),(249,136902620020800),(250,11208286248),(251,15503515688),(252,8781505959783715446919),(255,1035923583015108649),(256,172881056715544446207980451137148407848968),(259,876608),(260,11806389120873141706761),(262,574473699359210129510244614277),(267,38387453524891685003911241),(268,16712015912),(269,7969952812676565639318),(270,1049422835884302376),(271,792724804889280552),(272,1044931881714614312),(274,1044926384022028328),(275,1044931881714384936),(276,1044931881580167208),(277,8458787381582317729345535205687316),(279,940864656323144630477227778101),(281,53171269989668312690467255199698788410),(282,10331293683938851233812),(284,1121514519010517044),(285,314468810017930061362248523822),(287,16710942784),(288,110513871708200),(290,84122707066932),(294,144296839352532795393407993016485148786696),(298,63473212966837899587181743815665336364),(304,15906668685),(306,136903559790678),(307,103372308125991632708026390),(309,871541827770124650562340634668),(311,210015244501039),(312,8437744867727084584902979142254633),(315,16040476847),(318,2576128490155799620174094440808492),(321,69288118900976797830923147639467089926),(328,11879702568),(329,15100739608),(333,11879686184),(334,1117016417613045964),(336,4686022481711225905177),(337,12953460776),(338,11879456808),(342,15385134050510213914643),(343,1466420),(344,842263300809064500),(345,12013690932),(349,14227914836),(353,391842307055493139),(357,136903493492776),(358,103366039732276),(359,12617556020),(360,97867541938228),(361,846774597487591476),(362,103365100077108),(363,136904768659609),(364,7969952819276588228761),(373,123155772080213),(374,8043501078399339872396),(375,923344037020311688),(377,1044962122311327879),(379,117661972045910),(380,986374640124461203),(382,7859258839083149697076),(385,103366039478324),(388,140203236147375),(394,103916399468596),(396,1013428127953821748),(398,125904013918248),(399,12617809972),(405,1441221704109383721),(408,76774648808847447054925876),(424,1031442526463303813),(425,3579060207452598640665),(426,14648255077280830267396),(428,548888),(429,15638011944),(432,8560320698775009009704),(434,314468809722822692427899871285),(435,948327659004252305221149712408),(436,127006546477231),(440,107598235323386772274356229),(442,480532537956102448925049766003403422498820),(444,8449581681490282053765),(445,8302034750497564631185),(447,58492522448082074931991714695353958441),(449,972894628239057032),(452,8412152194057900466201),(454,1026937276964839556),(462,12618036868861837647879),(464,125906698272808),(467,8560262144832222822535),(469,29319919473868719998050326),(473,7139670653092971849400732979937324),(474,1148545463832068136),(475,574473699433001609407595872390),(479,11007066164),(480,31434764827383183528214545),(482,12654934852911363571780),(486,12101532540046194319368),(487,7859258841836291661972),(488,140200685781044),(489,169328750534692),(490,97868145918004),(494,7084410009700300652596),(496,15053020595190753755202),(498,117110606078004),(499,11745280052),(504,4686022494354267422768),(507,8302034751047790207121),(508,193520556818509),(509,118761551192116),(512,136353803935839),(515,1720444883154165807),(516,32946918338680239438708780),(519,108211478896886720404004943),(523,136903425425432),(524,108211847827263496127111209),(526,17114792000),(528,981893031400808581),(531,9408969986661927780404),(540,262470492148165809933201719312),(541,3911092594130207391760),(544,4686022485557972779030),(545,549494684238848041),(547,15638241320),(554,117108995465268),(562,15638257704),(563,69824827367477),(566,16644735169),(573,12751790132),(579,1540278906820042759),(600,14227767320),(605,968391031362986036),(609,118211795427380),(617,117108995498036),(623,572004986935361601),(632,11141300276),(643,38387232159456451411697686),(655,1724948480633724969),(658,139648044269620),(663,15436906723),(665,193520556695625),(669,21475369019),(672,1013427027301343385),(684,1441187618913329169),(685,572016532612694076),(686,103364630306868),(690,9408956496203809456180),(697,14020966714974589665325),(705,117110606028852),(706,262474421489161483201370275844),(720,876630),(722,12751806599),(723,15089828501747556081668),(725,572004985794273297),(730,15101247574),(732,118761551274131),(733,117110941655092),(737,38386863116470442543939631),(739,1031441424602669108),(741,963840145755914293),(747,972894631594532916),(752,116558433886232),(754,69825498456117),(763,945824577209174883543120560172),(770,14905541226988472623148),(775,1783483732259881026),(777,14228357217),(778,16644579424),(792,107598235323386772274618404),(793,16644579413),(799,136354475802751),(800,6936754982421794029713),(803,13134545706772720951337),(804,139652204839009),(805,3579091736498750930966),(807,255046176163273530137538510873),(808,1842008532686258180),(809,3800466176181677531144),(810,1040450275608535175),(811,136904768676053),(812,3547445),(814,32038674249289998237229062),(816,3481873),(817,3547409),(819,74959304481359860092436614),(820,2398355975300804935697),(825,3514649),(826,3547417),(827,3350811),(829,3547423),(830,572004986935320601),(836,74958714050410722481479742),(838,3481897),(841,14352044320389790793794),(842,4685896368825488080944),(843,126034354072502719557902372),(847,3350833),(853,2150190453584585897409895756611588),(861,3547457),(865,14942340130748496445506),(868,572024229395562561),(870,3514697),(881,3416405),(882,1265581320789745743),(889,3514711),(891,423386199433322521),(896,3514721),(900,3416421),(903,15033081923),(907,3449191),(908,3481959),(925,51178016225478991900676069276831260692),(927,137454121820307),(928,16644833365),(933,105565801275548),(938,3800466176181677662233),(939,1013398437112283152),(951,1787965337627713540),(956,99135643833552435346219033),(957,136354073264332),(965,1711434935388569645),(985,9150490364358582894632),(986,7564052382712339865754),(991,136349710737540),(1002,108202919607636519910301769),(1006,693271812246254257468029861894),(1010,1540282755445891091),(1020,69824827367484),(1045,2398355975300804952081),(1055,31435023117832309941911560),(1056,57430543936511419664228425),(1060,572024229194113084),(1064,136349240836228),(1072,1720513056432185438),(1077,31435871776156540690047014),(1080,106114818867350),(1093,1148544912062988454),(1096,1783483730917580844),(1108,12618036868861838114889),(1111,12544240881519320178708),(1113,210015244501054),(1114,1540282755446382614),(1116,3468379737509561810952),(1118,1540284404713701401),(1120,3383639),(1122,255044061059611549399232200712),(1123,3416445),(1129,1540282755446104086),(1131,3383679),(1136,977386677893398592),(1138,119307279958088),(1140,119303454654488),(1144,14429765779),(1147,31133566520765789206003734),(1149,2892097),(1160,1116976830227316788),(1162,262470492037476332793191841836),(1172,549498532529684540),(1176,3416373),(1185,3383655),(1188,14647975849154721423385),(1189,15237582613719651172374),(1190,572004987136647193),(1192,136903559987286),(1195,1071984268623085677),(1197,136903425769556),(1199,136903425425472),(1201,7969898751339095335045),(1207,7674714813513627435144),(1208,3449175),(1211,175930383802416),(1212,3449161),(1213,9150584978438899777668),(1214,31435650401713008532832264),(1216,139654687866944),(1217,3449129),(1219,139652338819167),(1220,139654687866976),(1221,208923115077692),(1222,16644276321),(1225,16711868617),(1226,1787965337157812228),(1228,1261030437330010129),(1233,12618144960200697258009),(1235,16644841536),(1237,16644276309),(1238,136904499298368),(1239,136902083592256),(1241,16711139392),(1242,1783483730447679532),(1244,14610298737421724516418),(1245,1544748417559986184),(1252,139650863194285),(1253,32039670517597262464794668),(1255,124808865546388),(1256,153937466564628),(1260,3449113),(1261,2629913),(1265,117657945956485),(1266,16711852233),(1269,22065294554938933353062422),(1271,118761685827731),(1272,1261048030589820950),(1273,136353871487108),(1277,314470321470415540720478142508),(1278,124825428261900238379884582),(1279,8560302678878136598664),(1280,1144050651304042549),(1286,2924825),(1293,1013431976379195542),(1295,519972560299795235629690440237428496515116),(1302,16644841598),(1308,4686022481711024578585),(1309,572004986935320598),(1313,572004985794428976),(1315,210015244443713),(1316,1035913683047817277),(1318,210015244443710),(1320,136904567349449),(1321,4686022485558174400572),(1328,3137817),(1330,2150158270771006118245676664365097),(1339,175930383802428),(1351,175930383802427),(1354,108312969494662),(1357,1720444884026662999),(1359,2398355985746165399560),(1360,13134568225872583925796),(1366,1860056472475123774),(1367,4685968442362645954608),(1368,16644579454),(1369,17114792032),(1375,176481749901320),(1377,125358553464929),(1380,262470492037476332790977060868),(1384,1148544913740734662),(1387,1585320401457192977),(1389,13134550211474074664996),(1390,972875386315767943),(1397,136904567333017),(1400,120410819035284),(1401,1116979029519540358),(1404,193520556761168),(1414,136904567349401),(1416,31133566480230643780583444),(1422,118761551708293),(1428,70126220946839223790018693),(1434,1441187619047546897),(1443,118761551200403),(1445,720662262378037309),(1448,419244659253953566905695262797196106547206),(1453,9150648037628500541540),(1458,11141300371),(1462,8302007697010741919892),(1467,972885831676248197),(1472,886453928013460644046087454726),(1478,15638257736),(1479,117111478493317),(1481,1540300897388216345),(1485,15089733919008555704326),(1491,4685864848026679713817),(1494,63473212966837899587181743815665393708),(1497,124826276812127629019258942),(1498,11363464594523139940357),(1500,4685936913317500362777),(1506,1387137825644060713),(1509,15235268758),(1511,139653010145365),(1528,1117002668414541833),(1532,10331293683941938372633),(1533,3468379732013882744852),(1545,15237582618667453587521),(1559,15053020599039044452418),(1560,118207835963539)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749861 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7644fd830d0f15 0xfe4558860b1536 0x231c37d875109ae 0x1a437688c10de6) (w 0x13e442780371126 0x16c41688811136 0x137443940698012 0x60a034c069028b)) (q (w 0x14403780d704b6 0xda416f82e3020a 0x138c15b88730f5e 0x88404887b309ba) (w 0xa8c03481f7015a 0x14602d882d06b6 0xe7446985af16a1 0x1c2446086471542))) (q (q (w 0x70c336866b1262 0x35e27083e080d3 0x18dc26b88a70a0e 0x70c1618069009e) (w 0xdc449852b0ada 0x213c44d86f710e6 0x1e34094882d113e 0xee4004888109f2)) (q (w 0x352082c05100b6 0x1b9446b80cf080e 0x17340a8416f8cd6 0x1dec05382610bd2) (w 0x66c177840b018a 0x1da41f0844d054e 0x5244cc804f00be 0x1ebc01b84e102de)))) (q (q (q (w 0x137427184d710e6 0x15345c68637114e 0x16c1dc8051020a 0x4a4416889f109e) (w 0x1463c680091102 0x1d4402980b704a9 0x136437a86f30cb2 0x182c2858b9309ca)) (q (w 0x1852029c0f108a6 0x50a028c82d00a2 0x13e426b805b89c2 0x227c42783070252) (w 0x223400488631102 0x17205bc78d00a2 0x27ac26b8435050a 0x176183812906a6))) (q (q (w 0x2444087f91459 0x2de0288307016e 0x316004850b1101 0x1860308b9b01ad) (w 0x28b206bc0090801 0x31606b888d018a 0x1e340048bfb1101 0x35e0288307018a)) (q (w 0x186325843300c1 0x22040288467114d 0x276c4cc41058012 0xf3c4e741438ab2) (w 0x7dc44585610bfa 0x22e20a8c35b0b92 0x1612030c4d700c2 0xe3c1da889b09c2))))) (q (q (q (q (w 0x155a0b9c4d7113e 0x1c640a8889b0a56 0x138421c8411007e 0x192c03080790de2) (w 0xd6c0b988b90912 0x37c1dc889f109e 0x135c08280e101da 0x21cc01b8893018a)) (q (w 0x4a405b80d701e2 0xfe00488810f1a 0x24c446088d3034d 0xa0a030c66d0cd6) (w 0x1bf403cc6bb0412 0x1e437640e18e0a 0x103445e40798dea 0xf84070852100f2))) (q (q (w 0x1840d48063009e 0x135c094803f09c2 0x24440889f109e 0xdc44980c50772) (w 0x1e3406b80f110e6 0x2acc0288307016e 0x1efc0aa403f820a 0x1da406c87be80a3)) (q (w 0x18646086fb15ae 0x18413380ad1135 0x55427c88630546 0x1864408197021a) (w 0x235c067826f01a9 0x192c37d84e1072a 0x10dc56b84d703c6 0x184236407989f2)))) (q (q (q (w 0x229c03c87690126 0x218c27187af0c6e 0xfc0048881109e 0x51425b815e80c3) (w 0x18404b898d032e 0x1eba030c82d007e 0x2de43988e50436 0x15bc13383630789)) (q (w 0x54c44d847d072a 0x61421685e308ba 0x4c4051896f05da 0x65c08681550f7e) (w 0x1e43d788730ed2 0x213c45384e309ba 0x220427c8863007e 0x11f2051c6370012))) (q (q (w 0x220444d88c506c6 0xc6c32040c590c6 0x214422f80c50156 0x43403d80870f7e) (w 0x1ebc4398769032e 0x229c27184dd00f2 0x17c431803f109e 0x18dc004888109f2)) (q (w 0x1efc10d40798146 0x23943d7819712c6 0xfc26e84e310e6 0x20b403080790772) (w 0x245405080ba80c3 0x8bc1aa826f030e 0x231c46088d71766 0x13844dc856b0cc6)))))) (q (q (q (q (q (w 0x25f438286fd0df6 0x10dc56b84d700ca 0x55402f80930ed2 0x138c3d78197021a) (w 0x48444f884f0c16 0xfc319887309f2 0x24440889b072a 0x2d9402440799562)) (q (w 0xa8c03c80ad03ee 0x184090882d10c6 0x65c3334079807e 0x1e404b8241131a) (w 0x184090882d007e 0xe542b7897c80f3 0x83c128828c80f7 0x2e439e86870c3a))) (q (q (w 0x16940f3809b13fa 0x21e2b7805f05ca 0x156c12583670811 0x21c191806f1166) (w 0x265434e801d0382 0x16fc2e089b90d26 0x182c27b856f042e 0xc8c0538688803b)) (q (w 0xa7c18d834f030a 0x4bc00e889b0156 0x43410d8155025a 0x138c43987af032e) (w 0x213c26b84e109ba 0x229c27b813f113e 0x48403c8863105a 0x24440803f00c2)))) (q (q (q (w 0x2da00ec82d0c6e 0x4841dc84dd09c6 0x74030882d007e 0x24c0528050803b) (w 0x21cc56b810d0ed2 0x22cc3a886330e02 0x65c0c9832300de 0xfc151830f0f5e)) (q (w 0x218c00e82fb105a 0x2444088a709ee 0x29c037834e80a3 0x9f42204061854e) (w 0x22ca037c4f703c6 0x198c46b80bb030e 0x2b5c38286fb00de 0x1843b48075086e))) (q (q (w 0x5fc0c28161013e 0x135c2708873021a 0x218c44f884f09ba 0x1ebc0cb860b09ee) (w 0x1441878301061a 0xbec416803f114e 0x18dc0048881003a 0x20c1c14051905a)) (q (w 0x1440a284b70032 0x7418787af032e 0x39a00cc03f105a 0x11940fb82e30102) (w 0x1460808110803b 0x18603a843700f5 0x1be56b88fb0ab1 0x21aa03aca010031))))) (q (q (q (q (w 0x8a410f856903ce 0x15ac1b78ada80f3 0x73c162889301f2 0x1ee01f813f0372) (w 0x25f41b1856b16b5 0x1e402f821d078e 0x17b430e85ad00f6 0x474241829b0bea)) (q (w 0x1c2446388c112f2 0x484096812f0cb2 0x1c1437e86fb0dfe 0x11a421b8ad70c96) (w 0x226c1ca8019060e 0x13e4431807501ca 0x24440803f09c6 0x1efc099864a80f3))) (q (q (w 0x24c15281550242 0x13e403c8769032a 0x1d4072889b072a 0x434004888110c6) (w 0x1e601f84e30f5e 0x2f1444881c106a9 0x19644608343057e 0xc1c38286fb0d76)) (q (w 0x24c45da835480f7 0x1ac435989b91182 0x1ec1bf84e10042 0x1ee18384f909ae) (w 0x120c45483bd0001 0x1ad44dc88c11306 0xdfc57c80210d62 0x618384f909ae)))) (q (q (q (w 0xa0414283911229 0x1aec46083490906 0x138400087050df6 0x135c03d85f50556) (w 0x213c183807909f2 0x22044318019113e 0x142000c1450012 0x8343df815b01ea)) (q (w 0x2404b80e506b6 0xfc00084b700ea 0x1dec17c808e80f3 0x11e203dc3a5075a) (w 0x1efc03d8ad10bfa 0x6ac2b68b8f1136 0xc1c03c80371126 0xb64086801900ea))) (q (q (w 0x401f84b7131a 0x22c3df815680eb 0x9fc0ca8095089a 0x1acc2ac83490ed2) (w 0x2634183810d00ea 0x6401f84b700f2 0x11b2000c1450002 0x4446803f0096)) (q (w 0x87c0b382268033 0x229c4e48a4304fe 0x12e41680091102 0x9b432e860d02c5) (w 0x1a844a187d50aa6 0x224c0dc852b058a 0xaa42b48447043e 0xb8c073824b0536))))))) (q (q (q (q (q (q (w 0xb94191804b023a 0x226c01e81f5072a 0x56c00e80df00a2 0x24440889f02ba) (w 0xe0c0cc87af060a 0xfc000888d0966 0x2ba025c019105a 0x1d4c27482870cf6)) (q (w 0xcb4523850b1486 0xc140258121145a 0x6840cc87690f5e 0x220444f884f0706) (w 0x218c00c882d0012 0xfc000888d0966 0x1240808b468097 0x444684b30096))) (q (q (w 0x2c44449404b807e 0x6426f882c80eb 0xe54025887308a6 0xfc03cc01d1136) (w 0x1ee43180091102 0x87c22381b900e9 0x37c57981f501ce 0x139c3d7819902aa)) (q (w 0x1ec453811d0536 0x4446801d1136 0x12c4398453007e 0x76004888110c6) (w 0x740908a3b1459 0x644168001111a 0x2204025887308a6 0x4c403c40198012)))) (q (q (q (w 0x220401f80190092 0x223451688630012 0x27240f240198002 0x1440fa819d05ca) (w 0x1ebc2738873006e 0x2ddc0ad863d0346 0xfc04b84bd13fe 0x641ad8001111a)) (q (w 0x76000888d0c6a 0x743df837d017d 0xd6c0d189ff0f5e 0xfc00c84bd012e) (w 0x20b200cc001111a 0x227c427863306ca 0x2444088a710c6 0x220418787f8803b))) (q (q (w 0x20b43d788a70012 0x126000888d0c7a 0x12200ec01d10e5 0x12e000888d0c6a) (w 0x6400485ab1101 0x4446863d105a 0x8c23c4051914e 0xfb4210801b0b72)) (q (w 0x12cc234819902e2 0x146a00dc10d0a82 0xfdc086801b00ce 0x2401f804b0966) (w 0x74000888d089e 0x223431a80510ed2 0x1443b4401b8002 0x37c39d8af2803b))))) (q (q (q (q (w 0xa0404587bf02ae 0x231c1a0857304fe 0x1d4c3a686bb0cb2 0x20b41838a47065a) (w 0x68430580490c7a 0x229c00e844b012a 0x24440889f109e 0xfc00d84bd0032)) (q (w 0x223431a8001111a 0x3fc3c040018002 0x244042808e8033 0x13c20c83e08037) (w 0x7633686fd0e2a 0x172a011c4fb00c9 0x18e443b403f8012 0x25440048001007e))) (q (q (w 0xd8201fc0010012 0x209419181b11796 0x15ac46b8bb310c2 0x192c4be86fb0242) (w 0x13dc039843715ae 0x1260148827072a 0xecc2f4830d1315 0x2a6c20381d90b7a)) (q (w 0x10d446386fb0ea2 0x1bb446086f3085a 0xa9409489a30c96 0x8641ca80490ebe) (w 0xa441388291032 0x20bc27b860b0002 0x2072024c823007e 0x18ec40f80490596)))) (q (q (q (w 0x431c80010c5e 0x12431c80408093 0x13840a540418002 0x841ba81ee8093) (w 0x50436083e1085e 0xfa010c0ed1736 0x13e020804b88ce 0x13c4478009130d)) (q (w 0x16c000862f0c72 0x135c18388a310a6 0x137443a82cb10ca 0x13c0208639111e) (w 0x14601f80010c5e 0xac02f81690ed5 0x1144518853049a 0x138401084e109ba))) (q (q (w 0x144092812b0092 0xb2c432839509ae 0x227445184dd10ea 0x18e40278853111e) (w 0xa410c80410c5e 0x2252010c03f0002 0x18bc015c865006e 0x18ec23388268083)) (q (w 0x12601f80010052 0x13e01f80211772 0x70c16180690291 0x1c2426b801c80a3) (w 0x17c0948050803b 0x14dc1b183a7076e 0xa400484e1003a 0x11a44708819040e)))))) (q (q (q (q (q (w 0x842b681c30b26 0x12401b88250a56 0x207431c882309ee 0xfc000804f0c76) (w 0x12601b8134803b 0x12602486391109 0x207a00ec04b0039 0x18ec413881900a6)) (q (w 0xfc00080210052 0x200ec04b003a 0xfa025c01d1366 0x2114025802100ba) (w 0x1d540008029112e 0x2272027c021007e 0x2028c0290c5e 0x13c029c01d00fa))) (q (q (w 0x19b4376816c809f 0x12d42b683070356 0x228c43a88650056 0x7402780510042) (w 0x18bc025803f0002 0x2010c0530002 0x8426e801d1312 0x1dda00ec0010c5e)) (q (w 0x744af863b05ae 0x1e3a010c0010432 0x8642f2802b85ae 0x105c00e80210002) (w 0x1aaa010c01d0002 0x1c2415683d3038a 0x23dc37a86ed0cb2 0x641ca83590912)))) (q (q (q (w 0x14ac0e18009003a 0x12e31d8776807f 0x1d7a027c01d0002 0x4840ac819500c2) (w 0x14ac08681c7007e 0x138c30589ad0f32 0x18ec25c82d70b0e 0x13dc2b781dd009e)) (q (w 0x7400c8001047e 0x44af89810012 0x13e2f2803f8042 0x161c44a81ab04e1) (w 0x12e42b783070056 0x1e3c44e88a310ea 0xa4010803f009e 0x7400c83590002))) (q (q (w 0x86000862f0012 0xfe3be80370f09 0x1dda027c2cb0ef9 0x14631d81f3031e) (w 0x179443285930055 0x74010800100a2 0x420b80010c5e 0x18e40234021803a)) (q (w 0x2400e80210057 0x2401584dd0002 0xb7a000c01d0002 0xbcc047400983e2) (w 0x862868408803b 0x30ba015c4e509b2 0x103c290405189c2 0x4e4047405389ea))))) (q (q (q (q (w 0x14e029891480b7 0x37417081f10679 0x17615b846311e2 0x16ea02fc1370a49) (w 0x46c1bc40618002 0x1a618587f880cf 0x1ce159810705a1 0x1ca033c00100cd)) (q (w 0x3c50d40738002 0x4089805e801f 0x89405a85a480bf 0x111c03ac1f50442) (w 0x171c039808f00f3 0x40e983a1055e 0x4e409d808e80f7 0x3e24e800f00ce))) (q (q (w 0xf94033c2fb0ff1 0x220401c882d114e 0x1e34089856500be 0x1e442840818002) (w 0x74c1d080730b8e 0x212203cc001055e 0x3340ef408389fe 0x135c02882ff0cee)) (q (w 0x13fc196808309c2 0x213c44f80858c16 0x3444d860b0046 0xdc007888d10c6) (w 0xc2c04140878002 0x3c446860b010e 0x9432840879102 0x49c0c489d90cc2)))) (q (q (q (w 0x1adc27e80510192 0x1bc0a180b10d6a 0x5e2012c4370ab2 0xb9c618827502ee) (w 0xd444f98851013a 0x943b480c703f2 0xb4c00b82fb0ba2 0x218c427889f0562)) (q (w 0x3c4468079027e 0x42402b80370102 0x5e0008119055e 0x14cc29d8a650395) (w 0x1c0435b83cd09ae 0x844347868d0d9a 0x76c4f982e703ce 0x213c44f80170372))) (q (q (w 0x218c03c856f00ee 0xdc040800d1136 0x42402b800f111a 0x26340008119055e) (w 0x3c4468087114e 0x171c4f9400f9102 0x3c416800310e2 0xe00082af1102)) (q (w 0x1dc00686531135 0x218c001808100f2 0x1e2007c001006e 0xc1ca8081174e) (w 0x3444d803710c6 0x3c4468a2d0002 0x3e0b880848007 0x181200bc0010bad)))))))) (q (q (q (q (q (q (q (w 0x169c0ef8a53037a 0x22e42e086c307c2 0x85c01184d709c2 0x15bc1ca807709ee) (w 0x138c04240258c16 0x1e3c037c60b0046 0xd6401f87890f0e 0x18bc57580290a62)) (q (w 0x1d4047403f8006 0x171c0e983a100e6 0x3a03cc001055e 0x20a007c5a11072) (w 0x182c011800f02d6 0x3e42c888310f6 0xabc08c806700fd 0x138c3cf40678002))) (q (q (w 0x14c402080670103 0x18bc2c38657001e 0xc01480370c76 0x1e401f800f0eaa) (w 0x18ec31785870cae 0x1060018029006e 0x27c41d5843502dd 0x227409484f709ae)) (q (w 0x3c020884510be 0x18ec01b8029007e 0x161c03c86570c5e 0x1d54413400f8006) (w 0x3c410804b03e6 0x161c31d865700f2 0xc5758029006e 0x11c5dc8886801f)))) (q (q (q (w 0x12432b888f10ee 0x14c42c3862f0c72 0x3c03d80030052 0x3e00082cc8007) (w 0x1fa01bc00105a1 0x4169403f8002 0x12600082d48083 0x41a025c0010231)) (q (w 0x408d40678002 0x1ee00082ae80f3 0x244203fc0010629 0x418f40838002) (w 0xbe000802e810b 0xb3a043c001077d 0x4021408b8002 0x24600083d08087))) (q (q (w 0xf72049c00107a9 0x41f340978002 0x27600084268137 0x1a04fc00107f5) (w 0x41c440078002 0x1b6000806c8143 0xc0a051c00108f5 0x425d40a58002)) (q (w 0x2ae00084c2814f 0x75a056c00109a5 0x407b40af8002 0x2d600084f08163) (w 0x157205bc0010a49 0x418c40b98002 0x2fe00082fc8177 0x162062c0010b05))))) (q (q (q (q (w 0x40db40598002 0x36000800c818f 0x912064c00108a9 0x405940cd8002) (w 0x33e00083308167 0x42a06ac0010205 0x408940d78002 0x37600080ea81b3)) (q (w 0x74a070c0010229 0x401c40e58002 0x39e00081d08073 0x73206dc00101b5) (w 0x41d040eb8002 0x3c6000831c81db 0x23207ac00107c9 0x407e408d8002))) (q (q (w 0x3e6000823881ef 0x23a000c0010025 0x22404c401381c2 0x26631c88628113) (w 0x21a2070c2651101 0x5c443986390c26 0xc22380750166 0x1d607680f101ca)) (q (w 0x45c0f8802f1355 0x3b403d80e5088e 0xbac26e807481e3 0x1d408b81f1005e) (w 0x3b4223807b01ca 0x18e4078807481cb 0xc439407581ca 0x21d4037886881cb)))) (q (q (q (w 0x12042d0862f0c72 0x215c006886d106a 0x1be00180e514a2 0x1efc06380d71355) (w 0x2be037833f015e 0x3b644684dd00dd 0x26d42fb8a611291 0x24a40108a5281e3)) (q (w 0x168429880f105fe 0x226c305884f0902 0xa04057878d001a 0x13642728075050a) (w 0x2524307402180de 0xfc435a85bf13b2 0x12042d08021068e 0x226c305884f00de))) (q (q (w 0x1d4057878d001a 0x18d40764021865a 0x1e0a010c021114e 0x840378b0d09ba) (w 0x223c27280f0815f 0x1bc00684dd110e 0xa04010862f015e 0x1d424085a1050a)) (q (w 0x294c015892881db 0x182c19680ed05fe 0x14c414284dd111e 0x84317870f00ea) (w 0x182c1f8402b80de 0x183c443888f0b7e 0x1ad44ec894909ba 0xac5e7832d12ee)))))) (q (q (q (q (q (w 0x1684006862f0e1e 0x2bc03780210902 0x86010863900ea 0x11c00184dd0961) (w 0x35c01f402b8042 0x139c3fc87af05f6 0x64072878d00f6 0x18e40158a2d0042)) (q (w 0xc8c051402b8056 0x2534010888080df 0x1d6015800310e6 0x229c057c4dd1565) (w 0x1d6001807510e6 0x138433a89710069 0x293443487530e9e 0x21bc43688670c72))) (q (q (w 0xac010800d0006 0x21da006c32d00ea 0x84006863909ba 0xac006894d00ea) (w 0x86001895a801b 0x3401084dd00f9 0xbec01f400d80ea 0xae3a581fe8043)) (q (w 0x269c001874110e5 0x18e40184035801a 0x18ec00680350006 0x2940474003806a) (w 0x1e4047400d818a 0x39c01b403580ce 0x19c063407580f2 0x23403a89f3011e)))) (q (q (q (w 0x21cc02f878d0142 0x2204001861f00f6 0x32033c741111a 0x1e603d808d01ee) (w 0x512009c0d50025 0x2234050888d00f2 0x19c01c878d1102 0x283431840678006)) (q (w 0x2dc073805a80f3 0x187c0468013010e 0x1a7c128828a80b7 0x14434a855b086e) (w 0xb7c4c383230d92 0x98c0f8802305f6 0x12c0368175007e 0x182c43e88390c3e))) (q (q (w 0x181c17b807b01c2 0x19c10c805b1042 0x86432b86128047 0xd2028c02300ce) (w 0x1e8a03ec2e303ea 0x8e011805109c6 0x21a4175805b10ed 0x19c43b82190cae)) (q (w 0x8e033863b0046 0x128403d80f901d1 0x16e250809f00a3 0x4dc05b40a580ce) (w 0x1782062c61f01ae 0x29406280230142 0x35605286130006 0x48c0a4820300f1))))) (q (q (q (q (w 0x22140f380b50242 0x2a7a03cc00300ee 0x272c1f082ff01c6 0xa0405ac4e509b2) (w 0x182c221832d0316 0x1e432783930732 0x15b42958889107a 0x1dc0338029110e)) (q (w 0xc442836b0046 0x1e0c4c9807990b6 0x19c0528869018a 0x532052c0d51046) (w 0x35405287a50156 0x264c03c8868814b 0x2943c1801100a2 0x19c06a80231046))) (q (q (w 0x1e02008c0670c76 0x21dc01180ff0142 0x592008c0030022 0x1ec303884106ce) (w 0x13dc3c28787009e 0x86416b80030052 0x2fc2d680048047 0xc8c026855b019e)) (q (w 0x7c413b82df044e 0xfc14882fb016e 0x4fc30f807500da 0x1ec00184f70096) (w 0x1e9a002c2cb0432 0x2e02027c00309c6 0x1a0c3a7803d0e2e 0x25c36188b3006a)))) (q (q (q (w 0x19429584d70646 0x1eac2b583951082 0x138c3cd879f0f52 0x1403d804f09c2) (w 0x182c01484f70596 0x1631f80110046 0x255a011c0031585 0xbc2ad80fb04ee)) (q (w 0xf603d82fb00fe 0xa9405e81a50f69 0x7d41ec8227071a 0x2cc00d80c30146) (w 0x21401f80b901d6 0x1484216803d0116 0x13dc45987510e02 0x1e8403d82190022))) (q (q (w 0xbc01f401b8006 0x28c16f801303e2 0x1ec3d0801b0646 0x120427184dd01a2) (w 0x1400881ad027e 0x53c17640058c7e 0xcc23f8af1019a 0x24c0f0800b0076)) (q (w 0x138c3d7807b0192 0xc234878d0106 0x1f7429c400b800a 0x2654241806b0be2) (w 0x1f94290840d0372 0x245402089b500c6 0x19d438489710e02 0x135c17d82ff0c36))))))) (q (q (q (q (q (q (w 0x1d4c3a6874f0ea2 0x138423488b314a6 0xcb4305844309ee 0x12c03d889f109e) (w 0xee444984e30f5e 0x147c137401b8006 0x218c03b82008067 0x224c22180330036)) (q (w 0x182c27b884f113e 0x2c41680030022 0x782005c145000a 0x278c0f0401b8126) (w 0x2a01dc0b70126 0x2a5423f403d93ca 0x27c03d80c915ba 0x782020c4b901b2))) (q (q (w 0x24c1b3804f81ba 0xc8c02580ad1166 0x1ec27188410eda 0x1043c287870efa) (w 0x1400884f7007a 0xf6001800b0052 0x1ec0438093009d 0x1eac01240418006)) (q (w 0x138c3cf879b0f52 0x12c01d80ac804b 0x279403d80250077 0x120430f803d027e) (w 0x2c01480050022 0x36402040258006 0x1ec01d403d8972 0x9401e84e30f32)))) (q (q (q (w 0x1400884810c3e 0x14a005c0030016 0x25c438b8701151e 0x1d4c3a787510d76) (w 0xaec2b684d7175a 0xcc26e886f106a 0x13dc01184e10886 0x2c002860b0022)) (q (w 0x2632002c00b0062 0x2e0a2800500c2 0x2a011c0df1375 0xd2002c0050c76) (w 0x304c008400b8146 0x1ec03e80b6804b 0x37c0108a768063 0x19ac0188121028e))) (q (q (w 0xb2c42d80250d62 0x4424080470c3e 0x1ec0028029110e 0x27945dc885a8043) (w 0x223401488870042 0x4424080471046 0x144464021800a 0x208a010c0210c76)) (q (w 0x1204023860b1472 0x44010886908a6 0x14446863b000a 0x1431c8892800b) (w 0x35c5b640118006 0x17c09b88731356 0x18e400284a90c3e 0x1400c8293000a))))) (q (q (q (q (w 0x39c03f80488043 0x4c08f808f01f6 0x9409c805c804b 0x17f400e40258026) (w 0x2ca41d4802d13de 0x7622484a50afa 0x1294046861f0049 0x5845a54025800a)) (q (w 0x13b42918a530882 0x174047402d800a 0xce046801313e6 0xbc1a18abf0135) (w 0x2240248bf105f6 0xcb4009803301ce 0x18f4046882d004a 0x2d2012c0050c3e))) (q (q (w 0x7a40f585bf00e2 0x1c4144818b07e2 0x21cc427837b0ed2 0x182c22180050176) (w 0x540094033865a 0x9fc3b780a9005a 0x25dc1b889b50ed2 0x1aec384832b166a)) (q (w 0x294c3a9874d05fe 0x13b414e85230c4a 0x182c221832d0066 0x1405d8873109e) (w 0x7444d89a70a56 0x1de2009c0050892 0x235c4bc8a1f0862 0x2abc35886b504da)))) (q (q (q (w 0x4414483c1166a 0x8ac3354015865a 0xb643182350cda 0x54077850d1591) (w 0xcb4010882b0cd2 0xb4140823a802b 0x1dc4278a9f00aa 0x1de2016c32d10c6)) (q (w 0x235c4bc86270822 0x26d454786b10d6a 0x1dc093876f016a 0xce196860b0886) (w 0x19ac21d84111559 0x441b58149107e 0x183c14085c28077 0x4401d876f0066))) (q (q (w 0x20fa019c32d00ee 0xcc286843b1592 0x139400a802d01de 0x8403b884f09b2) (w 0x182c221886306d6 0x20b401280130022 0x1405d88730c7a 0x4e2d080210022)) (q (w 0x226a00ac63d0009 0x25ec32a84ed175a 0x127423c8b1d006a 0x1ac443988d708b6) (w 0x13a426d84e70b62 0xcb418589290686 0xb6427860b000a 0x1400987af134e)))))) (q (q (q (q (q (w 0x4e00286390022 0x15b4431801d1135 0x4c01080250ae2 0x20b2009c0050022) (w 0x4c3d7802d002a 0x16d400286390022 0x1a43d74013800a 0x20b400280d3002b)) (q (w 0x863c6801d8072 0x121c05880270d2d 0x26445788b50ff2 0x1d3c0d186e312e2) (w 0x139c52387af0e9a 0x20b400880050a16 0x4c229878d0072 0x96009802110e6))) (q (q (w 0x226c09081f705c5 0x26403d856b116a 0x1ebc3a781a312e2 0x1428584e7148e) (w 0x1e3401c882d0022 0x8443980250026 0x12c3d740218026 0x1fe417d830b007e)) (q (w 0x21ca012c01300f6 0x8430580250542 0x8600289a70026 0x218c47480950181) (w 0x15c434b40258f1a 0x35c02481b9004a 0x1ebc3ab874d05f6 0x139c52387f90ed2)))) (q (q (q (w 0x44002851d0b56 0x744398039105a 0x4601080130f1a 0x12bc00b84510cf9) (w 0x142c4a54017800a 0x5c00a401d865a 0x4a400e866b17f2 0x25344394015905a)) (q (w 0xda00ac82d002a 0x5200bc0030036 0x8400980050c7a 0x1600286390022) (w 0x28c16f802b0019 0x1cfa006c07b0052 0x22008c08f013a 0x42004c07b0676))) (q (q (w 0x3cc0424011806a 0xb7c026805701d6 0x1b400881f505c6 0x26004807b00ea) (w 0x21ca008c0051459 0x14bc4538009015e 0xc002833f0a9a 0x23c02680f28013)) (q (w 0x3e03d8073001e 0x2445380011135 0x3c0054001800a 0x1140188075010e) (w 0x18bc002807b10ea 0x11a432440098002 0x431780050012 0x223c31c80008013))))) (q (q (q (q (w 0x431780050012 0x107400288a68003 0x44d780098002 0x18ec0044001800a) (w 0x11406440018002 0x26002878f10ea 0x218a005c62f10e5 0x1ec06c8017171e)) (q (w 0x1e3400080090016 0x1e32004c0090c5e 0x2c43a400f8c5e 0x21944f288a68017) (w 0x18bc4464013800a 0x2be42098438802b 0x138433d86fb031a 0x135c24286f51182))) (q (q (w 0x405084f90252 0x1c22b80cb0006 0x18c4cc89d1003e 0x4c317884f113e) (w 0x400480a10252 0x103411940078006 0x14ec57c84d707f2 0x230435c8705117a)) (q (w 0x1c33586730cea 0x227c00480a109f2 0x4009862f109e 0x18bc4c681710006) (w 0x29c4f140078026 0x24402c8035002e 0x403d862f105a 0x6c00380148037)))) (q (q (q (w 0x1e0098009027e 0x12c00b89e3018d 0x20400dc00100f6 0x218c31d80a10902) (w 0x2409f800710b6 0x4a003c0030002 0x1400580070c6a 0xd40378a9e800f)) (q (w 0x21404382fb01be 0x14064878f00ee 0xcd405140098002 0x21401b8043006a) (w 0x11403d8009105e 0x1eba004c005000e 0x226c2718309005e 0x36c00c84f91082))) (q (q (w 0x964446889300ae 0x1ec06480f50c5e 0x24003800f0006 0x9ac14081ca8017) (w 0x1c140df853b09ae 0x19d421a868d0d72 0xd4c0f786710ce6 0x224c42785710352)) (q (w 0x40508077113e 0x1d54524400f8006 0xc03b80a1153e 0xc8c04b80df0002) (w 0x3c014801b001a 0x120403d813f067e 0x5400180010142 0x3e00480070016))))))))) (q (q (q (w 0x4e31b805b1059 0x24402c809f0279 0x56009882d098a 0x22f200cc0610035) (w 0x341ca80970046 0xa403b807b104e 0xd400b400d8002 0x34048805913c6)) (q (w 0x403d8129027e 0x3431b8822801b 0x4c08780150032 0x24007800b027e) (w 0x282004c0070772 0x21a420b80d10902 0x1c1dc800910e6 0x229a000c0010006))) (q (w 0x18d400280010c72 0xe23480018002 0x4444684dd0001 0xc00286488003) (w 0xe00080051312 0x1862f0001 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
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
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4036,(R u1 Z3 1),(R u1 Z3 1)⟩,Z989,(R u101 Z1934 101),(R u121 Z2944 121)⟩,⟨⟨Z175,(R Z4130 u60 60),Z175,Z175⟩,Z1187,Z2170,Z3501⟩,⟨Z489,(R u62 Z1507 62),Z2394,Z3762⟩,⟨(R Z721 u110 110),Z1755,Z2681,Z3930⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4069,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1037 u92 92),(R u101 Z1988 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z259,(R Z4157 u60 60),Z259,Z259⟩,(R u120 Z1224 120),Z2252,Z3563⟩,⟨Z512,(R Z1550 u126 126),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3816⟩,⟨Z821,Z1788,(R u37 (R u21 Z2719 21) 37),Z3950⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4087,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1066 85),(R u120 Z2049 120),Z3317⟩,⟨Z403,(R (R Z1311 u28 28) u58 58),Z2269,Z3641⟩,⟨Z567,(R (R Z1628 u28 28) u64 64),Z2577,Z3875⟩,⟨Z897,Z1834,Z2824,Z3991⟩⟩,⟨⟨⟨Z146,Z4109,Z146,Z146⟩,(R u85 Z1112 85),(R u121 Z2102 121),Z3395⟩,⟨Z462,(R (R (R u91 Z1390 91) u92 92) u123 123),(R u62 (R u46 Z2343 46) 62),Z3707⟩,⟨Z618,(R u101 (R u65 Z1704 65) 101),(R Z2642 u123 123),Z3904⟩,⟨Z932,(R u37 (R Z1888 u5 5) 37),(R u128 (R u120 Z2900 120) 128),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4040,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1008,(R Z1957 u110 110),Z3105⟩,⟨⟨Z179,Z4135,Z179,Z179⟩,Z1199,(R (R Z2195 u44 44) u59 59),Z3509⟩,⟨Z496,(R u62 Z1515 62),(R u15 Z2400 15),Z3776⟩,⟨(R u15 Z742 15),Z1760,(R u120 Z2685 120),Z3934⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4073,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1041 u92 92),(R u101 Z1998 101),(R u128 Z3241 128)⟩,⟨Z288,Z1235,Z2256,Z3569⟩,⟨(R u15 Z519 15),(R u15 Z1561 15),Z2488,Z3824⟩,⟨(R u21 (R u1 Z836 1) 21),Z1799,(R u101 (R u85 Z2745 85) 101),Z3954⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4092,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u120 Z2054 120),Z3321⟩,⟨(R u1 Z408 1),Z1319,(R u46 (R u37 Z2278 37) 46),Z3654⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z2591 u122 122),Z3880⟩,⟨Z903,(R Z1842 u44 44),(R u120 Z2837 120),Z3995⟩⟩,⟨⟨⟨Z152,Z4115,Z152,Z152⟩,(R u21 Z1132 21),Z2117,Z3420⟩,⟨Z471,Z1470,(R u62 (R u46 Z2349 46) 62),Z3715⟩,⟨Z650,Z1725,Z2647,(R Z3915 u60 60)⟩,⟨Z943,(R u101 Z1892 101),(R u120 Z2908 120),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4044,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1013 u28 28),(R u37 Z1961 37),(R u121 Z3143 121)⟩,⟨⟨Z183,Z4143,Z183,Z183⟩,(R u120 Z1215 120),Z2214,Z3515⟩,⟨Z500,Z1527,Z2413,Z3783⟩,⟨(R (R u15 Z748 15) u16 16),Z1770,Z2689,Z3941⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4079,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1049 21),Z2018,(R u128 Z3296 128)⟩,⟨(R u15 Z309 15),(R u121 Z1268 121),Z2261,Z3614⟩,⟨(R u91 Z541 91),(R u15 Z1573 15),Z2541,Z3835⟩,⟨(R u85 (R u65 Z862 65) 85),Z1811,(R u62 Z2771 62),Z3960⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4098 u60 60),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1080 21),Z2064,Z3327⟩,⟨(R u65 Z434 65),(R (R Z1338 u92 92) u122 122),(R u101 Z2320 101),Z3661⟩,⟨Z606,Z1659,(R Z2616 u59 59),Z3885⟩,⟨Z923,Z1853,(R u120 Z2841 120),Z3999⟩⟩,⟨⟨⟨Z158,Z4119,Z158,Z158⟩,(R u85 Z1157 85),Z2147,Z3436⟩,⟨Z475,(R u85 Z1487 85),Z2385,Z3721⟩,⟨Z671,Z1732,Z2663,Z3921⟩,⟨(R u91 Z967 91),(R u101 Z1898 101),(R u57 Z2926 57),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4065,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1019,(R u37 Z1972 37),(R u62 (R u46 Z3166 46) 62)⟩,⟨⟨Z189,Z4149,Z189,Z189⟩,Z1220,(R Z2221 u123 123),Z3524⟩,⟨Z504,Z1538,(R Z2432 u79 79),Z3789⟩,⟨Z816,Z1775,Z2693,Z3946⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4083,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1061 85),(R Z2034 u56 56),(R u128 (R u120 Z3307 120) 128)⟩,⟨Z353,(R u121 Z1280 121),Z2265,Z3618⟩,⟨(R u91 Z554 91),(R u91 Z1592 91),(R Z2566 u58 58),Z3866⟩,⟨Z883,Z1818,(R u120 Z2795 120),Z3987⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4104,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1107 85),Z2086,Z3339⟩,⟨(R u65 Z447 65),(R u91 Z1379 91),(R u62 (R u46 Z2335 46) 62),Z3668⟩,⟨(R Z614 u92 92),(R u37 (R u1 Z1678 1) 37),Z2630,Z3898⟩,⟨Z927,Z1867,(R u128 (R u120 Z2890 120) 128),Z4003⟩⟩,⟨⟨⟨Z164,Z4125,Z164,Z164⟩,(R u85 Z1169 85),(R (R Z2166 u110 110) u122 122),Z3460⟩,⟨Z481,Z1496,(R u15 Z2389 15),Z3756⟩,⟨Z705,Z1750,Z2677,Z3926⟩,⟨(R u91 Z979 91),(R u46 (R u37 Z1907 37) 46),(R u121 Z2939 121),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4037,(R u1 Z6 1),(R u1 Z6 1)⟩,Z990,(R u101 Z1937 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z176,Z4132,Z176,Z176⟩,Z1190,(R (R Z2191 u44 44) u59 59),Z3505⟩,⟨Z491,Z1511,(R u15 Z2395 15),Z3763⟩,⟨(R Z722 u110 110),Z1756,Z2682,Z3931⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4070,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1038,(R u101 Z1995 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z284,Z4160,Z284,Z284⟩,(R u120 Z1226 120),Z2253,Z3564⟩,⟨(R u15 Z513 15),Z1553,(R u128 Z2471 128),Z3820⟩,⟨Z822,Z1796,(R u37 (R u21 Z2720 21) 37),Z3951⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4088,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1068 85),Z2050,Z3318⟩,⟨Z404,(R (R Z1312 u28 28) u58 58),Z2271,Z3645⟩,⟨(R (R Z586 u16 16) u28 28),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2583,Z3876⟩,⟨Z898,Z1837,Z2826,Z3992⟩⟩,⟨⟨⟨Z149,(R Z4111 u60 60),Z149,Z149⟩,Z1129,(R u121 Z2106 121),Z3399⟩,⟨Z463,(R (R (R u91 Z1391 91) u92 92) u123 123),(R u62 (R u46 Z2345 46) 62),Z3708⟩,⟨(R u15 Z621 15),Z1712,(R Z2644 u123 123),Z3905⟩,⟨Z933,(R u101 Z1889 101),(R u128 (R u120 Z2902 120) 128),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4041,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1010 u28 28),Z1958,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z180,Z4136,Z180,Z180⟩,(R Z1205 u56 56),Z2201,Z3510⟩,⟨Z497,(R u62 Z1516 62),(R u15 Z2401 15),Z3778⟩,⟨(R u15 Z743 15),Z1761,(R u120 Z2686 120),Z3935⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4074,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1044 21),(R u101 Z1999 101),(R u128 Z3247 128)⟩,⟨Z293,(R u57 Z1242 57),Z2257,Z3570⟩,⟨Z521,Z1562,(R u57 Z2490 57),Z3825⟩,⟨(R u21 (R u1 Z842 1) 21),Z1800,(R u101 (R u85 Z2746 85) 101),Z3955⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4093,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1076,Z2055,Z3322⟩,⟨(R u1 Z411 1),Z1331,(R u46 (R u37 Z2281 37) 46),Z3656⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u128 Z1636 128),(R Z2593 u122 122),Z3881⟩,⟨Z904,(R Z1843 u44 44),(R u120 Z2838 120),Z3996⟩⟩,⟨⟨⟨Z155,Z4116,Z155,Z155⟩,(R u21 Z1140 21),(R u46 Z2135 46),Z3432⟩,⟨Z472,(R u85 Z1475 85),(R u46 Z2351 46),Z3716⟩,⟨Z651,Z1726,Z2650,Z3917⟩,⟨Z946,(R u101 Z1894 101),(R u57 Z2923 57),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4045,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1014 u28 28),(R u37 Z1962 37),(R u121 Z3144 121)⟩,⟨⟨Z184,(R Z4145 u60 60),Z184,Z184⟩,Z1216,(R Z2217 u123 123),Z3517⟩,⟨Z501,Z1529,Z2414,Z3784⟩,⟨(R (R u15 Z749 15) u16 16),Z1771,(R u120 Z2690 120),Z3942⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4080,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1052 21),Z2020,(R u128 Z3297 128)⟩,⟨(R Z323 u5 5),(R u121 Z1271 121),Z2262,Z3615⟩,⟨(R u91 Z546 91),(R u91 Z1580 91),(R Z2562 u58 58),Z3840⟩,⟨(R u85 (R u65 Z868 65) 85),Z1813,(R Z2776 u56 56),Z3981⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4101,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1083 21),(R u57 Z2067 57),Z3328⟩,⟨(R u65 Z440 65),(R Z1339 u122 122),(R u101 Z2322 101),Z3663⟩,⟨Z609,(R u37 (R u1 Z1666 1) 37),(R Z2618 u59 59),Z3886⟩,⟨Z924,Z1855,Z2849,Z4000⟩⟩,⟨⟨⟨Z159,(R Z4121 u60 60),Z159,Z159⟩,(R u85 Z1166 85),Z2152,Z3437⟩,⟨Z476,(R u85 Z1488 85),(R u15 Z2386 15),Z3722⟩,⟨(R u46 Z678 46),Z1734,(R u120 Z2674 120),Z3922⟩,⟨Z969,(R u101 Z1901 101),(R u57 Z2927 57),Z4023⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4066,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1022,(R u37 Z1974 37),(R u62 (R u46 Z3178 46) 62)⟩,⟨⟨Z190,(R Z4151 u60 60),Z190,Z190⟩,(R u120 Z1221 120),(R Z2222 u123 123),Z3525⟩,⟨Z505,Z1540,(R Z2434 u79 79),Z3791⟩,⟨Z817,Z1782,Z2700,Z3947⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4084,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1062 85),(R Z2035 u56 56),(R u128 (R u120 Z3308 120) 128)⟩,⟨(R Z375 u16 16),Z1288,Z2266,Z3619⟩,⟨(R u91 Z558 91),(R u91 Z1597 91),(R Z2567 u58 58),Z3868⟩,⟨Z894,Z1819,(R Z2804 u126 126),Z3988⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4105,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1108 85),(R u121 Z2093 121),Z3341⟩,⟨(R u65 Z450 65),(R u91 Z1381 91),(R u62 (R u46 Z2339 46) 62),Z3670⟩,⟨(R Z615 u92 92),(R u101 (R u65 Z1692 65) 101),Z2636,Z3899⟩,⟨Z929,Z1868,(R u128 (R u120 Z2893 120) 128),Z4004⟩⟩,⟨⟨⟨Z172,Z4126,Z172,Z172⟩,(R u85 Z1170 85),(R Z2167 u122 122),Z3467⟩,⟨Z484,Z1500,Z2390,Z3758⟩,⟨Z708,Z1752,(R u120 Z2678 120),Z3927⟩,⟨(R u91 Z980 91),(R u46 (R u37 Z1910 37) 46),(R u121 Z2941 121),(R Z4031 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4038,(R u1 Z15 1),(R u1 Z15 1)⟩,Z992,(R u101 Z1938 101),(R u128 Z3095 128)⟩,⟨⟨Z177,Z4133,Z177,Z177⟩,Z1193,(R (R Z2193 u44 44) u59 59),Z3506⟩,⟨Z492,Z1512,(R u15 Z2398 15),Z3764⟩,⟨(R Z723 u110 110),Z1757,Z2683,Z3932⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4071,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1039 u92 92),(R u101 Z1996 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z285,Z4161,Z285,Z285⟩,(R u120 Z1227 120),Z2254,Z3566⟩,⟨Z516,(R u15 Z1556 15),(R u128 Z2478 128),Z3821⟩,⟨(R Z828 u79 79),Z1797,(R u101 (R u85 Z2736 85) 101),Z3952⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4089,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1069 85),(R u120 Z2051 120),Z3319⟩,⟨Z405,(R Z1313 u58 58),Z2274,Z3652⟩,⟨(R (R Z587 u16 16) u44 44),(R (R Z1630 u16 16) u64 64),(R Z2588 u122 122),Z3878⟩,⟨Z899,(R Z1839 u44 44),(R Z2829 u56 56),Z3993⟩⟩,⟨⟨⟨Z150,Z4113,Z150,Z150⟩,(R u21 Z1130 21),(R u121 Z2109 121),Z3412⟩,⟨Z465,(R (R (R u91 Z1392 91) u92 92) u123 123),(R u62 (R u46 Z2346 46) 62),Z3712⟩,⟨(R u15 Z622 15),Z1723,(R Z2645 u123 123),Z3907⟩,⟨Z934,(R u101 Z1890 101),(R u128 (R u120 Z2903 120) 128),(R Z4011 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4042,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1011 u28 28),(R u37 Z1959 37),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z181,(R Z4138 u60 60),Z181,Z181⟩,(R Z1206 u56 56),Z2203,Z3512⟩,⟨Z498,(R u62 Z1518 62),(R u15 Z2402 15),Z3780⟩,⟨(R (R u15 Z746 15) u16 16),Z1763,Z2687,(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4076 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1045 21),Z2011,(R Z3263 u123 123)⟩,⟨(R Z298 u69 69),(R u57 Z1245 57),Z2259,Z3589⟩,⟨(R u15 Z525 15),(R u15 Z1563 15),(R u121 Z2516 121),Z3830⟩,⟨(R u21 (R u1 Z847 1) 21),Z1801,Z2753,Z3956⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4094,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1077 21),(R u120 Z2056 120),Z3323⟩,⟨(R u1 Z417 1),(R (R Z1336 u92 92) u122 122),(R u101 Z2316 101),Z3658⟩,⟨Z595,(R u128 Z1642 128),Z2594,Z3882⟩,⟨Z920,(R Z1844 u44 44),(R u120 Z2839 120),Z3997⟩⟩,⟨⟨⟨Z156,Z4117,Z156,Z156⟩,(R u21 Z1142 21),(R (R Z2141 u44 44) u58 58),Z3433⟩,⟨Z473,(R u85 Z1481 85),Z2382,Z3718⟩,⟨Z654,Z1727,Z2651,Z3918⟩,⟨(R Z957 u27 27),(R u101 Z1895 101),(R u57 Z2924 57),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4047 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1015 u28 28),(R u37 Z1969 37),(R u121 Z3150 121)⟩,⟨⟨Z185,Z4147,Z185,Z185⟩,(R u120 Z1217 120),(R Z2219 u123 123),Z3519⟩,⟨Z502,Z1532,Z2420,Z3786⟩,⟨Z814,Z1773,(R u120 Z2691 120),Z3943⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4081,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2022,(R u128 (R u120 Z3298 120) 128)⟩,⟨Z332,(R u121 (R u91 Z1274 91) 121),Z2263,Z3616⟩,⟨Z547,(R u91 Z1584 91),(R Z2563 u58 58),Z3854⟩,⟨(R u85 (R u65 Z873 65) 85),Z1814,(R u120 Z2791 120),Z3983⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4102,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1103 85),(R u57 Z2076 57),Z3331⟩,⟨(R u65 Z441 65),(R (R Z1340 u92 92) u122 122),(R Z2325 u110 110),Z3665⟩,⟨(R Z612 u92 92),(R u37 (R u1 Z1672 1) 37),(R Z2619 u59 59),Z3895⟩,⟨Z925,Z1865,Z2858,Z4001⟩⟩,⟨⟨⟨Z160,Z4123,Z160,Z160⟩,(R u85 Z1167 85),Z2158,Z3439⟩,⟨Z479,(R u85 Z1490 85),Z2387,Z3724⟩,⟨Z699,Z1737,Z2675,Z3923⟩,⟨(R u91 Z970 91),(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57),Z4024⟩⟩⟩,⟨⟨⟨⟨Z35,Z4067,Z35,Z35⟩,Z1025,(R u101 Z1985 101),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨Z191,Z4153,Z191,Z191⟩,Z1222,Z2250,Z3545⟩,⟨Z506,Z1543,Z2435,Z3792⟩,⟨Z818,Z1785,(R u37 (R u21 Z2710 21) 37),Z3948⟩⟩,⟨⟨⟨Z88,Z4085,Z88,Z88⟩,(R u85 Z1064 85),(R u120 Z2043 120),(R u128 (R u120 Z3310 120) 128)⟩,⟨Z400,Z1296,Z2267,Z3620⟩,⟨(R Z560 u79 79),(R Z1603 u79 79),Z2570,Z3873⟩,⟨Z895,Z1824,Z2806,Z3989⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4106,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1109 85),(R u121 Z2096 121),Z3351⟩,⟨Z455,(R u91 Z1384 91),(R u62 (R u46 Z2341 46) 62),Z3689⟩,⟨(R Z616 u92 92),(R u101 (R u65 Z1698 65) 101),Z2639,Z3901⟩,⟨Z930,Z1869,(R u128 (R u120 Z2894 120) 128),Z4005⟩⟩,⟨⟨⟨Z173,Z4127,Z173,Z173⟩,Z1180,(R (R Z2168 u110 110) u122 122),Z3491⟩,⟨Z486,Z1501,(R u15 Z2391 15),Z3759⟩,⟨(R Z719 u110 110),Z1753,(R u120 Z2679 120),Z3928⟩,⟨(R u91 Z982 91),(R u46 (R u37 Z1913 37) 46),(R u121 Z2942 121),Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4039,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1001,(R u101 Z1941 101),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z178,Z4134,Z178,Z178⟩,Z1196,(R (R Z2194 u44 44) u59 59),Z3508⟩,⟨Z495,(R u62 Z1513 62),Z2399,Z3775⟩,⟨(R u15 Z741 15),Z1758,(R u120 Z2684 120),Z3933⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4072,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1040 u92 92),(R u101 Z1997 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z287,(R Z4166 u60 60),Z287,Z287⟩,(R u120 Z1228 120),Z2255,Z3568⟩,⟨(R u15 Z517 15),Z1557,(R Z2483 u110 110),Z3823⟩,⟨Z830,Z1798,(R u101 (R u85 Z2742 85) 101),Z3953⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4090,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1073 85),(R u120 Z2053 120),Z3320⟩,⟨Z406,(R (R Z1314 u28 28) u58 58),Z2275,Z3653⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z2589 u122 122),Z3879⟩,⟨Z901,(R Z1840 u44 44),(R Z2830 u56 56),Z3994⟩⟩,⟨⟨⟨Z151,Z4114,Z151,Z151⟩,(R u21 Z1131 21),Z2112,Z3417⟩,⟨Z469,(R (R u91 Z1393 91) u123 123),(R u62 (R u46 Z2348 46) 62),Z3713⟩,⟨(R Z643 u5 5),Z1724,(R Z2646 u123 123),Z3909⟩,⟨Z936,(R u101 Z1891 101),(R u128 (R u120 Z2905 120) 128),(R Z4012 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4043,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1012,(R u37 Z1960 37),(R u57 Z3118 57)⟩,⟨⟨Z182,Z4140,Z182,Z182⟩,Z1214,Z2205,Z3514⟩,⟨Z499,(R u62 Z1519 62),Z2409,Z3782⟩,⟨(R (R u15 Z747 15) u16 16),Z1765,Z2688,Z3939⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4078,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1046 21),Z2016,(R u128 (R u120 Z3295 120) 128)⟩,⟨(R u15 Z308 15),(R u121 (R u91 Z1265 91) 121),Z2260,Z3613⟩,⟨(R u15 Z530 15),(R u15 Z1569 15),Z2537,Z3833⟩,⟨(R u21 (R u1 Z849 1) 21),Z1808,(R u62 Z2770 62),(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4097 u60 60),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1078 21),(R u120 Z2057 120),Z3325⟩,⟨(R u1 Z421 1),(R (R Z1337 u92 92) u122 122),(R u101 Z2317 101),Z3660⟩,⟨Z598,(R Z1653 u92 92),(R Z2615 u59 59),Z3883⟩,⟨Z922,Z1846,(R u120 Z2840 120),Z3998⟩⟩,⟨⟨⟨Z157,Z4118,Z157,Z157⟩,(R u21 Z1144 21),Z2145,Z3434⟩,⟨Z474,(R u85 Z1482 85),Z2383,Z3719⟩,⟨(R (R Z670 u69 69) u79 79),Z1728,Z2657,Z3920⟩,⟨(R Z962 u27 27),(R u101 Z1896 101),(R u57 Z2925 57),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4049,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1016,(R u37 Z1970 37),(R Z3155 u126 126)⟩,⟨⟨Z187,Z4148,Z187,Z187⟩,(R u120 Z1218 120),(R Z2220 u123 123),Z3521⟩,⟨Z503,Z1537,Z2425,Z3787⟩,⟨Z815,Z1774,(R u120 Z2692 120),Z3944⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4082,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1060 85),Z2029,(R u128 (R u120 Z3299 120) 128)⟩,⟨(R (R Z352 u69 69) u79 79),(R u121 (R u91 Z1277 91) 121),Z2264,Z3617⟩,⟨(R u91 Z548 91),(R u91 Z1586 91),(R Z2565 u58 58),Z3861⟩,⟨(R u85 (R u65 Z875 65) 85),Z1817,(R u120 Z2792 120),Z3984⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4103,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1104 85),(R u57 Z2080 57),Z3333⟩,⟨(R u65 Z443 65),(R u91 Z1378 91),(R u62 (R u46 Z2332 46) 62),Z3666⟩,⟨Z613,(R u37 (R u1 Z1677 1) 37),(R Z2620 u59 59),Z3896⟩,⟨Z926,Z1866,(R u128 (R u120 Z2887 120) 128),Z4002⟩⟩,⟨⟨⟨Z161,Z4124,Z161,Z161⟩,(R u85 Z1168 85),(R (R Z2164 u110 110) u122 122),Z3449⟩,⟨Z480,(R u85 Z1493 85),Z2388,Z3742⟩,⟨Z700,Z1749,Z2676,Z3925⟩,⟨(R u91 Z971 91),Z1905,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4068,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1036 u92 92),(R u101 Z1986 101),Z3211⟩,⟨⟨Z247,(R Z4156 u60 60),Z247,Z247⟩,(R u120 Z1223 120),Z2251,Z3551⟩,⟨Z507,(R Z1548 u126 126),(R u46 Z2437 46),Z3810⟩,⟨Z820,Z1787,(R u37 (R u21 Z2716 21) 37),Z3949⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4086,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1065 85),(R u120 Z2045 120),(R u128 (R Z3313 u126 126) 128)⟩,⟨Z402,(R (R Z1310 u28 28) u58 58),Z2268,Z3632⟩,⟨Z565,Z1606,Z2573,Z3874⟩,⟨Z896,Z1831,Z2823,Z3990⟩⟩,⟨⟨⟨Z141,Z4107,Z141,Z141⟩,(R u85 Z1111 85),(R u121 Z2100 121),Z3388⟩,⟨Z459,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u46 Z2342 46),Z3703⟩,⟨(R Z617 u92 92),(R u101 (R u65 Z1703 65) 101),(R Z2641 u123 123),Z3903⟩,⟨Z931,Z1870,(R u128 (R u120 Z2899 120) 128),Z4006⟩⟩,⟨⟨⟨Z174,Z4128,Z174,Z174⟩,Z1182,(R (R Z2169 u110 110) u122 122),Z3500⟩,⟨Z488,(R u62 Z1504 62),(R u15 Z2392 15),Z3760⟩,⟨(R Z720 u110 110),Z1754,(R u120 Z2680 120),Z3929⟩,⟨Z985,(R u101 Z1932 101),(R u121 Z2943 121),Z4035⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
