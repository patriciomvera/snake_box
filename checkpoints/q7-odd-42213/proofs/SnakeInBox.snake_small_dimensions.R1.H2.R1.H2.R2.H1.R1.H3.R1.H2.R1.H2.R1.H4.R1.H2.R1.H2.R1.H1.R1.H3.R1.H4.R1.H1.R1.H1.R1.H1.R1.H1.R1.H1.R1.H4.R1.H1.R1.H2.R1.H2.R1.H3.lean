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
private def s2674835 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 6241869853) (lf 141838207991812) (lf 141838207991812)) (node (lf 117110136283283) (lf 3350935) (lf 117110136283283) (lf 117110136283283)) (node (lf 483373) (lf 116558702215196) (lf 483373) (lf 483373)) (lf 46734412161093)) (node (node (lf 11208302727) (lf 193520556802128) (lf 11208302727) (lf 11208302727)) (node (lf 10268893331) (lf 3506485) (lf 10268893331) (lf 10268893331)) (lf 35737416605713) (lf 1646665)) (node (node (lf 92919001391241) (lf 15638241481) (lf 92919001391241) (lf 92919001391241)) (node (lf 8117414157133615939732) (lf 3408215) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12617949332) (lf 1712209)) (node (node (lf 7674638256168252833928) (lf 679987) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 125906229469349) (lf 3482023) (lf 125906229469349) (lf 125906229469349)) (lf 106115557187741) (lf 120960776315028))) (node (node (node (lf 1089541) (lf 6241820749) (lf 1089541) (lf 1089541)) (node (lf 117108257235077) (lf 3522833) (lf 117108257235077) (lf 117108257235077)) (node (lf 12483674284) (lf 1572928) (lf 12483674284) (lf 12483674284)) (lf 55530236715013)) (node (node (lf 13745036271621) (lf 13134568226422340206628) (lf 13745036271621) (lf 13745036271621)) (node (lf 153933305790484) (lf 3522881) (lf 153933305790484) (lf 153933305790484)) (lf 106114751766673) (lf 8560262142083443769540)) (node (node (lf 7379454313395251101828) (lf 1941613) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 157234323734542) (lf 3318163) (lf 157234323734542) (lf 157234323734542)) (lf 4228358203) (lf 14027432137)) (node (node (lf 1220629) (lf 25502122044) (lf 1220629) (lf 1220629)) (node (lf 1026919682362613892) (lf 3375485) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 532543) (lf 22951903254))) (node (node (node (lf 10000343173) (lf 123709890928797) (lf 10000343173) (lf 10000343173)) (node (lf 117110136283269) (lf 3490073) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685025453) (lf 1867876) (lf 12685025453) (lf 12685025453)) (lf 125907571875973)) (node (node (lf 92919001325703) (lf 127558718357668) (lf 92919001325703) (lf 92919001325703)) (node (lf 7969714099905612644488) (lf 3424585) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959857203) (lf 1695949)) (node (node (lf 95117487743109) (lf 15906676909) (lf 95117487743109) (lf 95117487743109)) (node (lf 106113677893777) (lf 3490145) (lf 106113677893777) (lf 106113677893777)) (lf 4094124085) (lf 696403)) (node (node (lf 29138736029701) (lf 1843393) (lf 29138736029701) (lf 29138736029701)) (node (lf 11342766215) (lf 3383707) (lf 11342766215) (lf 11342766215)) (lf 12953575599) (lf 123709622493337))) (node (node (node (lf 1105927) (lf 193520556802128) (lf 1105927) (lf 1105927)) (node (lf 204823) (lf 3244331) (lf 204823) (lf 204823)) (lf 12819243183) (lf 647239)) (node (node (lf 92918464454789) (lf 7047258185) (lf 92918464454789) (lf 92918464454789)) (node (lf 972865490711117960) (lf 3342667) (lf 972865490711117960) (lf 972865490711117960)) (lf 1387137825643986964) (lf 7315529805)) (node (node (lf 113261375774854) (lf 1941713) (lf 113261375774854) (lf 113261375774854)) (node (lf 1351717) (lf 3359079) (lf 1351717) (lf 1351717)) (lf 4362575901) (lf 1531274456545771588)) (node (node (lf 83417800140907063963435012) (lf 3227907) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1044931881915957412) (lf 3539327) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1441187619047702576) (lf 1810525)))) (node (node (node (node (lf 1106053) (lf 6510321749) (lf 1106053) (lf 1106053)) (node (lf 86321931657349) (lf 3416479) (lf 86321931657349) (lf 86321931657349)) (node (lf 163831125229612) (lf 1277980) (lf 163831125229612) (lf 163831125229612)) (lf 55530505183301)) (node (node (lf 13355786375) (lf 827491) (lf 13355786375) (lf 13355786375)) (node (lf 10268893319) (lf 3522869) (lf 10268893319) (lf 10268893319)) (lf 35737416572945) (lf 12101532530700077023300)) (node (node (lf 110511187435657) (lf 15638241449) (lf 110511187435657) (lf 110511187435657)) (node (lf 8117414157133615890572) (lf 3424599) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12148048020) (lf 53331750412361)) (node (node (lf 1543675923) (lf 7315628093) (lf 1543675923) (lf 1543675923)) (node (lf 125905424130181) (lf 3252619) (lf 125905424130181) (lf 125905424130181)) (lf 106115557138589) (lf 118761551593620))) (node (node (node (lf 2483101701) (lf 6241820701) (lf 2483101701) (lf 2483101701)) (node (lf 117110136316053) (lf 3178773) (lf 117110136316053) (lf 117110136316053)) (node (lf 1417261) (lf 1638472) (lf 1417261) (lf 1417261)) (lf 11953868503918762827780)) (node (node (lf 22541666164741) (lf 13134550210374361710628) (lf 22541666164741) (lf 22541666164741)) (node (lf 153933305790472) (lf 3547567) (lf 153933305790472) (lf 153933305790472)) (lf 11879686289) (lf 8560262138234951729288)) (node (node (lf 1155085) (lf 7315693645) (lf 1155085) (lf 1155085)) (node (lf 157234323701774) (lf 3375457) (lf 157234323701774) (lf 157234323701774)) (lf 11584834534455804051482) (lf 15101206729)) (node (node (lf 29138736029715) (lf 3129454) (lf 29138736029715) (lf 29138736029715)) (node (lf 1026919682631049348) (lf 3391869) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 516155) (lf 188021991850006))) (node (node (node (lf 13221568645) (lf 121510330736797) (lf 13221568645) (lf 13221568645)) (node (lf 6641530511650192507012) (lf 3522841) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11611185293) (lf 5302198343)) (node (node (lf 110511187370119) (lf 1062977070777794724) (lf 110511187370119) (lf 110511187370119)) (node (lf 972865490711134356) (lf 3162443) (lf 972865490711134356) (lf 972865490711134356)) (lf 3557187603) (lf 1794255)) (node (node (lf 95118293082253) (lf 1957999) (lf 95118293082253) (lf 95118293082253)) (node (lf 106113677861009) (lf 3514795) (lf 106113677861009) (lf 106113677861009)) (lf 35738221977629) (lf 745555)) (node (node (lf 46732801155093) (lf 1835200) (lf 46732801155093) (lf 46732801155093)) (node (lf 1384489) (lf 3408255) (lf 1384489) (lf 1384489)) (lf 105565935583406) (lf 119311307448473))) (node (node (node (lf 2617434119) (lf 23623114844) (lf 2617434119) (lf 2617434119)) (node (lf 1677910023) (lf 3309867) (lf 1677910023) (lf 1677910023)) (lf 1450033) (lf 581639)) (node (node (lf 110510650499205) (lf 7047258153) (lf 110510650499205) (lf 110510650499205)) (node (lf 1269787) (lf 3375445) (lf 1269787) (lf 1269787)) (lf 11363464594523139899412) (lf 1695823)) (node (node (lf 1187857) (lf 1908945) (lf 1187857) (lf 1187857)) (node (lf 29139809902597) (lf 3424615) (lf 29139809902597) (lf 29139809902597)) (lf 4094074925) (lf 1531274456545771540)) (node (node (lf 86321931657363) (lf 3252619) (lf 86321931657363) (lf 86321931657363)) (node (lf 1044928033423917192) (lf 85771570872336) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 175926223028272) (lf 6510321755)))) (node (node (node (node (lf 1204359) (lf 6510321741) (lf 1204359) (lf 1204359)) (node (lf 99516339658901) (lf 3547567) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433773) (lf 1376296) (lf 1433773) (lf 1433773)) (lf 55531042054213)) (node (node (lf 1122313) (lf 1876069) (lf 1122313) (lf 1122313)) (node (lf 1253401) (lf 3391803) (lf 1253401) (lf 1253401)) (lf 11215908654132681342992) (lf 12101532526851584983048)) (node (node (lf 110512261243017) (lf 128108474212521) (lf 110512261243017) (lf 110512261243017)) (node (lf 4228046863) (lf 3473751) (lf 4228046863) (lf 4228046863)) (lf 103366241058964) (lf 53331750363153)) (node (node (lf 10134659219) (lf 25502253148) (lf 10134659219) (lf 10134659219)) (node (lf 125906229436549) (lf 3449251) (lf 125906229436549) (lf 125906229436549)) (lf 106115557073053) (lf 120960574849172))) (node (node (node (lf 2483200005) (lf 6241755165) (lf 2483200005) (lf 2483200005)) (node (lf 117108525670533) (lf 3375385) (lf 117108525670533) (lf 117108525670533)) (node (lf 7315267629) (lf 1736788) (lf 7315267629) (lf 7315267629)) (lf 125908377215173)) (node (node (lf 40134926016521) (lf 13134568226422339960868) (lf 40134926016521) (lf 40134926016521)) (node (lf 153933305774088) (lf 3342661) (lf 153933305774088) (lf 153933305774088)) (lf 12953460905) (lf 8560262142083443753096)) (node (node (lf 24740152582149) (lf 7315693613) (lf 24740152582149) (lf 24740152582149)) (node (lf 106113677893785) (lf 3408225) (lf 106113677893785) (lf 106113677893785)) (lf 12819341499) (lf 123709085524113)) (node (node (lf 46732801122323) (lf 3129406) (lf 46732801122323) (lf 46732801122323)) (node (lf 1368103) (lf 3416479) (lf 1368103) (lf 1368103)) (lf 516143) (lf 22951804950))) (node (node (node (lf 11074183301) (lf 1008927827197264028) (lf 11074183301) (lf 11074183301)) (node (lf 1237015) (lf 3522847) (lf 1237015) (lf 1237015)) (lf 8707709976289488437388) (lf 598087)) (node (node (lf 110512261111943) (lf 1612349146718289990) (lf 110512261111943) (lf 110512261111943)) (node (lf 972861642219094152) (lf 3244363) (lf 972861642219094152) (lf 972861642219094152)) (lf 1482805) (lf 14631420108)) (node (node (lf 3154255887) (lf 909391) (lf 3154255887) (lf 3154255887)) (node (lf 123705863905425) (lf 3539297) (lf 123705863905425) (lf 123705863905425)) (lf 4362575925) (lf 679955)) (node (node (lf 46732801187861) (lf 3162371) (lf 46732801187861) (lf 46732801187861)) (node (lf 89464347790445215167578120) (lf 3441023) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1441187619047702576) (lf 123709622395033))) (node (node (node (lf 4764917767) (lf 193520556802128) (lf 4764917767) (lf 4764917767)) (node (lf 188435) (lf 3178801) (lf 188435) (lf 188435)) (lf 35737416622121) (lf 113812943986823)) (node (node (lf 92919001325701) (lf 7047028777) (lf 92919001325701) (lf 92919001325701)) (node (lf 3959660571) (lf 3391829) (lf 3959660571) (lf 3959660571)) (lf 1387141674136010772) (lf 7449731143)) (node (node (lf 10035389073414974177288) (lf 1071986469257216176) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 55528894308389) (lf 3457383) (lf 55528894308389) (lf 55528894308389)) (lf 4094074909) (lf 1531270608053633044)) (node (node (lf 117108257235091) (lf 3293443) (lf 117108257235091) (lf 117108257235091)) (node (lf 1044931881915957384) (lf 1179664) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 869299194305052832) (lf 53332555816989)))) (node (node (node (node (lf 9798992004) (lf 6510321693) (lf 9798992004) (lf 9798992004)) (node (lf 117108525703317) (lf 3383707) (lf 117108525703317) (lf 117108525703317)) (node (lf 1532077) (lf 1474612) (lf 1532077) (lf 1532077)) (lf 46734143692805)) (node (node (lf 22541666164743) (lf 13134568226422340206660) (lf 22541666164743) (lf 22541666164743)) (node (lf 1261021641035644936) (lf 3375425) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106114751783057) (lf 12101532530700077023240)) (node (node (lf 6198790635083801870468) (lf 15638012073) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 157234323734550) (lf 3490135) (lf 157234323734550) (lf 157234323734550)) (lf 12752044182) (lf 14027448521)) (node (node (lf 84672462880915) (lf 25502253116) (lf 84672462880915) (lf 84672462880915)) (node (lf 810742502202318980) (lf 3187075) (lf 810742502202318980) (lf 810742502202318980)) (lf 1564735) (lf 22951903302))) (node (node (node (lf 4630683653) (lf 121510733455517) (lf 4630683653) (lf 4630683653)) (node (lf 117110136348821) (lf 3408153) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686309) (lf 1835104) (lf 11879686309) (lf 11879686309)) (lf 117111478853765)) (node (node (lf 40134926082057) (lf 129757943210180) (lf 40134926082057) (lf 40134926082057)) (node (lf 720660063086346376) (lf 3375433) (lf 720660063086346376) (lf 720660063086346376)) (lf 12953460881) (lf 181425459019852)) (node (node (lf 86321394720901) (lf 1639370194458083372) (lf 86321394720901) (lf 86321394720901)) (node (lf 123705863938201) (lf 3440993) (lf 123705863938201) (lf 123705863938201)) (lf 1548349) (lf 14027399313)) (node (node (lf 46731190542357) (lf 25636487230) (lf 46731190542357) (lf 46731190542357)) (node (lf 11745435815) (lf 3359103) (lf 11745435815) (lf 11745435815)) (lf 12953575611) (lf 123709622493385))) (node (node (node (lf 13221666949) (lf 1843297) (lf 13221666949) (lf 13221666949)) (node (lf 1677910035) (lf 3375401) (lf 1677910035) (lf 1677910035)) (lf 7449600047) (lf 4899528711)) (node (node (lf 84122371432581) (lf 1612345847780524070) (lf 84122371432581) (lf 84122371432581)) (node (lf 972865490711134344) (lf 3293515) (lf 972865490711134344) (lf 972865490711134344)) (lf 1387141674136125460) (lf 6241787981)) (node (node (lf 5301739535) (lf 909359) (lf 5301739535) (lf 5301739535)) (node (lf 123708011454617) (lf 3391845) (lf 123708011454617) (lf 123708011454617)) (lf 4362575917) (lf 1744981)) (node (node (lf 46732801122309) (lf 3187075) (lf 46732801122309) (lf 46732801122309)) (node (lf 792726454291169416) (lf 3506559) (lf 792726454291169416) (lf 792726454291169416)) (lf 175926223028284) (lf 123159866671304))) (node (node (node (lf 10134560903) (lf 23623114832) (lf 10134560903) (lf 10134560903)) (node (lf 188423) (lf 3391797) (lf 188423) (lf 188423)) (lf 35737416622097) (lf 13826056326)) (node (node (lf 110511187370117) (lf 57731139051561) (lf 110511187370117) (lf 110511187370117)) (node (lf 6107144219) (lf 3359063) (lf 6107144219) (lf 6107144219)) (lf 12617949348) (lf 14027448463)) (node (node (lf 6493974569610265067656) (lf 811091) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 55528894275589) (lf 3309933) (lf 55528894275589) (lf 55528894275589)) (lf 4094009373) (lf 120960776315076)) (node (node (lf 117108525670547) (lf 3326211) (lf 117108525670547) (lf 117108525670547)) (node (lf 1044931881915941000) (lf 1245208) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1613893) (lf 6241869909)))))
set_option maxRecDepth 65536 in
private def p2674835 : Prog := (q (q (q (q (q (q (q (q (w 0x7a2189c19503cd 0xbb416b431583a2 0xa1c15f81ec85af 0xafa18bc0ab051a) (w 0xabe157831985e2 0x65411e81a503da 0xc7617682ea8637 0x86c132831f859a)) (q (w 0xc8e12582050643 0x7a2192c3190519 0x7440ed426184c2 0xca617882ee864f) (w 0x9a4136832b85d2 0xcbe04c81ec865b 0xcc618581f30619 0x7d4185433385fe))) (q (q (w 0xaea19ac2ff061e 0xb2a15dc2bf05e2 0xce6177833785e2 0xb84162433b843e) (w 0x97c11542c585ba 0xaf617682bc85bb 0x91411742e1859a 0xcde19b82be848b)) (q (w 0x872168c2d305a1 0xbc4153421d859a 0xc1c045830c867b 0xa6c16482b6867f) (w 0xa7a1a0c103035e 0xcf4177429f85da 0xbc416c417b82f6 0xa6e14d810285b3)))) (q (q (q (w 0xbbe14382ef04d9 0x9a2178c20704d1 0x92412e433d83f2 0xcae19582668687) (w 0x8c21a2c0830171 0xb941614347831a 0xac21a4c2f50587 0x69c16782b185ca)) (q (w 0xb8c13c41a7843e 0xa660008299059f 0x6bc00082cf0569 0xa0c1758268859f) (w 0xb8e18f82688507 0x37411542218442 0xc7e19c826c85d7 0xba213fc28104fd))) (q (q (w 0xb4c16342818632 0xa1c165821a858f 0xafe0f38287857e 0xc5a171c2e30435) (w 0xa1414943178132 0x9ec13c80008527 0x9ee14282a284f3 0x6ba081c2990205)) (q (w 0x9d40004285856a 0xcdc10f427584ee 0x5a4136427783da 0xa1e14381ec8533) (w 0x79a151c15d05c5 0x2fc1a042b58586 0x41c0b940bd817a 0xaec0ed40bf820a))))) (q (q (q (q (w 0x5940844173862a 0x95c1a0416182c2 0x97c11b416584aa 0xd2e0e581ac8577) (w 0x2f21a2c03f0689 0x22c0f1405580aa 0x9fe13f8000817b 0x50a196c1690659)) (q (w 0x82c196434d81ca 0xaac154420b82b2 0x5e617c81790553 0xd3e0ca8223046d) (w 0xd2614c834903d1 0x5ca16dc2e505b5 0xad417a417383a2 0x5a40bc8298856b))) (q (q (w 0xa56155829482f3 0x5ea172c32b04d9 0xd3a0bdc29902d2 0x81c151432b8472) (w 0x613e80008547 0x6ba0a5c2a50295 0xadc0d7427d8566 0x6be15c81ae854b)) (q (w 0xa420a5c2ed0295 0xaac144429185a6 0x9f6173827c8513 0xa92000c2c90001) (w 0x4c408142a58592 0x4f409b80db0266 0x28c0508006827b 0x7540cb82788557)))) (q (q (q (w 0x32a159c1e903da 0x32c02b80c700aa 0x4a4093810880ab 0x49e18f821a8197) (w 0x18215bc08f03c1 0x9b201dc04f0076 0xa54063416b82d6 0x9fc15640c785f2)) (q (w 0x8da007c00f0316 0x62e111801b003a 0x2a2116c2630459 0xb7c12742378522) (w 0x23c0a0424f854a 0xbbc153426382c6 0x7240da417782ee 0x80c10d41c9838e))) (q (q (w 0xa9604081e28523 0x76e10d82e103b5 0x9aa153c14f05c5 0x89a156c21b0672) (w 0x87a0c1c1830496 0xcdc0f44227838a 0xaec18942b98436 0xb260ca81ec8577)) (q (w 0xb160f682c50469 0x7ec169c1d30571 0x8de11b82a085bf 0x1f4150c18d03c5) (w 0x4c00b80b485c3 0x5e10182ac8027 0xc5a173c15d05e1 0xc9a176c02f032a)))))) (q (q (q (q (q (w 0x6340f242f18406 0xc7e04c80aa862f 0x1a170c1f305c1 0xbaa193c305006a) (w 0xc9418a42eb8446 0x65411a43258152 0x7a219bc223046b 0x6641674339812e)) (q (w 0x9d41458078869f 0x7c406b80b880f3 0xc0c10382e284eb 0x22c0a08163029e) (w 0x22c0a0428b861e 0x7a604c81e88117 0x6de10f81b70435 0x1a10fc0f101f9))) (q (q (w 0x5da03dc07b0106 0x37409c408382d2 0x32c028805e82ef 0x26419240cb806e) (w 0x18e0318078864b 0x19605b80650171 0x2e203cc08904e9 0xbc18f42758112)) (q (w 0xc7e08b8340805f 0xc6416c81950575 0xb660aa80828577 0x8d21a8c1fb02c9) (w 0xb0c16d831304be 0x2ca11ac26b05ea 0x6140ee425f810e 0xd5612a826a86a7)))) (q (q (q (w 0xd5e0ca81d303cd 0x9fa1acc1d504f1 0x99a1adc0970136 0x4c40a5435d82a2) (w 0x52e04480b48263 0xb7212fc0cd04bd 0x93413342dd830a 0x61c0c982ce86bf)) (q (w 0x8240ff8284830f 0x6040cb81868413 0x65c04f81ea8303 0x65e1118228830f) (w 0xbea09fc0e1027d 0x4220f5c0cf01aa 0x8220b7c17102de 0x764036807704f2))) (q (q (w 0x1bc17f417183ba 0xca414c406f8606 0x74404c834883bb 0x5ce10181728413) (w 0x2114c2b50531 0x66416240018012 0x9a41408314856b 0x68e15781a28503)) (q (w 0x5c2157c2710611 0xb0c0f381930302 0xbcc17a81ff057a 0xa64196809d013e) (w 0x66c1a741718692 0x2e00581a48303 0x8c2019c033000d 0xca072c19101ca))))) (q (q (q (q (w 0x8ec0cb403f807e 0x9e01380aa8323 0x7a2055c23b05d5 0x8e419b419783a6) (w 0x32e06980ca834b 0x76a0f3c0990571 0x8dc09c41db83a2 0xc7a04bc133012e)) (q (w 0x2340614133837a 0x464084408d809e 0x9e04d80268213 0x46613c809f0565) (w 0x4da00cc0190279 0xa3414f831904c2 0xc2a09bc0a9051e 0x26409b402f805e))) (q (q (w 0x7cc0ef413780d2 0x7cc1504139831a 0xacc04e8118827b 0xae015835a8233) (w 0x9ba007c00f02ed 0x1ac13f417782da 0x8c0d441bd80e2 0x66c0f64023835a)) (q (w 0x75419c409b8136 0x246048834c8337 0x4ae0e7812b00c1 0x7620eac08903c5) (w 0x76615e82d705ba 0x34403081bf00bd 0x78e0e481ac80bf 0x6d20f4c1c304ed)))) (q (q (q (w 0x7fe109820f00be 0x7820eac18f03a9 0x6cc10a42318422 0x48c0bd41b18362) (w 0x24e00180928247 0x79a0bdc20303b5 0x1fc0f241b383a2 0x80c0d941db831a)) (q (w 0xc4c1ac82848367 0x4bc03041e784aa 0x14049421581a6 0x5340888108800b) (w 0x74c0c581e68127 0x8ac18981ed0312 0xb5c16182db0306 0x65411182f305ea))) (q (q (w 0x2a084c239046a 0x6c0e981e70312 0xc4c0d281ed0306 0x65408482390656) (w 0xac416182f305ae 0x2e11182f505b6 0xbdc16882910665 0xc7419e400b8016)) (q (w 0x5d408682668037 0x45c135410982ae 0x41c065411184da 0x41e12a82b48197) (w 0x7620a6c19303d1 0x1ac04b4157830a 0x25e0e8835280d7 0x2b20c1c0730649))))))) (q (q (q (q (q (q (w 0x2e2015c0a90056 0x6e413240a9810e 0x40a056c2050432 0x56c0a88117003a) (w 0xae40368077024e 0x5ec15f82e3002e 0x6a200bc20303a2 0x7c0a3401d833a)) (q (w 0x98c183401f8042 0x1b60b683408043 0x1de10182070601 0xbc2081c20506a1) (w 0x7ec110416d80e6 0x5060a083068313 0xc1a0c5c1fd05a5 0x94c1a1416382c6))) (q (q (w 0x23e04783068327 0xc1a042c085060d 0x51418341438286 0x2060408306828b) (w 0x39a070c0e1060d 0x4d407440e7826a 0x3ae09a80ea81d3 0xc1a05ec0bd060d)) (q (w 0x4fc183419d8516 0x3960728306827f 0xc1a045c08b060d 0x4d400241a5854a) (w 0x2460488306800b 0x8c209ac2b7060d 0x58c0a041b983e2 0x1a417f806f02da)))) (q (q (q (w 0x5b6153814080df 0xaac113803705f9 0xc0c06680b30172 0x1a4037816d00ea) (w 0xc6415e82cb05e2 0x80c0fb83130582 0x7440d081d7042e 0x1d6138830e80df)) (q (w 0x1ec057406f80de 0x74e15183028173 0x61416b822d02ad 0x61612081e282af) (w 0xa0a09ec0870279 0xc0c10e815d040e 0xcc0d641d9861e 0x4f40ec80bc8067))) (q (q (w 0x72c09c81c103f2 0x7cc0ea82410066 0x912019c18d05c2 0x44023818d04b2) (w 0x6ac0d481cf0542 0x11e1208033031a 0xcb2008c0110541 0xc240ae80bd83f2)) (q (w 0xc0c0cf81b104e2 0x141504047808e 0x6340ef8033008e 0xce0c681de800b) (w 0x760da81c70039 0x1a023c259045d 0x83c00e82a100fe 0x90400280330426))))) (q (q (q (q (w 0x440c2401d831a 0x14019820f003a 0x11c0114005831a 0x140d280e5000e) (w 0xc82002c241031a 0xc82008c2ad0326 0x760f7830f03f2 0x8bc011c2490641)) (q (w 0x7bc187818d0482 0x23c18b4033800a 0xc3c01982070606 0x8bc124801d03de) (w 0x760c68241000a 0x9040c680230465 0x140fc81ef061e 0x26c03580008047))) (q (q (w 0x45c14d80e70632 0x5440ad812d0596 0x4410d8127055a 0x60e480d905c6) (w 0x724000810f0021 0x7e41518303041e 0x75c0d083330482 0x1400e81ef061e)) (q (w 0x55417140018046 0xc3c0fc80010612 0x600e800503de 0xccc0008137062d) (w 0x75c184801d02aa 0x87a008c1a1000a 0x76c0798007064e 0x38c09682a30606)))) (q (q (q (w 0x4400e81ef061e 0x1600282410002 0x140738251045d 0x1600e818d0482) (w 0x40028015062d 0x6f2000c241068e 0xc2a002c02b004e 0x4fc18240118592)) (q (w 0x7440aa8170802b 0x8e02b80c8803b 0xc12013c0c704d9 0x4b4182402b81fe) (w 0x11e07083048067 0x58c187807702d9 0x15e138819d0282 0x1a4187817b067d))) (q (q (w 0xc1202bc27100ae 0x6fc02c40318062 0x41409480cb00c2 0x6e202cc03701a6) (w 0x3ec1824077810e 0x28e051800680ff 0x162063c2470609 0x13c0ff40038006)) (q (w 0x326121830480b3 0xc12020c0410609 0xf41824045808a 0xe601c8304807b) (w 0xc1201ac0350609 0x3c418240cb81de 0x38607c830481a7 0xc12071c0f70609)))))) (q (q (q (q (q (w 0x3cc07440e581fa 0x126079804881cf 0x1fa074c03301c9 0x32412e40ef808a) (w 0xc2c0ca832e81e3 0x3de03e80b281e7 0x2da03cc03d00f1 0x3da032c0650146)) (q (w 0xc400340a38142 0xf40a540b780ca 0x3e613a806481ef 0x3a2001c0510005) (w 0xd601a80c701a6 0x35c0518079016d 0xf4003405183e2 0xd1403240318062))) (q (q (w 0x7d40678045007b 0x404127835c80cb 0x226044800680f3 0x5f205bc0c901d5) (w 0x5dc1a040d7819a 0xcec1aa40fb82ca 0x96c07440fd8386 0xe40b080610196)) (q (w 0xcc068808d009e 0x84c10781b48073 0x236037830c80c3 0x92412680f10621) (w 0x40c0e0815b04ce 0x9ac13b816b04a6 0x26418480330436 0xbdc176819505fe)))) (q (q (q (w 0xc64163831d0596 0xc2c17f80f30582 0x5ac0ad80fa8197 0x60406f81990276) (w 0x6dc0c08071036e 0xcbc13081970336 0xa7c18c832905aa 0x264147828d0526)) (q (w 0x4aa06fc31105fe 0xbf407580d10226 0x29c01280290056 0xc8c0c0800900e2) (w 0xcbc0cb819b03a6 0xcc06382ff0132 0x406f83110612 0x56c1af40298196))) (q (q (w 0x6dc135816b02ca 0xc7416582f705be 0xa41608319058e 0xbfc04c80010622) (w 0x1cc0b940298196 0xbfc04c8029061a 0x984125800e8053 0xc6405581910136)) (q (w 0xa3c146829f05ae 0xc8c0d7400f81ba 0x3c00282df020e 0x88c11d80dd00d6) (w 0x60c18680010622 0x32c0d082ff0132 0xb6418480750052 0x3e15580ae800b))))) (q (q (q (q (w 0xb9c17483190021 0xbf401c82aa8053 0x4418c82cb044e 0x33404380af0616) (w 0xac0fc82e28057 0x7140ca82768057 0x104015808c8073 0xa4181803905fa)) (q (w 0xa02015c0050616 0x7cc054406b8406 0x1c4035830c80e3 0xac02281d3019a) (w 0xc0a015c309000a 0x1c6186833104be 0x8f4008817f0345 0x8540e081e5032a))) (q (q (w 0x2bc155804f00b2 0xbf40668087025e 0x1ac01c8303061a 0xe618580050052) (w 0xb040bf801b03c9 0x21c18580110636 0xa40358303061a 0x4601c8025000a)) (q (w 0x3341a282ab04bd 0xa8c18683310606 0x440d0800500d6 0x172008c3090056) (w 0x4440628341009a 0xca417780790232 0x8e4144831d0632 0xb341658205050a)))) (q (q (q (w 0xb8c07e81a705aa 0xbf40e282270312 0x21c05780250082 0x2541518303019a) (w 0x654002806f061a 0x6e00883090616 0xd40e980cd0171 0xc24002801b008a)) (q (w 0x69a00dc011012a 0x492014c195047a 0xa5c13380f5021a 0x12415d805b05d2) (w 0x940a3801f01da 0x2c1274025847a 0x5bc13682e50216 0x2406d802502ce))) (q (q (w 0xa1413e8279053a 0x8f411a825504ae 0x97c057809d013e 0xc3418180cd010e) (w 0x7ec1028203040e 0x6c1858309014a 0x260028011012a 0x51c076823d0575)) (q (w 0xba4194826d02ce 0xc2c04a800904d2 0x1c2004c0110036 0x6841718203040e) (w 0xc32005c005012a 0x2c1844017802e 0x3a004c0090022 0x21c17e80410006)))))))) (q (q (q (q (q (q (w 0x1bc168830d044e 0x59c0b7826d05ee 0x57418180cd01ae 0x53c18480050066) (w 0x5f2001c30b0012 0x2e097805302de 0x3e0a6806d004d 0xca402e80c504d9)) (q (w 0xb54165800f0512 0xbf401681c5044e 0x30c05d804b0016 0x81418680870182) (w 0xc2c0fc820303f6 0x714014400f819a 0x2c17e8011805a 0x1bc18680870186))) (q (q (w 0x57418180cd0616 0xc24004814f0006 0xd5c127401b800a 0x92408a80e7044a) (w 0xb0c16880ad04ca 0xbcc17a82f7063a 0x59c0b7803704da 0x4bc005817d00be)) (q (w 0x1840dd801105fa 0x3c00d806f061a 0x5440ad8303019a 0xc24002800302ba) (w 0xe1858009029e 0x7cc051803f01f1 0xc0c0668003002e 0x14184800902ba)))) (q (q (q (w 0x2603e80888007 0x232001c2d90005 0xc187800500a2 0x38c05b80e48017) (w 0xc2405f81790236 0x2d400480d3028e 0x33c181815301ee 0xc18781f101f2)) (q (w 0x3e0058309000a 0x834090829500a9 0xa64196817905f2 0x54c007809502d2) (w 0x35406782fd0606 0xc2c005830901f2 0x14001830f03e2 0x8c0988340801f))) (q (q (w 0x83408f8121052a 0x5e417c82f30402 0x5540b48299065a 0x2cc05d80cf0606) (w 0x1f405082fd00ce 0x7c400780310082 0xc240028003061e 0xc22007c30b0016)) (q (w 0xc340e8800b0452 0x2e1858195001e 0x3bc0a380bf01d5 0xc34000800901a6) (w 0xc2403283030416 0xd2c00980b504e2 0xc3c002804503ea 0x2600580c70006))))) (q (q (q (q (w 0xaac0c7820b0619 0xc0c13883090012 0x11406380650696 0xc3c002800b03ea) (w 0x7418440098006 0x20a005c30b00de 0x9c4184830302ba 0xc32007c003061e)) (q (w 0x48c004400b8016 0xc18782710612 0x21c0f881e08023 0xc1878005001e) (w 0xc240aa80bd0016 0x2e001830f04e2 0x1ea008c01105f9 0xaac05880690032))) (q (q (w 0x42408d811d0076 0xaa413d831d02ea 0xa640b482f905e6 0x3c138830902aa) (w 0x440e6804301aa 0x1400581f50012 0x84001c003061e 0x260ac8082800b)) (q (w 0x2e00180810285 0x38403f8093003d 0x2c00380c901a6 0xc02380150122) (w 0x22c0a78082800f 0xc17f80570612 0x2c17680068017 0x4d2000c0010616)))) (q (q (q (w 0x502003c0030422 0xc0a2400f8006 0x4e001808e8023 0x21200ac00300c5) (w 0xc02b40178006 0x660d9830e8007 0x3a00dc0010619 0x20c181814f002e)) (q (w 0x6e00d82ff0416 0x400ec2090619 0xc184401b8036 0xbfa00fc2ff0036) (w 0x6418640218006 0x6c157801f0002 0x5240af81328003 0xc8c09382ad050e))) (q (q (w 0x264103818b05c6 0x8418880050606 0xc32002c00104e6 0x9cc00280210366) (w 0x41884005861e 0x2600483028003 0xc184800500ee 0x5400681568033)) (q (w 0x25c18a8083030e 0x19415e82c30616 0xa6418182f305ea 0xc2400080050416) (w 0xc340e882ff0006 0x8e4185400d8016 0x14105830300ca 0xbfc00183090002)))))) (q (q (w 0x2e005830d001a 0x56400780130605 0x2c00e8083029e 0xf2005c005055e) (w 0xbfc18583350086 0x3411f8156801b 0x53c00b801101b2 0xbf418181eb05e6)) (q (w 0x48c10582990106 0xc240008005042e 0xbfc00c830d0006 0x7bc00340018016) (w 0xa340178009000a 0xc2400e830903ba 0x4005800504e2 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2674835 : (runProg 5 (evenMask 217) (s2674835,get4 s2674835 0) p2674835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h16 h28 h44 h58 h59 h62 h64 h91 h92 h120 h122 h123 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u43 := (R (R (R Z4130 u60 60) u107 107) u124 124)
  have u51 := (R (R (R Z4151 u60 60) u115 115) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u63 := (R (R (R Z4166 u60 60) u124 124) u127 127)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have good : Claims4 f s2674835 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u62 Z2339 62),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z495,Z3328,Z495,Z495⟩,⟨(R u21 Z1046 21),Z3950,(R u21 Z1046 21),(R u21 Z1046 21)⟩,Z1723⟩,⟨⟨(R u65 Z117 65),(R (R (R Z2461 u16 16) u44 44) u64 64),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z541 91),Z3569,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1196,Z1818⟩,⟨⟨Z184,(R u120 Z2685 120),Z184,Z184⟩,⟨Z720,Z3718,Z720,Z720⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2011⟩,⟨⟨Z405,(R u57 Z2928 57),Z405,Z405⟩,⟨Z924,Z3830,Z924,Z924⟩,Z1529,(R (R Z2166 u105 105) u122 122)⟩⟩,⟨⟨⟨Z35,(R u62 Z2346 62),Z35,Z35⟩,⟨Z500,Z3399,Z500,Z500⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z4076 u60 60) u124 124),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,Z1728⟩,⟨⟨Z152,(R Z2563 u58 58),Z152,Z152⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z3619,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1222,Z1865⟩,⟨⟨Z190,Z2753,Z190,Z190⟩,⟨(R (R (R u15 Z748 15) u16 16) u47 47),Z3756,(R (R (R u15 Z748 15) u16 16) u47 47),(R (R (R u15 Z748 15) u16 16) u47 47)⟩,(R u21 Z1449 21),(R u120 Z2049 120)⟩,⟨⟨Z459,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z459,Z459⟩,⟨(R Z933 u81 81),Z3873,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u63 (R u15 Z1563 15) 63),(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2368,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z505,Z3437,Z505,Z505⟩,⟨(R u85 Z1104 85),(R (R Z4145 u60 60) u124 124),(R u85 Z1104 85),(R u85 Z1104 85)⟩,Z1754⟩,⟨⟨Z175,(R (R Z2591 u113 113) u122 122),Z175,Z175⟩,⟨Z613,Z3654,Z613,Z613⟩,(R u57 Z1242 57),(R u101 Z1889 101)⟩,⟨⟨Z285,(R u120 Z2792 120),Z285,Z285⟩,⟨Z817,Z3762,Z817,Z817⟩,(R u62 Z1507 62),(R u57 (R u43 Z2067 43) 57)⟩,⟨⟨Z473,(R u128 (R u120 Z3310 120) 128),Z473,Z473⟩,⟨(R u91 Z970 91),Z3881,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u91 Z1584 91),Z2262⟩⟩,⟨⟨⟨Z88,(R (R (R Z2456 u44 44) u47 47) u64 64),Z88,Z88⟩,⟨(R u43 (R u15 Z519 15) 43),Z3521,(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,(R u85 Z1157 85),(R u51 (R u43 Z1782 43) 51)⟩,⟨⟨Z179,(R u51 Z2650 51),Z179,Z179⟩,⟨(R Z617 u92 92),Z3670,(R Z617 u92 92),(R Z617 u92 92)⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z1908 37)⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u128 (R u120 Z2899 120) 128),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,⟨Z883,Z3784,Z883,Z883⟩,(R u62 Z1516 62),(R (R Z2138 u44 44) u58 58)⟩,⟨⟨Z480,Z3321,Z480,Z480⟩,⟨(R Z1037 u92 92),Z3886,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R (R Z1630 u16 16) u64 64),Z2329⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u62 Z2341 62),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z496,Z3331,Z496,Z496⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z3958 u60 60) u124 124),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,Z1724⟩,⟨⟨(R u65 Z118 65),(R u57 (R u51 Z2490 51) 57),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z546 91),Z3570,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1199,(R Z1839 u44 44)⟩,⟨⟨Z185,(R u120 Z2686 120),Z185,Z185⟩,⟨Z723,Z3719,Z723,Z723⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2016⟩,⟨⟨(R u1 Z408 1),(R u62 Z3178 62),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z925,Z3854,Z925,Z925⟩,Z1538,(R (R Z2167 u105 105) u122 122)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u62 Z2348 62),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z501,Z3412,Z501,Z501⟩,⟨Z1076,(R (R Z4111 u60 60) u124 124),Z1076,Z1076⟩,(R Z1734 u33 33)⟩,⟨⟨Z155,(R Z2565 u58 58),Z155,Z155⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z3620,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R u120 Z1224 120),Z1868⟩,⟨⟨Z247,(R u62 Z2770 62),Z247,Z247⟩,⟨(R (R (R u15 Z749 15) u16 16) u47 47),Z3758,(R (R (R u15 Z749 15) u16 16) u47 47),(R (R (R u15 Z749 15) u16 16) u47 47)⟩,(R Z1470 u61 61),(R u120 Z2054 120)⟩,⟨⟨Z462,(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64),Z462,Z462⟩,⟨(R Z934 u81 81),Z3874,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u63 (R u15 Z1569 15) 63),(R (R (R u43 Z2194 43) u44 44) u59 59)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2373,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z506,Z3439,Z506,Z506⟩,(R u85 Z1108 85),(R u43 Z1770 43)⟩,⟨⟨Z176,(R Z2593 u122 122),Z176,Z176⟩,⟨(R Z614 u92 92),Z3661,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u57 Z1245 57),(R u101 Z1895 101)⟩,⟨⟨Z287,Z2806,Z287,Z287⟩,⟨Z820,Z3763,Z820,Z820⟩,Z1512,(R u57 (R u43 Z2076 43) 57)⟩,⟨⟨Z475,(R u128 (R (R (R Z3313 u124 124) u126 126) u127 127) 128),Z475,Z475⟩,⟨Z989,Z3882,Z989,Z989⟩,(R (R Z1603 u79 79) u127 127),Z2264⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u43 Z521 43),Z3524,(R u43 Z521 43),(R u43 Z521 43)⟩,Z1182,(R u51 (R u43 Z1785 43) 51)⟩,⟨⟨Z180,(R u51 Z2651 51),Z180,Z180⟩,⟨Z618,Z3707,Z618,Z618⟩,(R Z1313 u58 58),Z1958⟩,⟨⟨Z353,(R u128 (R u120 Z2902 120) 128),Z353,Z353⟩,⟨Z897,Z3787,Z897,Z897⟩,(R u62 Z1518 62),(R (R Z2140 u44 44) u58 58)⟩,⟨⟨Z486,Z3322,Z486,Z486⟩,⟨(R Z1039 u92 92),Z3896,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u62 Z2332 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u62 Z2343 62),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z497,Z3339,Z497,Z497⟩,⟨(R u85 Z1060 85),(R (R Z4031 u60 60) u124 124),(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1726⟩,⟨⟨Z141,Z2541,Z141,Z141⟩,⟨Z565,Z3591,Z565,Z565⟩,(R Z1206 u56 56),(R Z1842 u44 44)⟩,⟨⟨Z187,Z2689,Z187,Z187⟩,⟨(R u15 Z741 15),Z3721,(R u15 Z741 15),(R u15 Z741 15)⟩,(R (R Z1339 u89 89) u122 122),Z2029⟩,⟨⟨(R u65 Z434 65),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z929,Z3861,Z929,Z929⟩,Z1540,(R (R Z2168 u105 105) u122 122)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u62 Z2349 62),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z503,Z3432,Z503,Z503⟩,⟨(R u21 Z1080 21),(R (R Z4121 u60 60) u124 124),(R u21 Z1080 21),(R u21 Z1080 21)⟩,Z1752⟩,⟨⟨Z160,(R Z2567 u58 58),Z160,Z160⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z3641,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R u120 Z1226 120),Z1870⟩,⟨⟨Z259,(R u62 Z2771 62),Z259,Z259⟩,⟨Z815,Z3759,Z815,Z815⟩,(R u85 Z1475 85),Z2055⟩,⟨⟨Z469,(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64),Z469,Z469⟩,⟨Z936,Z3875,Z936,Z936⟩,(R u63 (R u15 Z1573 15) 63),(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z2379 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z512,Z3467,Z512,Z512⟩,Z1128,(R u51 (R u43 Z1773 43) 51)⟩,⟨⟨Z177,(R (R u51 Z2615 51) u59 59),Z177,Z177⟩,⟨(R Z615 u92 92),Z3665,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1288,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,⟨⟨(R u15 Z308 15),(R u63 (R u51 Z2823 51) 63),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z821,Z3764,Z821,Z821⟩,(R u62 Z1513 62),(R u57 (R u43 Z2080 43) 57)⟩,⟨⟨Z478,Z3317,Z478,Z478⟩,⟨Z1012,Z3883,Z1012,Z1012⟩,(R (R Z1628 u28 28) u64 64),Z2267⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z2459 u16 16) u47 47) u64 64),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u43 (R u15 Z525 15) 43),Z3545,(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,Z1187,Z1798⟩,⟨⟨Z181,(R u51 Z2657 51),Z181,Z181⟩,⟨(R u15 Z621 15),Z3708,(R u15 Z621 15),(R u15 Z621 15)⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z1970 37)⟩,⟨⟨(R Z375 u16 16),(R u120 Z2908 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z898,Z3789,Z898,Z898⟩,(R u62 Z1519 62),(R (R Z2141 u44 44) u58 58)⟩,⟨⟨Z489,Z3325,Z489,Z489⟩,⟨(R Z1040 u92 92),(R (R Z3915 u60 60) u124 124),(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R Z1653 u92 92),Z2333⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u62 Z2345 62),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z498,Z3341,Z498,Z498⟩,⟨(R u85 Z1062 85),(R (R Z4047 u60 60) u124 124),(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1727⟩,⟨⟨Z149,(R Z2562 u58 58),Z149,Z149⟩,⟨(R (R Z587 u16 16) u44 44),Z3614,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1216,(R Z1843 u44 44)⟩,⟨⟨Z188,(R u120 Z2692 120),Z188,Z188⟩,⟨(R (R (R u15 Z747 15) u16 16) u47 47),Z3722,(R (R (R u15 Z747 15) u16 16) u47 47),(R (R (R u15 Z747 15) u16 16) u47 47)⟩,(R (R u91 (R Z1388 u89 89) 91) u92 92),(R u120 Z2043 120)⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨(R Z930 u81 81),Z3866,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1553,(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2362,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z504,Z3433,Z504,Z504⟩,⟨(R u85 Z1103 85),(R (R Z4138 u60 60) u124 124),(R u85 Z1103 85),(R u85 Z1103 85)⟩,Z1753⟩,⟨⟨Z161,(R (R Z2588 u113 113) u122 122),Z161,Z161⟩,⟨(R Z612 u92 92),Z3652,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u120 Z1228 120),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,⟨⟨Z284,(R (R Z2776 u53 53) u56 56),Z284,Z284⟩,⟨Z816,Z3760,Z816,Z816⟩,Z1500,(R u120 Z2056 120)⟩,⟨⟨Z472,(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),Z472,Z472⟩,⟨(R u91 Z967 91),Z3880,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u91 Z1580 91),Z2260⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2435,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u43 Z516 43),Z3508,(R u43 Z516 43),(R u43 Z516 43)⟩,(R u21 Z1144 21),(R u43 Z1774 43)⟩,⟨⟨Z178,(R (R u51 Z2618 51) u59 59),Z178,Z178⟩,⟨(R Z616 u92 92),Z3668,(R Z616 u92 92),(R Z616 u92 92)⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z1907 37)⟩,⟨⟨(R u15 Z309 15),(R u63 (R u51 Z2824 51) 63),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z822,Z3776,Z822,Z822⟩,(R u62 Z1515 62),Z2117⟩,⟨⟨Z479,Z3318,Z479,Z479⟩,⟨(R Z1036 u92 92),Z3885,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z2270 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u43 (R u15 Z530 15) 43),Z3564,(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,Z1190,(R (R (R Z1817 u97 97) u107 107) u115 115)⟩,⟨⟨Z182,Z2663,Z182,Z182⟩,⟨(R u15 Z622 15),Z3716,(R u15 Z622 15),(R u15 Z622 15)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u101 Z1988 101)⟩,⟨⟨Z400,(R u57 Z2926 57),Z400,Z400⟩,⟨Z903,Z3816,Z903,Z903⟩,(R u62 Z1520 62),(R (R Z2164 u105 105) u122 122)⟩,⟨⟨Z492,Z3327,Z492,Z492⟩,⟨(R Z1041 u92 92),(R (R Z3937 u60 60) u124 124),(R Z1041 u92 92),(R Z1041 u92 92)⟩,Z1712,(R u62 Z2335 62)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2674835 ok2674835)
