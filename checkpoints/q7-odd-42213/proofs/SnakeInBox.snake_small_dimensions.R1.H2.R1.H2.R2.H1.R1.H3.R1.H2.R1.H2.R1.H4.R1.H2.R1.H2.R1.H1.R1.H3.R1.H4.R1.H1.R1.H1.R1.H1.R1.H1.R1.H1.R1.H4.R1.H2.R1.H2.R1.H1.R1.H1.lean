import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2755213 : Store4 := (node (node (node (node (node (lf 57349) (lf 4228243495) (lf 14027448465) (lf 2023635)) (node (lf 918828892453732493) (lf 1098977826827436180) (lf 16846119067) (lf 1139548160517701820)) (node (lf 119859250954395) (lf 9298010295745849426076) (lf 1144036915530088654) (lf 3342661)) (node (lf 810742502202318980) (lf 117661570228358) (lf 128108608659625) (lf 98967321215016))) (node (node (lf 11074084997) (lf 26941189333009) (lf 14430134419) (lf 16443547861)) (node (lf 1543675923) (lf 3959840795) (lf 51132995575837) (lf 3187075)) (node (lf 8117414157133615939724) (lf 17114325167) (lf 1013430876934635680) (lf 3162467)) (node (lf 15503581351) (lf 1794253) (lf 15906676909) (lf 139650057355316))) (node (node (lf 4765048839) (lf 106114751766673) (lf 1761367) (lf 136905708437720)) (node (lf 29139004465157) (lf 68723570860085) (lf 139103322218653) (lf 3244315)) (node (lf 4362346513) (lf 106115624304800) (lf 8707908163813707907236) (lf 3309947)) (node (lf 1044931881915941000) (lf 15906480325) (lf 16040911023) (lf 123159664394326))) (node (node (lf 9740061023700435124228) (lf 1532083) (lf 123709622509781) (lf 17114816699)) (node (lf 954862087519248516) (lf 139101174472891) (lf 69825364451415) (lf 3260715)) (node (lf 29139809902597) (lf 125908377182341) (lf 9076870068535266394278) (lf 1753174)) (node (lf 7315365933) (lf 14966989007) (lf 130857454665904) (lf 139654620758136)))) (node (node (node (lf 1106053) (lf 4058562945784431820814) (lf 15101206673) (lf 2056371)) (node (lf 113261375774854) (lf 104465551376534) (lf 68725987057755) (lf 69827176546398)) (node (lf 33537051025429) (lf 4362592303) (lf 53332622934096) (lf 3195211)) (node (lf 1368103) (lf 7047012421) (lf 15638241449) (lf 123156577386536))) (node (node (lf 13221601413) (lf 35737416605713) (lf 46734814781461) (lf 16712130791)) (node (lf 3422740499) (lf 12685107379) (lf 105181121531399715726917660) (lf 3293443)) (node (lf 2214780943) (lf 35738356162593) (lf 15504023779) (lf 3178861)) (node (lf 26940786663461) (lf 5436448837) (lf 139104127590605) (lf 125357211287616))) (node (node (lf 13355786375) (lf 12953460905) (lf 51682885550102) (lf 2056315)) (node (lf 10182836931262867980292) (lf 68723839311925) (lf 139103053652125) (lf 3178789)) (node (lf 53330676293661) (lf 1613893) (lf 1892455) (lf 105562780467216)) (node (lf 163831125229612) (lf 8707854109071898083468) (lf 140203773452495) (lf 139652339056726))) (node (node (lf 92368171745412) (lf 33538661834773) (lf 123159866687700) (lf 68727732019261)) (node (lf 14429642899) (lf 106115557138605) (lf 6376054863) (lf 3211569)) (node (lf 55528894275589) (lf 1630279) (lf 1908841) (lf 2031736)) (node (lf 12684992677) (lf 16040845519) (lf 1007667) (lf 12684992677)))) (node (node (node (lf 1409359877) (lf 12819226791) (lf 5704933395) (lf 9224480056518695862450)) (node (lf 114910844559501) (lf 135252682260630) (lf 68725718605853) (lf 140204578693311)) (node (lf 2213753419977885646860) (lf 8523341871) (lf 123710025212065) (lf 3342667)) (node (lf 1324083581899038726) (lf 468418346409820168) (lf 1941613) (lf 138549740404776))) (node (node (lf 7231862348606289805445) (lf 106114751783081) (lf 46734747664404) (lf 17114783959)) (node (lf 10403111059) (lf 16845889723) (lf 139103053766869) (lf 3244301)) (node (lf 6375858209) (lf 292768064666468384) (lf 55531981545509) (lf 3211631)) (node (lf 468400752277372964) (lf 7315497029) (lf 1957999) (lf 139650862661696))) (node (node (lf 11208417415) (lf 1466419) (lf 119311441649815) (lf 8523833435)) (node (lf 117110136283283) (lf 33538661785629) (lf 69825498701915) (lf 3162407)) (node (lf 123705863938193) (lf 5704818693) (lf 495453140528414790) (lf 126453501706256)) (node (lf 12483674284) (lf 7449747535) (lf 16040960233) (lf 139653010145376))) (node (node (lf 9887797121271134789636) (lf 32988906012692) (lf 6376104027) (lf 68727664902204)) (node (lf 1946378259) (lf 139101174472877) (lf 140202833862875) (lf 3178813)) (node (lf 95119098552453) (lf 6912925767) (lf 8121032807) (lf 105563585773596)) (node (lf 15906349229) (lf 1712209) (lf 67076786634802) (lf 15906349229)))) (node (node (node (lf 4630683653) (lf 16040452239) (lf 14430150867) (lf 16712114357)) (node (lf 7674638256168252850316) (lf 4094124059) (lf 68725987057741) (lf 1148555359906676926)) (node (lf 103914654638229) (lf 12953575599) (lf 1013431976714764496) (lf 3178845)) (node (lf 11342766215) (lf 647245) (lf 1639370194458083372) (lf 125356405981236))) (node (node (lf 4764803079) (lf 11879702673) (lf 9003002018649834406036) (lf 2023639)) (node (lf 1220629) (lf 35738222026805) (lf 139103322218709) (lf 3178773)) (node (lf 423372451980984334) (lf 106115691323553) (lf 468429893160960036) (lf 3342703)) (node (lf 97318121824421) (lf 14027432133) (lf 1648378493358686254) (lf 126458065109076))) (node (node (lf 22541129293831) (lf 1378133375302656018) (lf 9076798002144061571222) (lf 17114833147)) (node (lf 117110136283269) (lf 95507501207548606221221916) (lf 6510338135) (lf 3326247)) (node (lf 123156108116112) (lf 11953940565911115702276) (lf 131407277777095) (lf 1376296)) (node (lf 3288702989) (lf 7449862223) (lf 130857723298000) (lf 139653278580836))) (node (node (lf 112710479126669) (lf 103915996881045) (lf 8255135771) (lf 139104127525053)) (node (lf 120409073885339) (lf 139100905971869) (lf 140202699612375) (lf 3277119)) (node (lf 125905424130181) (lf 56630687883271) (lf 66527500738601) (lf 126454307012636)) (node (lf 3288719399) (lf 6510223377) (lf 2007251) (lf 3288719399))))) (node (node (node (node (lf 155653) (lf 3154436111) (lf 15101206733) (lf 2023603)) (node (lf 918828892453707908) (lf 9002857884217955877012) (lf 9224371956933029675162) (lf 9335178535360133824700)) (node (lf 119859250946194) (lf 1564735) (lf 1843297) (lf 3211591)) (node (lf 1026919682631073957) (lf 126457663250566) (lf 16712016103) (lf 105564391079976))) (node (node (lf 13221568645) (lf 35737416622097) (lf 1744981) (lf 16443547829)) (node (lf 1812111379) (lf 8254873627) (lf 68725718556701) (lf 3195139)) (node (lf 8117414157133615890572) (lf 1144019871287689390) (lf 1859683) (lf 3228003)) (node (lf 15503515783) (lf 1794255) (lf 16980484301) (lf 116561118134336))) (node (node (lf 9597689991) (lf 12953460909) (lf 51682885648454) (lf 1121531563521933528)) (node (lf 46731190509573) (lf 68723570860061) (lf 139103053717709) (lf 3326235)) (node (lf 6509830161) (lf 869299194305052832) (lf 9003056068993060733092) (lf 3342715)) (node (lf 385069) (lf 13758931085) (lf 17114718415) (lf 125358687682646))) (node (node (lf 92918464454791) (lf 1466515) (lf 136903762043093) (lf 16846119099)) (node (lf 1237015) (lf 103916399665309) (lf 6376087639) (lf 3309867)) (node (lf 55528894308389) (lf 125358554316997) (lf 9076843046387410583718) (lf 1835104)) (node (lf 11879686309) (lf 14966972615) (lf 129757943038128) (lf 139654889193596)))) (node (node (node (lf 1204357) (lf 11879702695) (lf 1728595) (lf 1859795)) (node (lf 44533509398543) (lf 135252682358950) (lf 53332555816989) (lf 69827176546366)) (node (lf 33537319477269) (lf 69823350956079) (lf 53332622934048) (lf 3244363)) (node (lf 25841275035655) (lf 4765294601) (lf 136904835899561) (lf 125355600674856))) (node (node (lf 11074183301) (lf 35737416572945) (lf 51132995510293) (lf 16712130775)) (node (lf 3025491222364862709779) (lf 12685107355) (lf 123709890978005) (lf 3326211)) (node (lf 4228128791) (lf 35738221944865) (lf 15436906723) (lf 3244397)) (node (lf 22542605918217) (lf 6241787981) (lf 139104127590573) (lf 126456722931776))) (node (node (lf 10134610055) (lf 11879653521) (lf 122610110882003) (lf 8523849851)) (node (lf 10182981046450943836164) (lf 35738221912093) (lf 8265136760400524181660) (lf 3227941)) (node (lf 53330676293649) (lf 5704884293) (lf 57731273252903) (lf 117657408552976)) (node (lf 1433773) (lf 1695823) (lf 140203773452463) (lf 125359358771296))) (node (node (lf 92368641532038) (lf 29140480991253) (lf 136354006221012) (lf 68727731888189)) (node (lf 14429642887) (lf 106115557138589) (lf 8523604055) (lf 3326257)) (node (lf 10773348923201055662084) (lf 5839118407) (lf 66527500755045) (lf 2064508)) (node (lf 11611185293) (lf 14966972559) (lf 811091) (lf 11611185293)))) (node (node (node (lf 4630585349) (lf 11745419407) (lf 6107619411) (lf 16980582645)) (node (lf 6493974569610265067656) (lf 1107989973884518550) (lf 53332555767885) (lf 1148555360443678942)) (node (lf 3394471143134332141588) (lf 11732696719620923932718) (lf 123710025179345) (lf 3178833)) (node (lf 1324114368627269638) (lf 57179302821896) (lf 68726792429645) (lf 139649252048936))) (node (node (lf 1105927) (lf 11879702697) (lf 50583239688212) (lf 2089207)) (node (lf 14161207443) (lf 12550824091) (lf 121510733455517) (lf 3244303)) (node (lf 4228079639) (lf 35738289045536) (lf 59930162274341) (lf 3244399)) (node (lf 468396903785332744) (lf 7315628109) (lf 69826438291535) (lf 117661971955796))) (node (node (lf 13355901063) (lf 3959857203) (lf 122609976533143) (lf 8523833403)) (node (lf 99516339626117) (lf 68723570810925) (lf 6510338139) (lf 3211559)) (node (lf 123708011454621) (lf 6778560517) (lf 495453140528414758) (lf 138548129792016)) (node (lf 1417261) (lf 6375989319) (lf 16040960177) (lf 126459138850916))) (node (node (lf 86321394720901) (lf 29140413874196) (lf 8255152219) (lf 68727664771132)) (node (lf 3959660571) (lf 139101174472861) (lf 123710025162959) (lf 3244349)) (node (lf 125905692598437) (lf 5839052807) (lf 66527500754985) (lf 116558702215196)) (node (lf 15906218125) (lf 6510223439) (lf 2023669) (lf 15906218125)))) (node (node (node (lf 4630814725) (lf 8781505959783715618958) (lf 14698586323) (lf 16980549861)) (node (lf 7674638256168252850312) (lf 8254890043) (lf 53332555702301) (lf 1148553160883421374)) (node (lf 6936696433977169445004) (lf 17114341567) (lf 1013431976714764448) (lf 3277149)) (node (lf 15503532199) (lf 745551) (lf 1639378441399271468) (lf 126455917625396))) (node (node (lf 4764852231) (lf 106114751766697) (lf 9002984002601856041108) (lf 2039929)) (node (lf 29139004465171) (lf 35738222026781) (lf 123709890928797) (lf 3227925)) (node (lf 1318945) (lf 106115557105825) (lf 486445941139210276) (lf 3252619)) (node (lf 792726454291169416) (lf 14832771277) (lf 1648386740299874350) (lf 136353669906516))) (node (node (lf 2751537159) (lf 1482931) (lf 9076770979996205891734) (lf 16980599003)) (node (lf 810733704834072708) (lf 95509714830349899919622172) (lf 69825498701903) (lf 3162411)) (node (lf 1351717) (lf 125908377247941) (lf 128108608413863) (lf 1474612)) (node (lf 7315267629) (lf 7449731087) (lf 130857723297968) (lf 136354877866086))) (node (node (lf 112710479093893) (lf 846776247694688404) (lf 4501428942933745877018) (lf 1139548161054703836)) (node (lf 120409073868947) (lf 139100905906333) (lf 140202699579599) (lf 3350935)) (node (lf 125906229502117) (lf 12027736550504854511622) (lf 7047258153) (lf 136349911810076)) (node (lf 4228259887) (lf 12396644407632502292496) (lf 2007219) (lf 4228259887))))) (node (node (node (node (lf 155655) (lf 7449468967) (lf 123709085556881) (lf 2056419)) (node (lf 9961593105863934074886) (lf 1098981675319459988) (lf 1810525) (lf 1139544861982818492)) (node (lf 1286173) (lf 4362592315) (lf 53332690051153) (lf 3227975)) (node (lf 1026915284316102788) (lf 126458200121478) (lf 15638257833) (lf 116559507521576))) (node (node (lf 10000375941) (lf 35737416605737) (lf 51132995625029) (lf 16443416757)) (node (lf 3422724115) (lf 4501284810151336230938) (lf 68725718491165) (lf 3227907)) (node (lf 4228128795) (lf 1581121) (lf 6913040483) (lf 3309923)) (node (lf 1035923583082487942) (lf 14631420108) (lf 16980484269) (lf 117660629778496))) (node (node (lf 10134560903) (lf 11879686289) (lf 51682885648406) (lf 136905708339416)) (node (lf 46732801187861) (lf 35738221977645) (lf 121510330736797) (lf 3244321)) (node (lf 6510092321) (lf 106115624206496) (lf 9003074083391570215076) (lf 1179664)) (node (lf 483373) (lf 15906611405) (lf 17114718383) (lf 126458199326806))) (node (node (lf 92918464454789) (lf 1482805) (lf 136904298930391) (lf 2072701)) (node (lf 5838659603) (lf 139100906021045) (lf 8523604059) (lf 3326251)) (node (lf 55528088969221) (lf 116561924366468) (lf 9076870068535266164902) (lf 1867876)) (node (lf 12685025453) (lf 16040714439) (lf 1007715) (lf 12685025453)))) (node (node (node (lf 1204359) (lf 12819243183) (lf 5839167571) (lf 1859763)) (node (lf 44533509529617) (lf 135252682358934) (lf 68725718605909) (lf 69827176415294)) (node (lf 51129505521685) (lf 8523358271) (lf 53332622835744) (lf 3260747)) (node (lf 56628003282983) (lf 5436383241) (lf 16712016041) (lf 126455112319016))) (node (node (lf 13221666949) (lf 11215841098488869093392) (lf 50583239802948) (lf 2040055)) (node (lf 10134659219) (lf 16845873339) (lf 139103322218715) (lf 3350935)) (node (lf 6375612439) (lf 35738289143856) (lf 1876069) (lf 3309933)) (node (lf 26940786647049) (lf 7315529805) (lf 130307497500845) (lf 136352327729216))) (node (node (lf 11208351879) (lf 12953460881) (lf 122610110881991) (lf 8389615707)) (node (lf 99516339626131) (lf 68723839311917) (lf 1826911) (lf 3260709)) (node (lf 10625756967207516209168) (lf 6778626117) (lf 56631493189671) (lf 123154966773776)) (node (lf 1532077) (lf 5436465223) (lf 140203773255855) (lf 126458870415456))) (node (node (lf 92368641532036) (lf 33538661720085) (lf 136354476007638) (lf 68726792364093)) (node (lf 117657878806662) (lf 139101174472885) (lf 8523604047) (lf 3227955)) (node (lf 10773348927599370608644) (lf 6912860231) (lf 7047274597) (lf 2080894)) (node (lf 15906218149) (lf 16040714383) (lf 811059) (lf 15906218149)))) (node (node (node (lf 4630618117) (lf 16040452263) (lf 5839151123) (lf 16712114405)) (node (lf 7674566190327676371080) (lf 4228358203) (lf 68725987057749) (lf 1148555360443678910)) (node (lf 3394471143134332092428) (lf 12953575611) (lf 123709890961569) (lf 3211601)) (node (lf 11745435815) (lf 57179973926920) (lf 68726792429613) (lf 105565196386356))) (node (node (lf 1543577607) (lf 106114751783057) (lf 9003002018649834406084) (lf 16577781975)) (node (lf 12013756563) (lf 9224227824150620029082) (lf 139103053766813) (lf 3293455)) (node (lf 6375858199) (lf 35738154827808) (lf 486445941139456068) (lf 3285391)) (node (lf 468400752277372936) (lf 7315496973) (lf 69826438291503) (lf 123159530176596))) (node (node (lf 13356032135) (lf 3557187603) (lf 9076798002144061571270) (lf 8255135803)) (node (lf 117108525670533) (lf 68723570810909) (lf 53332690001999) (lf 3227943)) (node (lf 123708011454609) (lf 55531042086981) (lf 468430992672604198) (lf 139647641436176)) (node (lf 3288703013) (lf 7449731143) (lf 15906709713) (lf 136354743648356))) (node (node (lf 95117487743109) (lf 270245118056103956) (lf 6241869851) (lf 563017030879117372)) (node (lf 6107144219) (lf 103915996946589) (lf 140202833862871) (lf 3326269)) (node (lf 99517145063557) (lf 6912794631) (lf 7047274537) (lf 117658213859356)) (node (lf 8707709976289488437388) (lf 6510223437) (lf 2056437) (lf 8707709976289488437388)))) (node (node (node (lf 9463472261) (lf 1450033) (lf 14295916691) (lf 16980549845)) (node (lf 7674638256168252833928) (lf 4228341787) (lf 68725987057693) (lf 9408965512754617893054)) (node (lf 8117288054694580748428) (lf 140200686117039) (lf 1013431976714698912) (lf 3342685)) (node (lf 127004935774343) (lf 181425459019852) (lf 16980484325) (lf 136351522422836))) (node (node (lf 2617434119) (lf 97318390276241) (lf 9003002017000365523092) (lf 1121531563521933528)) (node (lf 46731190509587) (lf 68723839311931) (lf 139103322218701) (lf 3277077)) (node (lf 4362346525) (lf 869299194305052832) (lf 9003074085041039229124) (lf 3187075)) (node (lf 1044931881915957412) (lf 15906513101) (lf 17114718439) (lf 138552693194836))) (node (node (lf 2751537157) (lf 12550840499) (lf 9076798002144061472918) (lf 16980598971)) (node (lf 954848892909928580) (lf 106115557187765) (lf 6510338127) (lf 3195179)) (node (lf 29140078370853) (lf 117111747289221) (lf 131407143297191) (lf 1572928)) (node (lf 4094009381) (lf 4058707078566841466894) (lf 1071986469257216176) (lf 138553901154406))) (node (node (lf 112711552966797) (lf 1098981675319574692) (lf 14967087323) (lf 1139548161054703804)) (node (lf 102265051635858) (lf 7084401006900703232156) (lf 1008928926708973774) (lf 3227973)) (node (lf 125905692565637) (lf 127008023109831) (lf 8121032745) (lf 138548935098396)) (node (lf 3288719375) (lf 15101206735) (lf 2056439) (lf 3288719375))))) (node (node (node (node (lf 141838207991812) (lf 7449600047) (lf 14027432081) (lf 2056403)) (node (lf 113811198713999) (lf 12819161239) (lf 53332555817045) (lf 2089087)) (node (lf 33537319477275) (lf 69823350956091) (lf 53332690051105) (lf 3162443)) (node (lf 1026919682631049348) (lf 5436399685) (lf 16712016101) (lf 117659019165736))) (node (node (lf 11074117765) (lf 26941055115281) (lf 51132995624981) (lf 17114800375)) (node (lf 5570207763) (lf 12819341499) (lf 105180088500219139439820828) (lf 3252619)) (node (lf 6375612443) (lf 35738356260913) (lf 194620404039779) (lf 3342691)) (node (lf 1384489) (lf 1679437) (lf 15906480301) (lf 123158187999296))) (node (node (lf 11208302727) (lf 106114751733905) (lf 47834259308566) (lf 136905574121688)) (node (lf 46732801122309) (lf 35738221977629) (lf 139103053717661) (lf 3326241)) (node (lf 35736342732817) (lf 106115489988768) (lf 9003074085041038983332) (lf 85771570872336)) (node (lf 483375) (lf 15906480269) (lf 16040714415) (lf 136353804124246))) (node (node (lf 79174032212100) (lf 33538661834789) (lf 136904298930389) (lf 68727732019293)) (node (lf 5838659591) (lf 139100906021021) (lf 69825364418639) (lf 3178801)) (node (lf 55528894341157) (lf 125358017388676) (lf 9076870067985174806694) (lf 1884262)) (node (lf 15906250925) (lf 13893165199) (lf 1007699) (lf 15906250925)))) (node (node (node (lf 9798992004) (lf 16040468655) (lf 6107603027) (lf 1728691)) (node (lf 2951695233922430500872) (lf 135251876954262) (lf 51133398294557) (lf 69826371108926)) (node (lf 51131384569877) (lf 8523341883) (lf 53332488618016) (lf 3293515)) (node (lf 56627600613383) (lf 57179973926980) (lf 1117020816129425576) (lf 136350717116456))) (node (node (lf 13221798021) (lf 11215908654132681342992) (lf 50583239802900) (lf 17114783975)) (node (lf 14161191059) (lf 12819325083) (lf 123709890977949) (lf 3211529)) (node (lf 6375612431) (lf 35738289143840) (lf 59930162520101) (lf 3342701)) (node (lf 216195324652584968) (lf 6241755205) (lf 1135037413527748780) (lf 138551351017536))) (node (node (lf 13355835527) (lf 7084346957107568115856) (lf 122610110881943) (lf 8389615675)) (node (lf 117108525670547) (lf 68723839311901) (lf 53332690034775) (lf 3309861)) (node (lf 106113677893777) (lf 6778691653) (lf 61029808136231) (lf 125353990062096)) (node (lf 1532079) (lf 6376005711) (lf 1144045712428351662) (lf 136354475212896))) (node (node (lf 42333143965709) (lf 32988906012708) (lf 136354476007636) (lf 68727664902236)) (node (lf 1269787) (lf 106115557073053) (lf 123710025195735) (lf 3309875)) (node (lf 99517413531813) (lf 5302181895) (lf 57731273498665) (lf 92369446043676)) (node (lf 12684992653) (lf 8781650092566125265038) (lf 679987) (lf 12684992653)))) (node (node (node (lf 2483200005) (lf 16040583343) (lf 6107586579) (lf 16712114389)) (node (lf 7674638247921714299016) (lf 4094124083) (lf 53332555767837) (lf 1148555360443547838)) (node (lf 103914654638235) (lf 140200686117051) (lf 123709890896033) (lf 3293521)) (node (lf 127005338443943) (lf 57179973910536) (lf 68726792233005) (lf 123157382692916))) (node (node (lf 2617319431) (lf 12953460911) (lf 8117540287063797563540) (lf 2023655)) (node (lf 7748434236364146507923) (lf 1548349) (lf 123709890928845) (lf 3326223)) (node (lf 279240770828025870) (lf 106115691421857) (lf 486445941139456036) (lf 3309935)) (node (lf 468400752277356552) (lf 3984911095072614285324) (lf 1648386740300070990) (lf 125358553464916))) (node (node (lf 1122313) (lf 3959840787) (lf 8191327264458147414166) (lf 13946306041455445753914)) (node (lf 117110136348821) (lf 68723570745373) (lf 69825498701911) (lf 3309863)) (node (lf 105563922071696) (lf 55531042021381) (lf 495453140528185382) (lf 1277980)) (node (lf 4094042157) (lf 5302181903) (lf 15906513073) (lf 138553766936676))) (node (node (lf 95118293082253) (lf 32988905898004) (lf 6376087635) (lf 68726725247036)) (node (lf 10404369013426366930962) (lf 139100905971885) (lf 140202833862863) (lf 3244351)) (node (lf 125906229469349) (lf 56630687948871) (lf 8121032805) (lf 125354795368476)) (node (lf 1433647) (lf 5436448785) (lf 2007267) (lf 1433647)))) (node (node (node (lf 10000343173) (lf 35737416622121) (lf 14698602707) (lf 16980549813)) (node (lf 1204243) (lf 8254906427) (lf 68725718556749) (lf 3162371)) (node (lf 8117414157133615939732) (lf 17114325179) (lf 1013431976446263456) (lf 3318163)) (node (lf 11745419399) (lf 1695949) (lf 15906676941) (lf 138550545711156))) (node (node (lf 4764917767) (lf 11879686313) (lf 9003002018649834291348) (lf 136905708437736)) (node (lf 46732801122323) (lf 33539064504349) (lf 123709890863261) (lf 3326229)) (node (lf 6509830173) (lf 106115624304816) (lf 9003074085041039229092) (lf 3219847)) (node (lf 1044931881915957384) (lf 14832738501) (lf 16040911055) (lf 139652204838996))) (node (node (lf 2751602697) (lf 12148170899) (lf 9076798001593970114710) (lf 17114816731)) (node (lf 954862087519248530) (lf 106115557187741) (lf 8523620447) (lf 3244331)) (node (lf 55528357437477) (lf 125907840311429) (lf 9076870068535266394310) (lf 1736788)) (node (lf 7315234853) (lf 14027448519) (lf 130857723101360) (lf 139653412798566))) (node (node (lf 918828891648401540) (lf 1098981675319574676) (lf 14832853147) (lf 1139548161054572732)) (node (lf 119857237680274) (lf 9298023808194401632412) (lf 1144037465621479630) (lf 3293509)) (node (lf 125906229436549) (lf 127008023044231) (lf 15638257893) (lf 139648446742556)) (node (lf 7449485359) (lf 123709085573265) (lf 2023651) (lf 7449485359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa423f2c3710885 0xa12144c2890c06 0xa3213dc27b0bf6 0x5d413d429184b6) (w 0x192c34647e781a6 0x1fae20684448fd3 0x1fb60f481eb0235 0x1fbe33785e70859)) (q (w 0xc5e18b831d03a1 0x1fa3f8c5e70d19 0x17d434047f38786 0x85414946818d0a) (w 0xbec0e883210d2a 0x151a342c68105ce 0x15822a0c5410bee 0xd9a2a3c6030c1a))) (q (q (w 0x10d421c859d005a 0x106c30e865b0cf6 0x48c15581028feb 0x17bc22247f7823a) (w 0x10fc2fc84368ff3 0x10fe32c867a886f 0x103421747fb8c3a 0x1ffe32586728ffb)) (q (w 0x115e22b860108b9 0x19ea21fc613087d 0x14942a8445d8bfa 0x200e32c867e9003) (w 0x191632385f30c89 0x1ea4323c59d0ff5 0x20163d187af0f62 0x1e4c3c886470f15)))) (q (q (q (w 0x1cfc38446478f0a 0x201e30f88028f0b 0x19fa404c6170c79 0x14e2405c65905ee) (w 0x184c320480d8bd6 0x20462f38688901f 0x196433e48138886 0x205e11d81d0902b)) (q (w 0x48240cc249068d 0x18b4321481b80fa 0x207e2ce8680903b 0x2086309861d0f75) (w 0xe74371871f0e1d 0x66414748238392 0x209e3168640904b 0x20a6068825f04fd))) (q (q (w 0xf5e1eb83db1025 0x9ea1edc249067d 0xbb433f481382de 0x1ab4372482b8c3e) (w 0x106421c46e58392 0x20be319828c905b 0x17b429c48318636 0xbe430f867e9067)) (q (w 0x20de32e81d0906b 0x10e241cc3030665 0x9fa41dc4c70c3a 0x78c0e8483d84b6) (w 0x21062d18680907f 0x18dc2b248438992 0x211e17c827e908b 0x742424c1950511))))) (q (q (q (q (w 0x12543b5484b863e 0x213e2c88680909b 0x1a32428c40d0861 0x183c14748538ca2) (w 0x196c24148558c02 0x216625e851890af 0x10c242dc633051d 0x1b8c0e4485d8bde)) (q (w 0x217e31386408dc7 0x19ea430c4c11069 0x1a1634288638bf6 0x452432c7f10889) (w 0x18e41474115893a 0x96c30f884690cf 0x127416a8672908f 0x21ae242867290d3))) (q (q (w 0x9c2436c6630c21 0x514285486f8bde 0xe743c2873090e3 0x6c2439c5b90f0b) (w 0xc34199487582b6 0x1a4a43cc14510ef 0x17c3a2487b8cb2 0x21fe39d86a490fb)) (q (w 0x742440c0070dbe 0xe3a172c2e505ee 0x21fc385488386d2 0xa0243fc39d000e) (w 0x135c221488584b6 0x22261a7842c910f 0x742445c0790129 0x14e2173c2e705f6)))) (q (q (q (w 0x1ab4355488d82c6 0x10b42f585348d57 0x223e13086108d5b 0x224621683490a79) (w 0x742449c1630361 0x196c308489584c2 0x2266062842e912f 0x186431f489b892e)) (q (w 0x58c2bd8538913b 0x228618a8340913f 0x1912451c3f90a19 0x18fc2fa8693089a) (w 0x229e309863e914b 0xd0a454c59f0a79 0xe92455c13b056e 0x17842ed83df0b4e))) (q (q (w 0x17840f385d8915b 0x185c231863c915f 0x176445785ae9163 0x191430b84689167) (w 0x19840e848b58c7e 0x22e61ef85e0916f 0x1a45dc5910cdd 0x10ba352c6a70d4a)) (q (w 0x185429e46a78bde 0x22fe1a78432917b 0x2306108820b067d 0x142a353c6a704e5) (w 0xd3c1c948c389be 0x231e15b8672918b 0x1ce2436c41f10d9 0xec433748c98dca)))))) (q (q (q (q (q (w 0x68444a828c9197 0x233e12d827c919b 0x722468c19703a1 0x5ec46748819102) (w 0x1b7e36f81c891a7 0x235621785e70cdd 0xe7246bc5e50a69 0xb740e8470b8e16)) (q (w 0xbd417181d085bb 0x23662f3867285c7 0x167429f48db885a 0x237e42e827291bb) (w 0x9fa470c02b04fd 0x16ac29f48e383d2 0x239e1a4843091cb 0x1a474c5e90d19))) (q (q (w 0x1ff234fc6a10d3e 0x125c28546a1892e 0x23b6071844891d7 0xad2477c4cd0a15) (w 0x196434a48f184c2 0x23d60f882fc91e7 0x81c2dc83071191 0x150a464c6890d1a)) (q (w 0x135c28548f786c2 0x23ee02a838091f3 0x19ca47ec0770131 0x240613888ff8bd2) (w 0x9da481c64b10d1 0x137c3f4490582c6 0x1e1c26b8792920f 0x107413186108f0f)))) (q (q (q (w 0x242e0cd87829213 0x9c2350c0c50d41 0xb24137490d818a 0x244609f850a921f) (w 0x21c2489c41908b1 0x137c438491589b2 0xb7617482dc922f 0xe0248cc4d90a15)) (q (w 0x17d4349891b87c6 0x1472452c63f114a 0x229248ec4850276 0x15742ad80550c52) (w 0xd2421b455b8eda 0x247e186868c914b 0x128c339492189d6 0x14da492c2d51247))) (q (q (w 0x24a613989278bda 0x176a495c4a30ff9 0x15421dec5e1077a 0x18fa496c4470bd6) (w 0x78c13e492f8b0e 0x24c60f3867d0c12 0x10ba499c2370689 0x3d441149358946)) (q (w 0x119c320493781e6 0x160c31f49398c2e 0x734191493b8c52 0x24076493d8396) (w 0x2384467493f8016 0x11524a0c25b11c3 0x206a4a1c41f09de 0x2034218481b897e))))) (q (q (q (q (w 0x3a40074945869e 0xc6c27a8696928f 0xbbc0e849498c72 0x90c0e842df85be) (w 0x248e32589229297 0x73412e818504f9 0x14c02a828e929b 0x16cc2da8822929f)) (q (w 0x254e2f5855492a3 0x15824aac5830c89 0xc6416f49578a52 0x22824acc345068e) (w 0x90c11b81d105be 0x8dc16e48a192b2 0xff4279851e92b7 0x16c41b4856692bb))) (q (q (w 0x258618187e892bf 0x9fa321c6150c85 0xc644a549638c12 0x252e1a08347062a) (w 0x25961a784a30859 0x11224b3c1a10515 0xc540e8496986e2 0x18cc18d828a92d7)) (q (w 0x244e230891292db 0x25be00f802104f5 0x19f24b8c5b10abd 0x13ac3f449738b3a) (w 0x25de1b8844692eb 0xa1412e820d107d 0x1a52142c34704fe 0x20fe31785670c0a)))) (q (q (q (w 0x1a4bcc5bd0d25 0x85c2ef46ab8d56 0x158a4bdc237068a 0x25f6294857f0c6a) (w 0xa3a4bfc05f072d 0xc6416e49818346 0x155a4c1c347068a 0xa9c191498586e2)) (q (w 0x212e190884a8647 0x261e311817f0501 0xa2a4c4c5b10d29 0xc8434a898b842a) (w 0xa3a4c6c6330cb2 0x84612d82910422 0x263e2fe865d03a2 0x259a4c8c5250aa5))) (q (q (w 0x18dc14849678c6e 0xa4410883229327 0x238e47182808647 0xa2a4cac3030511) (w 0x212c14849978606 0x266e29285549333 0x192c490499d86e2 0x96c191827e933f)) (q (w 0x266631989988647 0x268618d86330521 0x268e12d898d05c9 0x209a4d2c8b70d29) (w 0x13404949a78c32 0x14414549a9808e 0x26b625c84389357 0xb840e883191265))))))) (q (q (q (q (q (q (w 0xb840e8493385e2 0xda44b849af85e2 0x24d6062893492e3 0xc060e581cf0601) (w 0x157a4d8c6090d29 0x192c34549b38a52 0x1a5c2e288b6936b 0x256c4a549b78d36)) (q (w 0x18142a2495b9306 0xd024dcc67b1307 0x1a6a142c2ed050a 0x61234cc6990bfa) (w 0x1fca0f5c02703d6 0x1864467469b8052 0x26ee31682908fe7 0x2212458c62b1161))) (q (q (w 0x18b444e48858c32 0x202e30f880a937b 0x23da472c61b11c9 0x15b44ce48f78c42) (w 0x26e630d89b8933b 0x2332498c2f71261 0x139c1eb48cd8c6e 0x26fe24e891087af)) (q (w 0x1a342c6590d09 0x1a8c00346a98d52 0x1a8e36d81c8800f 0x72236dc6dd0391) (w 0x1bb412c41c98dc2 0x96637782588dbb 0xe72370c7070739 0x1c341ce46ed8e12)))) (q (q (q (w 0x1c1e387839c8ddf 0x149a1cec7110739 0x1c9c29347098e46 0x1c3e39285268e1b) (w 0x195a293c7210a4d 0x1d0432b47118e86 0x1b4639e86d08caf 0x1b82351c73d0d45)) (q (w 0x1cf429346e18e7a 0x1e39f80068a4f 0x1bb236dc73f0db5 0x1cec35d46ed8e7e) (w 0x1b2e39d86ca8d77 0x1bf236ac73b0da9 0x1cec38246fd8e76 0x1b7639d86dc8e0b))) (q (q (w 0x1b32384c73b0e11 0x1cd40e446cd8e6a 0x1bbe39a86ee8393 0x1bfa35ac71f0d69) (w 0x1c7c38b46ff8e3e 0x1aa638f86a88e2f 0x1ada383c71f0e0d 0x1bec36146b78df6)) (q (w 0x1b6637d86d88d87 0x1bd235fc6fb0d7d 0x1bec36346f58df6 0x1bae37d86ea8d8f) (w 0x24c237dc6191281 0x2334144471f8c3e 0x1c8e1d087f48e43 0x24a2342c6330d09))))) (q (q (q (q (w 0x58c29d472582c6 0x58c419826e8e4f 0xb1c164877c8e6b 0x95412988808e77) (w 0x66c31b85628e7b 0x197411f82fc8e7f 0x1674340867b0bc6 0x17623a0c5890c36)) (q (w 0xe923a1c59f0806 0x19fa3fac4f109ee 0xbfc13f483383e2 0xbfe304866111c6) (w 0xcba466c84b105d 0x24c61638929861a 0x176a4a0c3710f35 0x1a924e0c5850b7a))) (q (q (w 0x1114224841506e6 0x1bc1fb83b69387 0x1be2c984a5069a 0xede27484e30e0d) (w 0x1f621fbc1750501 0x17d417f49c58aee 0x21540cc800e85ff 0x27261fe8518938f)) (q (w 0x15dc3cc49cb89ee 0x273e2bb87d6939b 0x14a42de819b0ac1 0x25aa4e8c6330b12) (w 0xd1c1a082350482 0x25ae18c83448483 0x274e12089af046a 0xa3a4eac3490879)))) (q (q (q (w 0x16c434549a99352 0x974015827c93af 0x8340e8894d929a 0xa141a383410e3e) (w 0x14dc2f2866e850b 0x1044207887e8e3f 0x9ec0ad853893b3 0x10cc21680b90bd6)) (q (w 0x277642e827093b7 0x1a0433f81e7106d 0x185c231864083cf 0x63c44048378c56) (w 0x196434b49df831a 0xbb430f828493c3 0xac0f68184850b 0x19fc304827d04fe))) (q (q (w 0x253413f49e38d02 0x1344429494d84ba 0x2796269850a90a7 0x142a4f3c4870859) (w 0x27ae24389e989a2 0x27824f6c1930361 0x121442749ef8c62 0x27ce24389e493e3)) (q (w 0xe924fac4850a15 0x197433f49f789f2 0x27a624589e893f3 0x20a4fdc1e30309) (w 0xc3c34640838786 0x27fe37882d893fb 0x10f41e1802906cd 0xf0e31280d70246)))))) (q (q (q (q (q (w 0xb0c500c64f0ce5 0x2816318869c9407 0x1a2a503c0eb128d 0x1a3a504c1fb03fe) (w 0xa0a505c1fb03fe 0x1ca42cd4a0d84b6 0x1a8c3734a0f8dc2 0x6429d46e7845e)) (q (w 0x1c4e37087129423 0x26da509c1db0b35 0x285618d833f05d2 0x1ab250bc1d70ced) (w 0x280250cc59306aa 0x14bc2f84a1b857a 0x287e01f8554943b 0x28860ff81f91321))) (q (q (w 0x2762511c5250a6d 0x2896217843306aa 0x289e1e983d90aa1 0x28a630f82ed1079) (w 0x178250fc03d143d 0x149429a4a2b8b7a 0x28460b28a10945b 0x233a517c3f30e15)) (q (w 0xcfa518c61f05da 0xecc29d4a338636 0x182433f4a35875e 0x1b943974a378506) (w 0x1a3251dca131473 0x14d251ec3070ca6 0x187c51b4a3f8766 0x29062de8698946f)))) (q (q (q (w 0x10f2521c525143d 0xaec0884a458832 0x1ca43688192948f 0x29262c8867a8da3) (w 0x136c28683d10d11 0x2936183832e9497 0x19c250ec6671439 0xbc0074a4f91ae)) (q (w 0x294e336853a94a3 0xcba52ac5250be1 0x4da52bc2bd060a 0xa4a52cc1fb03fa) (w 0x16940c24a5b8342 0x28a4015868114bb 0x17c252fc2ed1462 0x5c0d94a61884e))) (q (q (w 0x285e0ed8a1694c7 0x1a72532c3f30a19 0xc241994a678b7a 0x29ae26687e894d3) (w 0x117a536c3030d19 0x14ea537c29300aa 0xeb43564a7182b6 0x1ccc2dc46ad8752)) (q (w 0x29d636a819294e7 0x21ea53bc6530d15 0x169440a4a798b86 0xa4a53dc61f05ee) (w 0x1fba53ec0e30312 0x230a53fc3a9075a 0x1cb42cc48c3893a 0x1ce42dc4a818e0e))))) (q (q (q (q (w 0x1a74143845e9507 0x2a1e2c885e2950b 0x19ca544c4950a15 0xaf45264a8b8c9a) (w 0x87c11286e2949b 0x17040d08560951b 0xbac06b883c951f 0x90c4db4a918c4a)) (q (w 0x2856319831b142a 0x1a72549c319067d 0x212c34b4a958c0a 0x2a6632c8a7b152f) (w 0xe4a54dc1890365 0x28f44114a9d8692 0x426084847a953f 0x1a3a550c40f0859))) (q (q (w 0xc5c4db4aa3861a 0x8dc18b89a4954b 0xefc1b349a58486 0x19f2553c4390876) (w 0x1bec0c24aa98cba 0x1592555c619119e 0x2a7421d4aad8b82 0x26ec3488610953b)) (q (w 0x160c225844f0a56 0x18ac30c89bd0c82 0x1344383444b84b6 0x103c4f3464189b6) (w 0x1064231843893cf 0x2ac61f2869c955f 0x142a559c1a5051d 0x8dc0e84ab5893a)))) (q (q (q (w 0x29ec18b42378486 0x2ae63048280956f 0x276e4ed82b711b5 0x2aee14181eb0235) (w 0x3a55ec2390131 0x192c3444abf81a2 0x22ce2e188b29583 0x1a52561c0790245)) (q (w 0x130c3fd4ac58b8a 0x19243394ac78b46 0x35c171827e9593 0x7ac30782829597) (w 0x2b36313863c83d7 0x19f44708a5d04f9 0x231a301c5fd0c06 0x88c53448c78c92))) (q (q (w 0x297616683348447 0xd9a534ca210665 0x13742864acf8782 0xd543f74ad187e6) (w 0xf342a84ad38b26 0x1cc42dd4ad587a2 0x29a61848a688e63 0xa2a4edc34f13b5)) (q (w 0x15dc4ed4ad7832a 0x2b6627c845493b7 0x179434e85b10aa5 0x158256dc6730c92) (w 0x189c343855f0ab6 0x2b7616486708ab7 0x15662ac83e50705 0x14c1f184530701)))))))) (q (q (q (q (q (q (q (w 0x2b86058810295bf 0x23aa571c7290b31 0x18cc4794ae58292 0x2ba6288867e95cf) (w 0x110a575c59d0cf5 0x18b44074aed899a 0x2bc630d8aea95df 0x2602499c9331295)) (q (w 0x16f44d2494b8c6e 0xadc43549818c5e 0x2bce2c88534934b 0x26bc19f85d31029) (w 0x1a022e9c8f30b8a 0xf8c1c14af58b4a 0x15c43c64af788b2 0xcf6177833c95f3))) (q (q (w 0x6244a9c9530fc9 0x25a418180e30512 0x2bee1b885710fd2 0x2bf62d0817b0a7d) (w 0x2bfe0a284d90a19 0xe72580c5290a7d 0x10f235fc3f30d7e 0x85c4c54a5194a2)) (q (w 0x2c0e20c845a9317 0xa2c582c1891339 0x18b44d589ba960f 0x2adc2e949ab84b6) (w 0x2ade02881a49377 0x189c584c615125d 0xf5e1eb83dc9617 0x18542ce845d125d)))) (q (q (q (w 0x1a5c4c588b687bb 0x14e222ec84b0d32 0x11844164b0d869e 0x2c3e10581a4905b) (w 0x2302588c4b90d01 0x5544e94b13856e 0x2c5617a88d293a7 0x2c5e24484cf0a15)) (q (w 0x2c661668a170669 0x2c6e2388477085d 0x2c7621a802d0871 0x102428e4b1f8c2e) (w 0x299e3178a669643 0x1fda4bcc62f12f1 0x13dc34c407b80f6 0x186c4b94b238b86))) (q (q (w 0x2c96179868092e7 0x2182593c2f30cfd 0x18744d64b298cb2 0x2cb61ff851e9657) (w 0x2cbe315846308b1 0x116e22d83e309fd 0x10ee21c83bf0875 0x1162598c22b0665)) (q (w 0xcca599c45500a6 0x118c5994b35828a 0x18f259bc62b0832 0xd9259cc6130c56) (w 0x119431e4b3b9086 0x100c2904b3d8c56 0x156e2de855a967f 0x2d062ce85a306cd))))) (q (q (q (q (w 0x14625a1c3f10a11 0x107421c4b4589ea 0x2aa62ce8aa8968f 0x215a5a4c20d0bbd) (w 0x197c241485789de 0x2ccc0074b4b89e2 0x2d3e303867a969b 0x2cca5a8c58d0c89)) (q (w 0x1e404e4b53883e 0x2d5e17c881e96ab 0x163a5acc15b0a81 0xe0c22a4b5b834e) (w 0x2d7e0a2832e96bb 0x25225b0c41f08b1 0x16842a04b638cb2 0x2d9e31c829296cb))) (q (q (w 0x2bae30d865915d5 0xa225b4c2050b75 0x12145244b6b94da 0xc6c1444a498a6a) (w 0x12e430e843496db 0x2dc625c87fa96df 0x13fa5b9c19b051d 0x4f449844ff8742)) (q (w 0x2dd62c386429263 0x1a0a5bbc583114d 0xee42ee4b79890a 0x96c311828096f7) (w 0x29e627b8a7896fb 0x1c5e1fd87170dad 0xcba5bec17716f9 0xff44594b7f8592)))) (q (q (q (w 0x1e408e48b3873e 0x8c440b4b81897e 0x170411985da902f 0x6fa5c1c68105ce) (w 0xa2a5c2c1970466 0x10342234b878c6e 0x2e2e317855e9713 0x2e361d984710739)) (q (w 0x1592447c637111d 0x20222b2c5bd0c5e 0xbc0c0480988ce 0x15541028190971f) (w 0x14a439f41918aa2 0x2fc06386aa9723 0x2e5624a88da9727 0x215e256841f10ad))) (q (q (w 0x742573c84b15cd 0x19fc33d81f1054e 0x9c00e81ba972f 0xac00f81ba803b) (w 0x1cf639e8270804f 0x2b66318841f15b1 0x14325ccc2d30ce5 0x15125cdc3f90286)) (q (w 0x16045c84b9d8b5a 0x2e7e38386569723 0x21925d0c1451511 0x25da432c4eb061a) (w 0x18644974ba3881a 0x11944d3492f8c5a 0x189406c83f6974b 0x2096075882487ef)))))) (q (q (q (q (q (w 0xb3c5d3c13d065d 0x2eae0a48ab49753 0x3b25d6c2b71251 0xa2c15a81990162) (w 0x255e0d08956975f 0x14da5d8c38b0aa9 0x2de42164bb38b22 0x2ed626f891096f3)) (q (w 0x20442224bb7892e 0x2ee62d188149023 0x23ca5ddc17b11c9 0x2efe2de8bbd8c5e) (w 0x1a625e0c3b1071d 0xd925e1c5b1099a 0x135c3444bc58782 0x12543fe4bc78c96))) (q (q (w 0x2f2e2cc86709793 0x1422556c1971559 0x4ec4774bcd870e 0x15841f2838091df) (w 0x53c1a14bcf8e7e 0x2f4e24a842e97a3 0x18fa427c2b7109d 0x181c21e4bd58c5a)) (q (w 0x229605c88a497af 0x26ba5ecc4c70cfd 0x19442f84bdb8b8a 0x255e31b895697bb) (w 0x19122adc5830ab5 0x12543394bdf88ca 0x20762c6881c97c3 0xd924f8c2b713e1)))) (q (q (q (w 0x16f45734be3805e 0x178a5f3c5a517cb 0x147a5f4c5a30806 0x11844d64beb8812) (w 0x20524d6c4190c3a 0x185c5574bed8c26 0x2cbe20c8b2e955f 0x26424cdc56b1335)) (q (w 0x15ac5214bef8ad6 0x2c563118b149487 0x2092554c61b1551 0x16145c248258c72) (w 0x2e060a88b80970b 0x1c8a556c5851559 0x196417f47238962 0x2fc62b58a2285ff))) (q (q (w 0x88a569c49f15a5 0x18cc54c42238282 0x2b2e3128aca9533 0x278a301c5f30c05) (w 0x18e454249e38c3e 0x1176319845c950b 0x1b25c1c5851705 0x382035c06b0012)) (q (w 0x2862036c0df0016 0xeac35640df893e 0x1ab624f8a7e81c3 0x28c24ddc61f1375) (w 0x124c1ce4a1982de 0x14944464a7f890e 0x2d5e2608b56911b 0x35c17c89631069))))) (q (q (q (q (w 0x2be24b1c61d098e 0x15ac4464af98afa 0x22244f8872697e7 0x2fd62bb89f18e6a) (w 0x9ca399c7330b75 0x1034444416982d2 0x169412285e297ef 0x2fee2c688a697f3)) (q (w 0x209a1e0c3c10d01 0x2f8a5fec61308ce 0x14f429f8bff877e 0x29fa1eec59d07ba) (w 0x2224600c4311726 0x30162c68bd49807 0x1542235c46b0a35 0x30262928c0786e2))) (q (q (w 0x110c1c7840b13a9 0x303631986109817 0xbdc3404c0f8cb2 0x36455f4c118b4a) (w 0x127c465842c957f 0x1a7c35c80c89827 0x305e0ea816c982b 0x1f221fbc25b07ed)) (q (w 0x1d1a60cc4df09b2 0x117a3a3c13f0286 0x147260dc63109ea 0x2dba60ec403097e) (w 0x139c4114c1f88c2 0xeac2854c2189c2 0xfcc4114c238a1a 0x1da42318760984b)))) (q (q (q (w 0x30a60718444984f 0x15525afc30d16bd 0x8a44114c2b86ea 0x30be31688a6985b) (w 0x21409c4c318ed6 0x18ec613875e9867 0x66c2c08560984f 0x1aa43674c358a52)) (q (w 0x1854602416b82d6 0x30e6313887a986f 0x203a61dc6131809 0x11cc5cf4c3d88ca) (w 0x2c32512c5f1144a 0xf3443f4b9f8a4a 0xfcc1b5838e987f 0x310e31989ba9883))) (q (q (w 0x108431c80e908b1 0xf061df83c0988b 0x19f4340865b0995 0x19f65ed88f28997) (w 0x2f6e0df80210379 0x48a431c60910c5 0x2112623c1f303e2 0x1c6425348d191a2)) (q (w 0x5c0b544a78dc2 0x110a0b5c26f04e2 0x1c32624c4e706d6 0x312e1b883731726) (w 0x31360e581cf05f9 0x1c2a627c0a11829 0x16e2628c4d5099e 0x65444a4c5383fe))))))) (q (q (q (q (q (q (w 0x240244ac289119a 0x1a7262ac4a3018a 0xb1c4864c579096 0x31661a5887e921b) (w 0x227a5b9c63716e5 0x1a9a44fc2730bda 0x18dc61a4c5b82c6 0x1260248380986b)) (q (w 0x6da62ec57f0ac1 0x38c4b44c5f82c6 0x1fa4272895098c3 0x2adc1464c638d16) (w 0x18bc34a4ab78516 0x319e325866e98cb 0x23b2541c6e51505 0x159c476c29306d2))) (q (q (w 0x2e3c29e4c698c6e 0xc341964c6b8a7e 0x307e20c8c1e98db 0x12e430e84191639) (w 0x116642a845898df 0x1aaa42ac26d0865 0x96c1454c7181ca 0x7740f0853698e7)) (q (w 0x31de103882298eb 0x47a63cc7f10fc9 0x277a63dc121004a 0x1f9263ec25304aa) (w 0x2ccc5ae4c7f881a 0x320e16688229903 0x254a642c34f1119 0x1234337495386e2)))) (q (q (q (w 0x26543f84c878c9a 0x18e422c499581c6 0x32260a0833488b3 0x2d7a645c64b0ce1) (w 0x1aa436b4c8d8592 0x32462448950991f 0x301a649c15b04ed 0x1f9264ac7e50bd6)) (q (w 0xd4c29c4c978bde 0x58c1374c9982ca 0x13e02783829937 0x60264ec34f0861) (w 0x12544ed4c9f8056 0x2bee26b8afa9943 0x1a22651c25304dd 0x2a82652c4db0b66))) (q (q (w 0x110a550c34f091a 0x329e1b8841309c2 0xfea654ca8d0669 0xd5c29c47138e26) (w 0xde44cd4cab82ca 0xc1c53b4cad831e 0x32be10286e494ef 0x32c632684710cdd)) (q (w 0x32ce32782c10ce1 0xe0265ac0110d49 0x124c2874cb780a6 0xc2c18386e29973) (w 0x32f62068c129977 0x2c9265fc3d50739 0x10242ef4cc18982 0x87c6118c249987))))) (q (q (q (q (w 0x51457f8853044a 0x1cd243cc30d10f2 0x17942a94cc5869e 0x33261e88822998f) (w 0x332e10082070aa5 0x23aa615c18f1855 0x114c2b34ccd827e 0x58c1a7889e999f)) (q (w 0x3346395859a913f 0x10ca669c589030d 0xd3c4064cd586a2 0x24342f7889a901b) (w 0x336606386a499af 0x336e19a82cb1975 0x110c66ec03f189d 0x6da66fc40d0fd6))) (q (q (w 0x10b2670c01102ca 0x2b0251fc355147e 0x139c2218ce387aa 0x1bbc38d84a899cb) (w 0x2a2e2468a8a99cf 0x19c2674caa10739 0x7e40c94ceb8b2a 0x372676c1b3036e)) (q (w 0xae5148a310056 0x6ca677c40d1939 0x1c642544cf18082 0x5b40e2825899e7) (w 0x1f645ab87d099eb 0x1ca43278bca96af 0x2f2e24686e11046 0x64a67bc64f0ce1)))) (q (q (q (w 0x305c0b681b50386 0x1b646764cf999da 0x33ee2a783d5073a 0x33ce3708bcb19e5) (w 0x2bc417c86590efd 0xa6409b4cfd903e 0x2a340428305065e 0x195c2f84299843e)) (q (w 0x1b4c3678cf88caf 0x1dfa67fc0070d52 0x6d25abc7e316ae 0x20f260bc1b3182e) (w 0x18cc3ef4d0185d6 0x26e2681c28f0c6e 0x336c1994d058b3a 0x1a3a66dca3d151a))) (q (q (w 0x7842cd4d078a9e 0x208a685c2771a13 0x33b2686cac107aa 0x1b6c1ec86d30aa2) (w 0x6cc0db81f91046 0x1a3c2398cbe9a1f 0x32fe3548cbb0d1a 0x2b043f482071a19)) (q (w 0x33ae1668cea9a1b 0x1db43ab8b290ed5 0xe72594c75b0ec6 0x202c4cc4c7198e2) (w 0xe924ccc7af0f62 0x1b5467c4d118b46 0x344e370870b0d92 0x34560d8854f0325)))))) (q (q (q (q (q (w 0x1c3436486d919f1 0x11cc68945278a4e 0x33fc05485270be2 0x1e8457587988a4f) (w 0xaf467946c98f3e 0x33da386c48d1046 0xdac43f479f857a 0xdac2934cf386a2)) (q (w 0xfc1d7840d06a2 0x10342218c7f0716 0x17f441545278fd6 0x96c4d0828f0fc6) (w 0x344c5b687a09a27 0x10bc293843096db 0x32fa293ccef081a 0x6344114cbf8d56))) (q (q (w 0x29d436f4d1386ee 0x345e14d85f094eb 0x1d6c3b58c430ed9 0x34660d185629887) (w 0x17f43248a6d0519 0xc5418c81d094db 0x29c268ec28d1a37 0x28de3408a370b22)) (q (w 0x30c24784a110fd 0x298e0088a6294e3 0x347e0088017036d 0x1b54676830d1a0d) (w 0x6cc10f82250dbe 0xfc00880171a3e 0x43408789289a0f 0x1d7451e8d07189e)))) (q (q (q (w 0x1034221803f0a4e 0x5c54d4d218fd6 0x96c66f885b0022 0x38c24289990946) (w 0x216a4ccc7b10fd6 0x1994594485b84b6 0x348e42d87e29537 0xddc2a68cab0e19)) (q (w 0x127c0c4825b1a06 0xdac38983969a07 0x2a6c6818d229a4b 0x6cc10f82250312) (w 0x337c00880171a3e 0x103422187eb01c6 0x340e1b58a709537 0x110c01f80a11536))) (q (q (w 0x34844cc87eb081a 0x20d43ab49998a4e 0x216c3b648358cb2 0x1b4c676485b81c6) (w 0x123467d8ac09537 0x6cc01f876b093e 0x149c66f8011002e 0x1fac206844304ca)) (q (w 0x266429380b91452 0x110c01f8d0304ca 0x149c20687eb0142 0x4f466d499984ca) (w 0x18dc1b887aa99b7 0x336c30f86870646 0x110c01f86a901c6 0x110c1c5842c99f7))))) (q (q (q (q (w 0x2e467d4d03881a 0x10b400c8c4f0142 0x1034221803f1332 0x33ee13285270fd6) (w 0x280c16b82070dbd 0x248e4918ac10fd2 0x1aa43528cdb0f5e 0x1fac2068443007e)) (q (w 0x10b400c8c4f19f6 0x99429380a11332 0x1fac2068443007e 0x348611086de99f7) (w 0x99429380b91451 0x248c3b54cfb99f6 0x348e1b88cec9247 0x110c01f86a51245))) (q (q (w 0x313c67d87eb081a 0x10b42218019007e 0x149c20687eb0142 0x9da491c99904ca) (w 0x23a24ccc15d058a 0x9cc13b81b7064e 0x1d9267dc0130036 0x1b7a693c2b7103e)) (q (w 0x9b416281b1040a 0x2a34186832d0d1e 0x31c05f86a50d52 0xebc67d8cbe9a53) (w 0x336a65fc4311332 0xfc6838c4f0d52 0x149c3ca8a3d0142 0x1fac20684431246)))) (q (q (q (w 0x5740eb827699b7 0x27f632989fc99f7 0x341e67d8a0b0dbd 0x1a341ea86510739) (w 0xe2c0db4d2b8d1e 0x34ac18886df02ba 0x6da683c9fd1a0e 0xebc6834d2d83b6)) (q (w 0x1aac352842f0862 0x1fac2068443007e 0x34be40f87a89a0f 0x87c19386e51a55) (w 0x19441ea8ce69a63 0x6d2699c68d0d1e 0x1b541c583710326 0x34c4699830b0dbe))) (q (q (w 0x34bc698ca3d121a 0x9c40b1815d056e 0xfc683825504e6 0x121433287eb0886) (w 0x10342178431075e 0x34d615b881e9a5f 0xd5c65f82770f52 0x1214697800302c2)) (q (w 0x110c01f842f0862 0x207a697c7eb081a 0x1ea436f81f705ce 0x34de260816302ba) (w 0x14ec39a81e105b5 0x9bc18888e89a73 0x34ee37982db0dbe 0x1d24204859d0bbd))))))))) (q (q (q (q (q (q (q (q (w 0x16c468a821d044e 0x34d413747498386 0x34ec3a486890bd2 0x27f469b8d390f52) (w 0x1034221803f0856 0x130437986650fd6 0x348a3a4c0c50ee2 0x1d2468189fd1a6e)) (q (w 0x1034221803f0ee2 0x34a23a4c0c50fd6 0x1a943a48d03947a 0xfc05f80070da6) (w 0x31c3f5840d0886 0x312c5ee47499a5e 0x10341a7834b19e6 0x340c3d34bdd817e))) (q (q (w 0xfc66d8d2f0e92 0x1d263f5840d0886 0x336e00c834f19fd 0x1c92491c9230eb5) (w 0x1d5a67fc1631a16 0x207c67982f3091e 0x1aac3978cff0eca 0x19943f58443007e)) (q (w 0x10bc21883af090a 0x349c13b4d03881a 0x394681816106ae 0x10bc24284310fd6) (w 0x10ac4444d03881a 0x207c3b281630a76 0x33042c884c105e6 0x103468180c50eae)))) (q (q (q (w 0x342e1c58d229a07 0x2fd268ac0070da6 0x340c3a44bf5869e 0x1eba3a4c7631246) (w 0x1fac221803f1a62 0x10342178431075e 0xb046864d0384e2 0x9541388d03091a)) (q (w 0x110c0b0815d1a0e 0x10342178431075e 0x12341698d0c9a07 0x9541298cbf0f5e) (w 0xfc681827304ee 0x10c41d787eb0886 0x1faa681c40d085e 0x123c16d4d0d81ca))) (q (q (w 0x33b42a78d131582 0x1b7c35186d50de2 0x6dc12981f919f6 0x4c13982770366) (w 0x1fac221803f02c2 0x10342178431075e 0x153c6868d068a9f 0x11ea681cd03064a)) (q (w 0x4cc1ea870b091a 0x192c3f48ac11826 0x31c05f86a50ed6 0x1034221803f1a06) (w 0x1d263a489230fd6 0x33b2491ca290eb5 0x6cc36f8d130daa 0xf34095850c9453))))) (q (q (q (q (w 0x1b643768d039a56 0x124c3f28ced0da6 0x6400b842d13ce 0xfc6668cdf0022) (w 0x149c3f5840d0886 0xa5434649e78e92 0x81434746538ca6 0x282c16d81b51976)) (q (w 0x1c1c41186f50716 0x1254249848714fe 0x954138836b0ca6 0x110c0b0815d1a0e) (w 0x103421784311136 0x32fc2a78d069137 0x10bc44d827304aa 0x1fac2068443007e))) (q (q (w 0x124c6818a7e8a9f 0x4ac1d48d2a9137 0x226c216850b0a12 0x110c01f854f1726) (w 0x1d244f387eb081a 0x1f4c5f386848257 0xd2468287d90eee 0x16f42948b8a8753)) (q (w 0xc24196454f8afe 0x94c13386df151a 0x33cc38784730be2 0x58c35286a906e2) (w 0xfc1d7840d02c2 0x279e01f8d148e93 0x1ad41cd84751865 0x8ac193832b1452)))) (q (q (q (w 0x6cc0db81f9151a 0x9dc12989e70026 0xebc4cc874904e6 0x20c43d7439b807e) (w 0x17c412883a90fc6 0x1c3c239848f091a 0x58c354837119e6 0x1214206815b02c2)) (q (w 0x345421843a9875e 0x1fac2068443007e 0x123c24682da8d6b 0x7e43518a290de2) (w 0x4c0d981b719f6 0x9cc13b82530d6a 0xebc071839b0752 0x110c01f842f0862))) (q (q (w 0x1b8216dc7eb081a 0xebc254871906d6 0xea6383870e8737 0x17c435ac36b06e2) (w 0xebc1cd866b0de3 0x1ad438386568e33 0x39416d465786d6 0xb6e09585270fd6)) (q (w 0x10342398c4b0be1 0x1c423a4c26b02c6 0x9bc2f882b908e6 0x279e68487349063) (w 0x1c2a5f3c6330525 0x348265fc49f091a 0x5346194227844e 0x328e1608ca299f7)))))) (q (q (q (q (q (w 0x71c14d8a550325 0xc1418486de94ab 0xdc41c58cda9a07 0x2db65b6875c99b7) (w 0xcb41d581ad072d 0x9b43a48d030952 0x2e4c38e80c502ba 0xc240c947498856)) (q (w 0x9a454681b1065a 0x1d244188d0584a6 0x312c1b88b93081a 0x1c36986a90d4a) (w 0x1d26050803f018e 0x16641968cf71519 0x341413748319a06 0xe741bb883102ba))) (q (q (w 0x1d241648a8b093e 0x2e4c39786a90d4a 0xfc06380070da6 0xb142cd47498142) (w 0x1c9c39a8a350592 0x1cbc215874902c6 0xcb23a4c03f1726 0x33cc6818655151a)) (q (w 0x574135826d0be2 0x1034625834b1a16 0x1c36986a90d4a 0x222401f80a1018e) (w 0x1d262068749085a 0xeac1cb805f19f5 0xa8c25481c7053e 0xa7e38e84730e22)))) (q (q (q (w 0xa8e10082030271 0x6c40fe81fb0271 0xc4c61948318546 0x11d407b48319062) (w 0x33b402f814d1062 0xa7c2f8825304d6 0xdac1b88c4b197e 0x1bdc5c9840d0886)) (q (w 0x1a9436286c10d66 0x31406380070da6 0x53409c429f8856 0x4e611381fd03f6) (w 0xa8c0a68129011d 0xfc050829e811f 0x1fac20684430e92 0x4e404781b48253))) (q (q (w 0x17c423c86550dbe 0x33cc0ae826b00e2 0xe1c625834b1a16 0x1ac4062840d0716) (w 0x1c36986a50d8a 0x10b4050803f018e 0x103422187490252 0xa5467d40718fd6)) (q (w 0x34e402f8475038e 0x32fc6768a350952 0xdc41a78889198a 0x1b14359840d06d6) (w 0x1d2403881630de6 0x1a94003871d0da6 0x4ac06280c71726 0x110c01f82db0142))))) (q (q (q (q (w 0x1c5a038c7eb081a 0xe5c676822b0756 0x337c00880171a3e 0xdc466d842d14e2) (w 0xb6c050840d06d6 0x1fac2068443007e 0x29c4216408f80e2 0x337c206836b19b6)) (q (w 0x1034221803f0142 0x1b640c941298fd6 0x4e61b58371073a 0x12145b6849f091a) (w 0x6cc216818903f2 0x4400c80171a3e 0x38c16d812b0252 0x1fac2068443007e))) (q (q (w 0x1c42038c08f00e2 0x19da047c4730536 0x193408441298762 0x426251840d1516) (w 0x1ea20fec38715fd 0x3002113c7af15d6 0xdac01f840d03fa 0xa6e5e6842c83fb)) (q (w 0x9c20fec40d03fa 0x33cc12a86571a2e 0x2e4c218840d0d6a 0x1034243849314fe) (w 0x110c01f829b06d6 0xa6a14fc40d0fd6 0x1034221829f092a 0x1b2214dc0710256)))) (q (q (q (w 0x5c0d9818910b6 0x4ac3f58cdf0022 0x1c424b8495090a 0x336a095c29b0a4e) (w 0x10b4221803f0142 0xa6c293840d0fd6 0x6466e412b8256 0x10343f5842d0886)) (q (w 0x1aac3978cfe8537 0x125414fc35704aa 0x10bc21882730926 0x279c39342a382c6) (w 0x2e4c39784930856 0x110c3f5803f0546 0x10340388889081a 0x125444442a38256))) (q (q (w 0x1c420682a305b7 0x1b4450942a38256 0x6cc29281f9007e 0x5c6708cab1422) (w 0x124c24b8cdf0022 0xa8c293812b00e2 0x222420684430fd6 0x30fa23ac40d0256)) (q (w 0xa6c28483570212 0x11d424a8ad3085a 0x1fac0508443007e 0x149c0958071081a) (w 0x333414d40718546 0xadc64989b88213 0x1d92095c59d103e 0x11d624282a395d6))))))) (q (q (q (q (q (q (w 0x2fc06380e718b1 0x33ca23cc4e309d2 0x111c293c34b06e6 0x2fc20684e308f2) (w 0x103423a842d08f3 0xe467844758ed6 0x2e4c32ac0e7088e 0x103427484e3073a)) (q (w 0x27c40b183550caf 0x1d92358c76b081a 0x12141a4876b0256 0x1ace206842f0862) (w 0x11d635984750ed9 0x11d2359c59d1649 0x28d414f447589d6 0x58c217843104e6))) (q (q (w 0x11d40b186550d62 0x278214fc40d00e2 0x111a23ac6330636 0x16c1ca46b181ce) (w 0x57416882768d6b 0x1b1612a86aa8d83 0x1c941398357171a 0x13a40b1842f0862)) (q (w 0x16f463246d1881a 0x1bde274839c8de7 0x822388c2550d56 0x31c2104c1ad0356) (w 0x9c438c844709d2 0x127c24a89350e22 0x10342188b1b085e 0x6d411083fa8e23)))) (q (q (q (w 0x16c38a818b072a 0x1c5e376882306e6 0x111c38ec0350729 0x20c61e98749879e) (w 0x19540ae82530e2e 0x1c643a4871690b7 0x57442d82710582 0x125449a87110caa)) (q (w 0x10c458d842f093e 0x28a46874711881a 0x17b412982d303f2 0x9cc13b81b3036e) (w 0x1c4400081610026 0x10bc2188b1b093e 0xec432b4711881a 0x9a42f4842b0cea))) (q (q (w 0x127c32b467584d6 0x9ac33a842d0e2f 0x166233ac711081a 0x216e33b87498762) (w 0x18bc29485bd18b9 0x18cc18d869693cf 0xa7c23c871093e3 0x2e4c37b4a1380e2)) (q (w 0xdcc02d83928def 0x127c10f8bca9453 0xcb40988334946b 0x13a451aca3514ff) (w 0x7ec0a6813696db 0x193c41180f70442 0xec0da87090be2 0x111c01c804106f2))))) (q (q (q (q (w 0xe7436386c301ce 0x11c424a840d197e 0x1bdc5b684e9093e 0x127c38b815d04da) (w 0x19d4509842d08e2 0x24d40388711017e 0x1b4201dc40d053e 0x58c06f86550cae)) (q (w 0xa7c038840d0076 0x1062748cbe8077 0x111c4bb838b19f1 0xa7e35580a901ef) (w 0x1d8a32bcc430eb9 0x13ac32b446b88d6 0x12a4088813d0ceb 0xa5c26c86ef0e36))) (q (q (w 0xc00a82590542 0xe7436786d7053e 0x10c41d78b1b0e0e 0xe274840d085e) (w 0x1ad2088c6cf19e9 0x44438383d3079e 0xc00280010caa 0x10bc2188b1b075e)) (q (w 0xe01d8071081a 0x3c607880e50155 0x8945468937148d 0x33b40d981b7031a) (w 0x1aac00d8013002a 0x339c36b813d01e2 0x13a41d78707073a 0x10c40388b1b0006)))) (q (q (q (w 0x1ac2001c40d085e 0xf4223401586e6 0xdcc01ec05b182e 0x441887070d9e) (w 0x3c4001867481e3 0x10c458d842f075e 0x136420680710076 0x1214364400380e2)) (q (w 0x2f45148a708223 0x2d5a12cc42b19ce 0x128412c42978546 0x13a42388485052e) (w 0x3c443f41118222 0x3da12cc4e309d2 0x3c405086cf0dae 0x138c00c8259076e))) (q (q (w 0x10b420680f78696 0x446206876b0222 0x44214bc0bd14e1 0xc01d807109d6) (w 0x21ea001c07109b2 0x14f2088c62f0b96 0x43419742a18afe 0x14a4150410f821e)) (q (w 0xa8e26c80708543 0x1b8436683d30079 0x406486b90d7a 0xec07b403d800a) (w 0x128c07bc42d00e2 0x34043ab44a9881a 0x1d6c3b2875d0c46 0xc05c803b0952)))))) (q (q (q (q (q (w 0x96c58a845c8ceb 0x1d6c3b2876d0eae 0x1c4266803b1256 0x1c427580030cea) (w 0x1ac60738c4e8ceb 0x29fa07bc40d01ed 0x1c3a35aca35044a 0x5b42f881b10a9a)) (q (w 0xaf4166866b151a 0x32fc38386cb0d6a 0x313c052844707a6 0x19d401d840d182a) (w 0x5b624f807108e2 0x87c11284e90e19 0xf40b68d1f0a9b 0x103407b8471093e))) (q (q (w 0xa8c33a803b00e2 0x1c64223403d8952 0x1b3c36b80e5053e 0x13a41db8259073a) (w 0x13a435a40f181e2 0x2c6c218803b01e2 0x127c4958bc900e2 0x19d4206803d085e)) (q (w 0x4c2a681b681e3 0x10c44958bc90036 0x19d401e842f093e 0xc078840d00e2) (w 0x344c51081b08007 0x3c65fb8002807b 0x6c41018201026d 0x8bc4f640f794b2)))) (q (q (q (w 0x33b402f814d01ee 0x28c2f88a1d0a4a 0x1bac0648005014a 0x1ac435d86d50d8e) (w 0x199c238870b073a 0x1b5a07bc4e90b2a 0x32ac2928ced076e 0x3dc0008011002e)) (q (w 0x127c038840d149e 0xec00184950946 0x4da07bc0f10856 0x4da042c14d010a) (w 0x17c0da808b011a 0xa5452a808512fe 0x1bd436382d9038e 0xf4c67486b70db2))) (q (q (w 0x1405080a3088e 0x17b424f8071081a 0x19b429d815f0a6a 0x3c424a84a30856) (w 0x1b82042c0030076 0x21406486b909d2 0x11c407b866d1422 0xc251849f00e2)) (q (w 0x26d2042c0f10076 0x33b2045c2050402 0x4400b8cab0a4a 0x1b8a046c0c90002) (w 0x16542f88257007a 0xf629285370cce 0x327207bc6a313fd 0x216001840d010a))))) (q (q (q (q (w 0x4de001840d05b5 0xa0a6c98b18ad 0x287429a416d869e 0x4e201ec525007a) (w 0x4e60d8832d0402 0xa6454681310549 0x199c336805f0272 0x1b54383853b19da)) (q (w 0xf4c1ce86b70e16 0x16dc104413188e2 0x88c199812f1a4a 0xaf44118a8d0612) (w 0x4c40af8a1d149e 0xf4c3838737007a 0x28405280a3088e 0x232002c471000a))) (q (q (w 0x1402086bb0daa 0xec206816d0862 0x3c409b800301be 0x1c42758071010a) (w 0xe001840d12ca 0x10c2002c4a30ced 0x18cc54b403d852e 0x1db43b586591016)) (q (w 0xc1454640418eb6 0x3c42428040810b 0xec03884cd0006 0x1d64001c07109d6) (w 0x1c62d885e08077 0x23617581531031 0xc5a051c15517d5 0x9241a2834705de)))) (q (q (q (w 0x3c618d834481bf 0x4be2c4817316c9 0x4c6319884b136d 0xb844d7881712d5) (w 0x268c41e41379032 0x9845d741398c3e 0x57e319889503a2 0x19da0b6ca1f0321)) (q (w 0x17a413741c78592 0xae416286e28407 0x2df444487648413 0x10343fe80b90076) (w 0x1ff423c875a845f 0x8be117840d085a 0x14cc12bc2030ce5 0xa5e25e83a484b3))) (q (q (w 0x27842e585c9172e 0xa6632c862f10f6 0xa7e4008b691335 0xa8e2c4859d0a81) (w 0x1d6a16cc5250a71 0x2bd216dc757018a 0x1d8a1dbc84b05ce 0x5340af447989b2)) (q (w 0x9ec2fa816f1096 0x536319825b107a 0x6ea254c84b15ad 0x114425816f047e) (w 0x12a417145338516 0x18cc12d814d05ea 0x3b40cc8532829b 0x664147825b0c66)))))))) (q (q (q (q (q (q (q (w 0x53406680d3001e 0x96c31984cd0076 0x8bc25187570882 0x212c1718812829b) (w 0x5043a245338642 0x13340a680408a9b 0x1063ad822f090a 0x7420a6c4950ec5)) (q (w 0x28922dbc233047e 0x1a9412a82710572 0x19ae21883570a4a 0x1d5c3ae815301bd) (w 0x1d141848c2c81bf 0x54452b832f066a 0x127c164846b0276 0x133431d84410846))) (q (q (w 0x140c1178471090a 0xec06f875709d2 0xeda235c04108f2 0x11ac3b589e10642) (w 0x121426687570c66 0x11d43ae43b7845e 0xde4400446b8ed6 0x25e43b287670cd6)) (q (w 0x196443d85b115d6 0x1dac235870b0c66 0x31425184a109d2 0x1214266840d076e) (w 0x106020822f08e2 0x8be3118177119d 0xde60a982f31031 0x1faa020c0410ed9)))) (q (q (q (w 0x4245e443b781c6 0x1daa084c8710cae 0x125424b875b106a 0x4260208109090a) (w 0xc6c44a823b0679 0x1fac16d813b01c6 0x99401d8bc91512 0x8c411d815e867b)) (q (w 0x22520afc31b067e 0x19640af82f1076e 0xcf4220876b0636 0x104084803b0eba) (w 0x10340fe84428477 0x104084823b0fd6 0x92433e833e8213 0x1a4a0fec6330636))) (q (q (w 0xfa427e423b87ca 0x225219ec9e111e6 0x169434243b79096 0x14c404785f088d7) (w 0x9cc13881690d56 0x7a4340408f8862 0x37e06f876288f3 0x1d6c07189a10eb9)) (q (w 0x1ff2250c0410fd6 0x4e43b5429b8536 0xcc209cc7fd0172 0x1d943b3813d1442) (w 0xa6c18186df059e 0x2df41488b7303a6 0x286c319825b076e 0x1a9405c803b0942))))) (q (q (q (q (w 0x640508443007e 0x38c3fe840d085a 0x4e609c80410fd6 0x1d5c06680d3001d) (w 0x6643ab8533019b 0x18cc12d8291051e 0x1fac071803b0946 0xedc405876a8537)) (q (w 0xec3f580e30536 0x1d6c0208139090a 0xa6e326847a8273 0xf2198c21d1071) (w 0x123c206836b0a4e 0x1f345c887ca807b 0x12860848762891f 0x9c421882550a4d))) (q (q (w 0x37a274ca8b081a 0xec2068109126a 0xbc40af40df8272 0xedc3ae876b0cb2) (w 0x1fac06f80e30882 0x32fa06fc03b0082 0x149c216410986d6 0x4241648a8b081a)) (q (w 0x13a405080c70d4a 0x3442084c03f0592 0x11aa1dbc4f709e2 0xedc4f044e98982) (w 0x130434284e91096 0x99416d876b0c66 0x110c08480e30942 0x37c02087eb081a)))) (q (q (q (w 0x154c3b344a18272 0xa4c2d881890336 0x944319884b15ce 0x200a235c46b0bda) (w 0x23c15b87650c36 0x1dac217848504e2 0x11ac01e8756811f 0xec3b580e5011e)) (q (w 0x110c084803f01c6 0x10bc24280410fd6 0x4e406f840d0942 0xcbc1148d02811f) (w 0x88c1048141066a 0x16f411f85da81bf 0x161439f41098b0a 0x1f7c09ccb730c1a))) (q (q (w 0xc3c9836906e2 0x1fac071840d0886 0x2dca020c08f0082 0x13ac020408f84b6) (w 0x1d74491876a8413 0x11ae306828a8453 0x6fa250c0e50a4d 0x3162274c1bb19a6)) (q (w 0x4ec494435186a2 0x16e610385b88a63 0x1bc232bc3ab072d 0x19ae206864b091a) (w 0x38c1b8808f0ecd 0xec20684430fd6 0x149451f46758412 0x19d633a875a8d0b)))))) (q (q (q (q (q (w 0xcb2358c1df04dd 0x147235ac68b18a6 0x282419646b787fa 0x149c12a866a8d77) (w 0x1a9465f4527869e 0x10c421680bf018e 0x32f424685268cd7 0x2b041ea866b0c96)) (q (w 0x149e2068443007e 0x194c05f80c71101 0x149c3ff842f1732 0x110c560803f040e) (w 0x103432587e90fd6 0x149e10486750082 0x37c69580610cad 0xde43ee4061861a))) (q (q (w 0x37e0cd87790f56 0xde435780610eb9 0x1c35486a50d56 0x31c16d803f0ed6) (w 0x1fac2188443017e 0x9940208003081a 0xe29382090cea 0x31c01f86ab1135)) (q (w 0x1fac2188443017e 0x82433a8041081a 0x184001876280c3 0x24c41868d328007) (w 0x10342218503075e 0x37c3288b6a80c3 0xf206fc5030736 0x38c1b880df01ca)))) (q (q (q (w 0x1fac2218061007e 0x82433a8041081a 0x1d5a01ec0030a4e 0x6f2030c76b06f2) (w 0x128206fcbdb030e 0xd3c1b8848f090e 0x110c1b4803d0006 0xe10487eb081a)) (q (w 0x11ea01ec1ed03a1 0xd4469585e90266 0x10b41a58c4917ba 0x110c01f8b93017e) (w 0x1043f5840d085e 0xec33a80030412 0xee1d5838e8007 0xb7a01fc1531141))) (q (q (w 0x10640c89590462 0x2e5a099c94f0ac5 0xc3b441878642 0x238c68e83228413) (w 0x54c020423184b6 0x3de0f080f68083 0x13ac3f24379840e 0xeae24a88f88737)) (q (w 0x6fa247c6491241 0x13643f244a18092 0x195e0b988e48a4f 0x177a335c5c10ac1) (w 0x19e411986758b8e 0x162429f46af85ca 0xb45e246bd8b3a 0x1db2361c5430a7e))))) (q (q (q (q (w 0x12fc1d246c79616 0x10b2365c4af0d93 0x54459046cd9492 0x1b4610b82e68d9f) (w 0xa5a357c3fd0d5d 0x9ac29c4297895a 0x1282375c5f10862 0x9842a383e50b6e)) (q (w 0x4e60cd8b730272 0x110a250c30b0d75 0x16c442245b786d2 0x1bbe00d89dc8d77) (w 0x1bc62f985ff0a85 0x1bd61c980370aa9 0x1bde24f848d1045 0x16622c5c58b0c85))) (q (q (w 0xf9402446439472 0x1c364cf875c8e13 0x1aea387c4a30ead 0x13ac2db46bb86d2) (w 0x1c5e1f8838e8e23 0x1a0438cc5a503a1 0x130417388028e37 0x2bc430286bc8e7f)) (q (w 0x22643bd47eb8c36 0x742405c4850982 0x100c1d248138cd6 0x196c418c3fd1033) (w 0xcfa41acaf10e82 0x20e612485a51a36 0x1a020afc65902bd 0xfe41ca48719072)))) (q (q (q (w 0x1bac32486cc90ff 0x61e0c389e08d9b 0x2e5a375c2e70cfd 0x278414c8111095a) (w 0xd3c36641118cb2 0x8340f342998a4a 0x1a042c887268d9b 0x225630289729103)) (q (w 0x184c31f85830ecd 0x2c243b248998c5a 0x1d643168899190a 0x160c2c387d29133) (w 0x226661d88989137 0x196434a83e913c1 0x17f44b986029143 0xa1428a89e28c07))) (q (q (w 0x11a458488f985da 0xbb43018441101e 0x226461d84230eb6 0x2b414746038eba) (w 0x2ada44cc1a5101f 0x174a460c28b1182 0x213c39245d38636 0x169418b492b84ee)) (q (w 0x180c2b488a6926b 0x229e32d867e8c07 0x24de128899711d1 0xf724b5c5a51095) (w 0x18b430143dd8c26 0xd9417883c08c07 0x14f429f802f171e 0x14a430d859d0afe))))))) (q (q (q (q (q (q (w 0x826301820892ff 0x176a4c5c6030ed1 0x26042de8bbf126a 0x265e1e08364926b) (w 0x15e43e549ed82fe 0x186c46e49ff8f12 0x28462e58bbc91bb 0x27b2509c5790ec9)) (q (w 0x25fc29f853d05da 0x1e2c30d85290b3a 0x14f24f6c56915f2 0x1af42ce8179132e) (w 0x108c3b2861b0a52 0x15dc4f687670ad2 0x1d924cbc4230afa 0x26bc2e085db0b3a))) (q (q (w 0x27b44cb87670492 0x15a4211857d0aee 0x239a104c98b0412 0xeec2f148e78172) (w 0x186c2ce881f0996 0x12143028890932f 0x186c2ce881f12e6 0x15d62ba8c849123)) (q (w 0x8244c585710005 0x262e32e88f08413 0x66c50c8d1b170d 0xc5c50849ed84b6) (w 0x346a508c9af05e2 0x18245364a1f9432 0x19e02280669443 0x4aa06fc19501bd)))) (q (q (q (w 0x2aa411b4a25890a 0x28e6319867c946b 0x196c51fc5bf0749 0x78c1e089730bb6) (w 0x14fc635853d03d2 0x1eac30d859d0a52 0x69c2bc85730f52 0x2e0c3a04a478ad2)) (q (w 0x5e41b283b9077e 0x186c29486bd0a7a 0x15c43d487ab0b3a 0x291c3c185690aee) (w 0x108c30187ad0006 0x169408443bf8412 0x1d0624287fc8213 0x1eb43fec5770005))) (q (q (w 0x1eaa524c2090c06 0x5dc29f85290ae2 0x1ea42ce857d0f06 0x1eb400185691492) (w 0xefc30f86030412 0x20542d28ae68413 0x1974547871a877f 0x2d7a301c67f0c0a)) (q (w 0x3e4241471b856e 0x176a241c5f90bea 0x17445734a498416 0x171457345d18b4a) (w 0x295617382fb149f 0x2922511c56f1445 0x31413b4a49842a 0x31ac0f4853e94b3))))) (q (q (q (q (w 0x186c2fe85ff12e6 0x29b658485870b3a 0x29c663581e30a7d 0x25422e8c5d117d9) (w 0x29fe3468689060e 0xe4a544caf30bb5 0xa643b34a9790fa 0x10342bd8c2f0b06)) (q (w 0x2a3c0e84ab78c26 0x2c56302865d15e7 0x211255bcab70ec9 0xb9c0d085c10e22) (w 0xadc2bd8cc48e23 0x2ade55b875a9637 0x22f429f83c117c5 0x167430989730c0a))) (q (q (w 0x29b455b48bd8b0e 0x160c14c878c956f 0x184c2068bd50ad2 0x29b43c542998f02) (w 0x300a14ccab70532 0x15ec2068c411452 0x2c6c440478b869e 0x1f3c260834f0af6)) (q (w 0x3274062877b0f16 0x2cec4cb478b881a 0x14fc53881e9005e 0x15fc2948c6b0a7a) (w 0x149a440c59d0c36 0x22043ed87cf081a 0x1e3c211878b0faa 0x207a293c2990f3a)))) (q (q (q (w 0x1e2c3ea840d1016 0x15fc1cd87da9017 0x2bc43f0860518d6 0x103426082fb15d6) (w 0x1e2c3ea859d0c36 0x1e743c785271016 0x15fc58042fb8532 0x26e41a489dc9103)) (q (w 0x2bc432e82fd03d2 0x167410483250e82 0x202c15b878b0faa 0xbec3ce877b018a) (w 0xa6614c878f0a4e 0x19ea17dc5cb15cd 0x31aa264c5a90992 0x64a293c67b0c0a))) (q (q (w 0xa9c17e4741991e 0x16ac23c88e48f17 0x1e3e2e5895688f3 0x6d23cec15d04dd) (w 0xa404147d580b6 0x20e3158c3c8053 0x2232405c46118dd 0x186c35e488d8ade)) (q (w 0x239631b8a8e8d7b 0x28ea264c61b0991 0x18cc62b495783b6 0xf762c383dc932f) (w 0x44209cc5850271 0x15b460441118c5e 0x28ee16a8c549453 0xf72536c62916ed)))))) (q (q (q (q (q (w 0x278a1eecb090bfe 0x2262538c2f90982 0x2aac06e81cb001a 0x96c31686fb04fe) (w 0x108c2348aee8df7 0x327444d44698882 0x8441724899937a 0x1bec44c897701c6)) (q (w 0x18b453683dd14e2 0x11a4309840d0846 0x1c621eecc3b0532 0x11a633f86810cba) (w 0xf743b4471985ce 0x17f4304829287bb 0x4e41f28cb69133 0xb9244dcc351722))) (q (q (w 0x100c1e085d90b82 0x220429e817f06ca 0x167430f857f0a52 0x20544a6803c951f) (w 0x96c4c689a304fa 0x25c4347403d8c3e 0x26360a48756929b 0x612555cb0b0079)) (q (w 0x221411888e3127e 0x2e4220862d04b6 0xf7614c861307ba 0x2aac1ee892f0531) (w 0x1da461d87690532 0xf7650987588533 0x1f7a442ca7b17c9 0x1e4a497c7930ae6)))) (q (q (q (w 0x186c5bc4a138afa 0x16dc5c54aab8b3a 0x2fe43a745b7899a 0xa641ee8002956f) (w 0xb9458a8aaa9603 0x186c29e83491776 0x14a447286370b3a 0x2cee2fe866a9637)) (q (w 0x14a444081e918d5 0x186c2b48af916af 0x2c6c57c4b658b3a 0x1034580889116ca) (w 0x224614c80030ad2 0xc34275894d0885 0x2c064e28002929b 0x4265df81091095))) (q (q (w 0x19642de85b712f1 0xc2b4840d1602 0xe2421645b78532 0xda45568b97090a) (w 0x2efc4bc84cd0886 0x17fc30285f71602 0x2244001840d0b6e 0x15ac3ef45b78532)) (q (w 0x1ff414c4aad8fb2 0x2c042b887d29603 0x2c6e14c80031603 0xc0c34745b78b6e) (w 0x211430685b10526 0x11141b480e30ac6 0x2d9626b8637110e 0x111430680e316e5))))) (q (q (q (q (w 0x15a420684eb129a 0x16dc44880030c6e 0x4e25b4c2990412 0x2da4580413981c6) (w 0x1dfa580c2990006 0x1f4455586a105ce 0x18dc4e888e5162a 0xd244488657081a)) (q (w 0x186c2ce85290a7a 0x195e14c80030ad2 0x22044f381b91381 0x1e820dcc59d0c36) (w 0x224458081b90cae 0x103431b894c8373 0x8240dc80030ad2 0x6e614c8b010a52))) (q (q (w 0x195e2ce84c11705 0x195c41a84bd06c9 0x220429e81790372 0xc2b484230a52) (w 0x224414c8209064a 0x6e6580859d0c36 0x2452104c5710fbd 0x15c43b34657890a)) (q (w 0xa6441ac0030d43 0x15c43cd41b98372 0x1d942b58766929b 0x1d5c06688469383) (w 0x15a42068b649557 0x22440cd82990006 0x2dae2bb87ca96d3 0xa642db800316d2)))) (q (q (q (w 0x2b410842999636 0xbe4172802d01ba 0xa8c2ff822f16fa 0x108c14c81770d7a) (w 0x742016c1b91122 0x37630f82e513f2 0x17045c2804911a1 0x1abc1d24049839e)) (q (w 0x12b425e860512e6 0x2c040bb87eb0d7a 0xb644881b9005a 0x6e630285f70cfd) (w 0x14c20e7c2c716bd 0x58c4954299856e 0xde01b81928547 0x15fc2ce8b57103d))) (q (q (w 0x12c426183a485f3 0x33c20e883a8a63 0x135c23a876c883b 0xbcc1204475899a) (w 0x4fc0a187570e8a 0x131c59245b78276 0x1af650888028d5f 0x1da23f5c5c10bc1)) (q (w 0x8d40f3489194da 0x135c51041e78686 0x196441987fa91a3 0xae454648338c3a) (w 0x27e612882929257 0x9dc44081630ec9 0x169434182b703d2 0x87c1e88a9e83d3)))))))))) (q (q (q (q (q (w 0xc0c19988530d1e 0x308c24281e90e42 0x135c468850b0a1a 0xb43af861d0eda) (w 0x20ca0f4c75d1332 0x25e442584cd13ea 0x1d5a341c659177e 0x1a0c3af472197b2)) (q (w 0x1d640f488d1805a 0x31da0f4c75d028a 0x204420987f107aa 0x28f461184450892) (w 0x23443b64a2189ae 0x7a407181451442 0x1d643ad875d1332 0x1d941ee872483d3))) (q (q (w 0x1d64340881f0b22 0x346c0d089f891a3 0xadc17889af04e2 0x121446849998c6e) (w 0x7a44cc84750a16 0x4fc3ab49f98eb6 0x2c0646884c71443 0x27e4016875f1332)) (q (w 0x22440f4875b01c6 0x1fc43298c769333 0xf3435e876d1022 0x142c611850d090a) (w 0x104c016875f0c3a 0x2c043af49f9888a 0x57415b89f9005a 0x11243fc827304e2)))) (q (q (q (w 0x1d640f484751332 0x33b20f4c8910eb6 0x1b341a3499982c2 0xbe43b243418682) (w 0x23421a3c27702c6 0x1b36016875f0972 0x1d7c25c861d068d 0x1d6c0f48763005a)) (q (w 0xadc36643478eb2 0x7a43b1875b068e 0x8340e841e99122 0x66c31b8bce868f) (w 0xbc406f89ae8d9b 0x18dc30182491136 0x135c4fa40df8972 0x23464ab85369123))) (q (q (w 0x16c4422854711d9 0x179c3f886890606 0x23b631b84d716ca 0xbea4fac605172d) (w 0x1cfe25c873f1066 0xaee15d82cb0dc5 0x1384209865108f5 0xafc16886e28597)) (q (w 0xee61dc8366857f 0x14e20afca1102bd 0x4f43ab45398026 0x18743b6873f13f3) (w 0x2c840a387449423 0x1fe438884cd0eae 0x180c15b82710bde 0x18dc09d8a110b0a))))) (q (q (w 0xb43af84b90c3a 0x16145d68602828f 0x1d7c25c861d0c6e 0x7a43ad8147005a) (w 0x1c46084876c828f 0x51e3ae81e9028e 0xadc13885e91241 0x7a431b85850c06)) (q (w 0x1d7c25c875b0c3a 0x9841494603805a 0x1cfc41982fd1096 0x38c301876d1006) (w 0x66c31b84b9028e 0xb43af861d03d2 0x1478eba 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66527433515093),(2,563009332753956893),(3,216055242866692),(10,5839142919),(14,792726454290980997),(19,792726454291046533),(20,108313439338637),(21,9335007370533055725714),(22,16979255381),(27,1324114368627269641),(29,468425493705179204),(30,1148557008502694056),(31,15101075613),(32,123708011520157),(36,70126220897294127646212265),(39,126457663250575),(48,1013416030372855836),(51,83022792695940),(53,11275468937),(54,116560313417877),(55,563005483926134801),(56,127557308907631),(61,544759511306622050728527675525),(65,139104932864215),(66,1819489987813842985),(69,69827377356839),(70,1013416031178530973),(71,127005741097110),(81,1013431976446140561),(102,99515802632220),(110,1139531664151920812),(111,42041784849115257484664254399209963689),(112,468429892288651341),(120,140200685994144),(123,32945590042491546430193692),(132,140204712976553),(135,418870503634346005),(136,9408979022453518639326),(138,37782510801541033137176588),(148,563000536124137532),(149,9335083946571133788180),(151,125907236135081),(152,17114579116),(153,74357498236005666159640711),(155,139101174309024),(156,127007955689495),(163,76473081499802830467948564),(166,123153691680853),(175,9408979015305551945897),(180,454892702778163205),(181,247606143699950350403966746630),(182,88859885128367218314510359),(195,77078356178969070069858524),(200,88859885128367218314510342),(220,139103456428220),(227,563009333223759925),(228,220455974060076),(231,572010483352510493),(243,626471412470835603105121566865),(244,9335092931778277203988),(245,604183655728356383366185123981),(254,140204712665257),(257,67623992074276),(260,1144040757646008425),(264,135252078354582),(273,4362461201),(275,9408830375071331418176),(276,81372182478900),(279,125906699329705),(280,9372054009105351884948),(283,12953534641),(285,9408965512753544028359),(288,106115489857681),(299,563000534983155748),(300,37782953708079374922121269),(317,103366241058964),(322,9335079428127093751968),(324,12752044182),(328,135252682383510),(331,139103322218702),(332,103914654392385),(333,4612109407376003186714),(335,906210194384796718875747663942),(336,1099008066954502340),(337,76472675126447617643716628),(349,1819489987679600669),(351,1819487788119474205),(357,572007736318550042),(364,468430992873914404),(365,98966516178965),(366,106115557138606),(367,106115557081245),(369,103915996954781),(370,139100905971886),(371,139100905914525),(380,76473561142190688330743976),(381,1148557008703971500),(383,9408969986663605567636),(384,1135011022027219100),(395,140200686117036),(401,76775866442597092035838100),(408,105015239254048),(414,77078356160942575187574974),(416,9335151500565344125088),(419,105015844151468),(424,3320796782121629925382),(444,274855634311405921422960656412),(461,69825901289554),(462,224306412503116),(468,3763586205431351590988),(469,4686035998007800537120),(475,1148557009107034335),(476,125358352932996),(478,130857454641328),(479,1148557009576902844),(480,139101979844796),(481,564567156693471044646867304605),(491,38387453479846891496267846),(493,106115624304809),(494,125355600846953),(507,117110136447109),(526,1139529467276009619),(539,990910679573102740),(541,9002984002601856114836),(543,1148557009912430812),(549,9408960999258379182261),(555,999917878962077846),(556,999917878961815702),(557,5152341173534926822957440892027030),(558,140202632167596),(564,1139544860908814510),(565,135255165485222),(570,1139516815107154007),(572,9335097462319832858797),(577,9039904516195933970589),(583,137997232824385),(592,572024227247915055),(595,29017651170518961356374044),(596,9408947460968484798633),(612,1139548160047816861),(613,626471413061271037147977580700),(628,54408155911284314405404804),(639,1144037465621381325),(659,5132053815798227560791400915501224),(664,139103053717710),(665,9408699764637844086932),(668,3837377684772436910085),(672,1062977070777794724),(675,1071984270166614182),(678,9664208929),(679,140203236565190),(684,131407277514886),(685,140204444541154),(690,1148545463832068262),(698,463926292661051433),(709,1121531562515169449),(731,139101173719073),(732,1648378493358686271),(744,1148557009912406204),(745,1148557009711169729),(800,1824027674583752780),(801,4021840609816753848364),(802,16712007896),(803,66497118752335100499361832),(809,69825297096763),(810,3837314625581896466439),(811,121502545141825),(821,9076843046387410395302),(826,1062963875161702575),(830,9408979023550479843517),(832,139104060407996),(833,9408979015305484050464),(834,3837386693624248025165),(844,140203706269886),(845,108313439240333),(847,213856219611140),(848,15436030057),(849,213858904293420),(850,218254266122244),(851,414377898519330836),(852,222652312633348),(853,224851335888900),(854,68725181653069),(855,1139540462392582301),(856,490925348289396781),(857,1139536614571647133),(858,906210496653136089734894305340),(859,1013431976714690720),(861,1044962118283944007),(862,9408979022453518598337),(863,1247550429136035916),(864,238715522013962260),(865,73753035317191154599231637),(866,1842001388075270148),(867,16711983230),(868,1013431426824650909),(869,123709890871453),(870,8560329705974331154566),(871,1013431976714281105),(872,1139542110183596189),(874,3252519),(876,3350823),(877,216057927548972),(878,1787960941393371154),(879,217707194990636),(880,213861052039244),(881,222105241501740),(882,224854020571180),(883,2361444477154332344336),(885,9335178535359059706013),(886,216060075294796),(887,3136216737647807332357),(888,1112516666678870180),(889,140204511649982),(890,3837386691973973835783),(891,37782363340203724858834988),(893,5050924175570084499142292687618204),(894,3252549),(895,3318085),(898,3252551),(899,222657145061452),(900,131406002446473),(901,217709342736460),(902,105561640116311),(903,85770296336469),(904,139103724445822),(905,3542180230654153293840),(907,114905944997956),(908,1139544860908699805),(909,103912372445249),(910,468418346409451527),(911,4612172464368527310884),(912,9335178535358590058524),(913,139102919524565),(914,3984965149811403989012),(915,3984965149812410720297),(920,1765480330611507246),(921,1783494729120989230),(922,3837377668281373466665),(925,1134992872366907445),(926,18135842856281024290144260),(928,3763342978061292322820),(929,1071984270032773325),(931,85771571437601),(932,1639370194458026028),(962,201766424133708),(963,9371909852130196578344),(965,7084410015749225414812),(967,1148545463832322223),(974,270245118056177705),(975,68726725025851),(1002,468400752277372935),(1010,56631157776466),(1011,846776247090651269),(1012,69827377741886),(1013,1044962121103048879),(1014,6383316631413488566420),(1015,563009333223923780),(1016,69825297276990),(1017,136901815607460),(1018,140202833862860),(1019,66498963579883003948712076),(1021,1148557009039884501),(1022,66527232188501),(1023,69827377725500),(1024,495453140528439366),(1025,1148557009576755388),(1026,66498004196050638557839424),(1027,1148557007965880501),(1028,1121531562716569813),(1029,1139534415213011077),(1030,468429892288667684),(1031,1107983376009306259),(1032,572017632124526614),(1033,74357498236005666696560806),(1034,1148557009576886460),(1035,106115355779241),(1036,123709689569486),(1037,68009641365164960433545370),(1038,136905573990569),(1039,139103590645948),(1040,139104663568468),(1041,3320765255823988736044),(1042,118209446748295),(1043,16712106200),(1044,1098995419684708499),(1045,1139548159443738805),(1046,9003024538847128756372),(1047,140200484683926),(1048,15101280465),(1049,1148557007966085293),(1050,126451958079573),(1051,16711868629),(1052,1139541010806177961),(1053,9335025395928627650708),(1054,134153036538004),(1055,9408911461310067622054),(1056,139102986543292),(1057,139101979771037),(1058,1071984270166769830),(1059,139100368904340),(1060,104465350074518),(1061,17114325164),(1062,138544975421525),(1063,139102985756733),(1064,47834460618772),(1065,69825498669118),(1066,3394583752918373408805),(1067,1139534415481462938),(1068,9335065933273479381197),(1069,110016861721360227189096492),(1070,46733808001044),(1071,140204444647640),(1072,1139548159779184797),(1073,139104060407987),(1074,69824827367446),(1075,118209446723734),(1076,563017030140600349),(1077,121504424476732),(1078,74357940935341591244529842),(1079,45633759518740),(1080,1139531664957341865),(1081,4095636601008770613294),(1082,743151116342337574),(1083,69823350833184),(1084,38386973864500974041120809),(1085,1148557009711120606),(1086,9664012297),(1087,468427692258238472),(1088,1099008066954502308),(1089,109408386940996),(1090,140204712976565),(1091,572010484829143110),(1092,55531511914578),(1093,62871706505693199774892168),(1094,463926291520200745),(1095,9224471042172615540923),(1096,995365343147515936),(1097,3837377660034230853670),(1098,139103590703292),(1099,76473634987712128990462130),(1100,138001461330070),(1101,127008962691241),(1102,136905708339381),(1103,454910295165706260),(1104,1148557009710866622),(1105,53332622442513),(1106,990910679572062229),(1107,1139544860909068476),(1108,9003056068993060806852),(1109,869299193498804257),(1110,8781695134059420057773),(1111,130857454665901),(1112,136904768676053),(1113,9408974512256620175567),(1114,1121531562716561622),(1115,140204578291884),(1116,1071984268556165296),(1117,130300517498972),(1118,1139547610292060348),(1119,55531511914516),(1120,74357424277872794943242408),(1121,572025878662610973),(1122,468429892288561160),(1123,138001393885276),(1124,38387896237737305700835372),(1125,563017029805252677),(1126,140199679328406),(1127,134153036538020),(1128,2515276312909971341079932716826660),(1129,1099004215777730733),(1130,563009333223923732),(1131,554002134774620228),(1132,68725651431484),(1133,563000536661000252),(1134,1139538264443338916),(1135,382843355278901268),(1136,1098981675319574661),(1137,1098977826827509908),(1138,127558852821167),(1139,108311895253074),(1140,69825297104947),(1141,436900846605959197),(1142,8560329672983143260247),(1143,122606351818844),(1144,1126004373065261210),(1145,1148557009711120574),(1146,8744621485983115149468),(1147,8560320698775009263749),(1148,76472970819352132979171496),(1149,117661570228391),(1150,62870636653085369849487502),(1151,68725651243059),(1152,563000534983155732),(1153,572025878662783005),(1154,454896551270359060),(1155,69827377766462),(1156,9224480056518695886995),(1157,1040437078246555688),(1158,382841706011574301),(1159,562985691106394148),(1160,53332622934045),(1161,9076811516241478590614),(1162,53332488675393),(1163,69825498677313),(1164,53332488675360),(1165,122609909424262),(1166,1013431975908450337),(1167,69827176415297),(1168,69827176357953),(1169,139101174136884),(1170,563017029335293981),(1171,486445941139071012),(1172,69823350931488),(1173,14905261979071758606377),(1174,4058752127208035762198),(1175,9371981909726180876393),(1176,69823350874141),(1177,16980123808),(1178,1148557008771539137),(1179,1107976776321843251),(1180,136905708282069),(1181,16712106215),(1182,139650863194285),(1183,14362534021),(1184,1035926876180766772),(1185,9076811514592278274246),(1186,468429892288282644),(1187,118207634522244),(1188,1148555359034204353),(1189,127005539614855),(1190,1035926878462746676),(1191,135253286338695),(1192,38387490413869084560539692),(1193,468430992404308006),(1194,16711999704),(1195,4575283464424686755886),(1196,106114684551325),(1197,12953493664),(1198,1013428677844263072),(1199,9076838540034976899143),(1200,105011884302430),(1201,139102516584605),(1202,563005484463439901),(1203,127006345150639),(1204,56631157776406),(1205,140204713025727),(1206,140200686010534),(1207,103366240837765),(1208,9076843046387409870919),(1209,139105000005820),(1210,69827377684542),(1211,56630687973398),(1212,140204511650014),(1213,1062963874222170272),(1214,1040457422433992870),(1215,76473081517828224966885544),(1216,140203236270257),(1217,9261364533069014925476),(1218,495453140528324646),(1219,1031423832416747653),(1220,1148555360443285615),(1221,1139515171947372698),(1222,85768417058849),(1223,1139548706582134934),(1224,495453140528439334),(1225,127006345175190),(1226,747667363440779287),(1227,1148555359906676908),(1228,727940178934488086356751859717),(1229,544992186539229222),(1230,56631627538470),(1231,69827377684545),(1232,140200686035094),(1233,140204712632501),(1234,121508719468666),(1235,16711876789),(1236,609120303021354518607889006727),(1237,136901949825159),(1238,1139534415213011092),(1239,139101174472878),(1240,1148553160883159219),(1241,9076870068535266418886),(1242,69827377872958),(1243,1148553159809417388),(1244,9335115476717939490980),(1245,1148557009710751925),(1246,16712007861),(1247,68725987065885),(1248,126459139006569),(1249,1787980734951243780),(1250,1144039658134380649),(1251,950352440175247492),(1252,1013431976714764495),(1253,1148541614803321039),(1254,1026919679208005684),(1255,1135032458745421929),(1256,140203236565161),(1257,139103321989265),(1258,9003002017000365129797),(1259,131400163344446),(1260,3136320334185749331972),(1261,6678284371163511226453),(1262,382843355748802580),(1263,31131979875570177766735876),(1264,1148557009710989502),(1265,9335079442970970595496),(1266,53332488708128),(1267,140203236565158),(1268,572010485097168925),(1269,572010485097603104),(1270,1139537712271237289),(1271,1148557008100319422),(1272,140204511576257),(1273,53332421550112),(1274,9335151504415446786222),(1275,1148540514956067020),(1276,10469515297),(1277,1026918033095172228),(1278,8523595835),(1279,8412724196295184293984),(1280,68725651243067),(1281,68725651234845),(1282,9408965508355497582782),(1283,14429642884),(1284,69827176046639),(1285,69825296998447),(1286,1098981675319459988),(1287,4575283472122610548780),(1289,1144006672785547369),(1290,140202632290485),(1291,68725651152941),(1292,1139516820744937641),(1293,68725651284027),(1294,37782953708079925550268453),(1295,1139516821416091817),(1296,10469777441),(1297,486445391383175204),(1298,9335083933370082041876),(1299,468430992672809039),(1300,60480052568151),(1301,1148545463832150192),(1302,486445941273698372),(1303,1783478784793124940),(1304,139101174407332),(1305,140200686092464),(1306,1139536612759666865),(1307,626464157735272228321751769156),(1308,1148557006153957565),(1309,68725181423645),(1310,69825297129531),(1311,131407143452876),(1312,140203236507838),(1313,544992186538844167),(1314,9003002018100078477460),(1315,76471642451064060195110953),(1316,129757942767783),(1317,572024229395554336),(1318,572025876515348512),(1319,140204712517804),(1320,604181237950603200797040853126),(1321,37782769240639187515318308),(1322,140204712632477),(1323,68723839295520),(1324,382838957232390173),(1325,9076838520244573429910),(1326,562985690770808864),(1327,9335079442971306139816),(1328,4501446957881608257557),(1329,468396903785209861),(1330,53332622827552),(1331,1148555359436914878),(1332,3837386693622905561120),(1333,122604070346814),(1334,16980582631),(1335,609133602644441519251971555463),(1336,9335079445719279796381),(1337,1783486482179801134),(1338,3763397025106856566790),(1339,69826370871355),(1340,1148557009711014095),(1341,140204712566957),(1342,1107989973883478039),(1343,314473646016437503046470606892),(1344,4021840617514677665836),(1345,4095636594410358423596),(1346,631424986680919950936589779111),(1347,127557308907629),(1348,71939646349011352927617092),(1349,68725584339004),(1350,1819489987478298665),(1351,9335092958720138313909),(1352,117110941851805),(1353,106115489988783),(1354,9408947493957323702462),(1355,648575525644173353),(1356,140204712902837),(1357,118478567704390695104086022),(1358,604180029024783576819063898120),(1359,314465183056012789434441646124),(1360,68726255476821),(1361,69826371108929),(1362,1148553159809441964),(1363,73752887684684622807072900),(1364,139103590383803),(1365,139100368715804),(1366,9371981942711529709673),(1367,1121517267924459668),(1368,77078245480477032680317118),(1369,74357424210310003097256070),(1370,563003286043754525),(1371,76473118406810572392529936),(1372,1130537659036631188),(1373,40546078726349731936860903593536077972),(1374,7674633752568625479820),(1375,117110136283270),(1376,69827377872990),(1377,66498484090639526938181777),(1378,1148555360443285679),(1379,140204712829133),(1380,137997098647612),(1381,959366238379032733),(1382,1148554810553598168),(1383,130307430326404),(1384,6510207008),(1385,68726255427661),(1386,468430992672694351),(1387,1107989973884592297),(1388,1148538315999994054),(1389,42374132388109497791028127430919815206),(1390,563017030878896181),(1391,14966907031),(1392,119859250946199),(1393,1747456585514975276),(1394,436900846606229533),(1395,140204713033900),(1396,76473782561664169179316385),(1397,140204712960220),(1398,122601385640006),(1399,16980582616),(1400,139105000005852),(1401,9076843046387410485420),(1402,139102986404013),(1403,609136020532996765652402487430),(1404,126455112474729),(1405,4686036011203013910615),(1406,9003056068993060610221),(1407,53332153073729),(1409,9076770979996407218326),(1410,91816133959767),(1411,9076653866057747701847),(1412,16712122597),(1413,17114800357),(1414,468429893161099300),(1415,1035925232349929606),(1416,1139540463198052540),(1417,106114617499709),(1418,9335183040059004477612),(1419,563003285842878496),(1420,563000535318634528),(1422,9003002018649834406021),(1423,9187469459386929922181),(1424,1013431976714305681),(1425,140202833731774),(1426,1139540462862344349),(1427,9335178535359059861661),(1428,567521729212481564),(1429,9335065929974743187604),(1430,8302034751047723122833),(1431,1121518367436087446),(1432,292768063391268881),(1433,9076798002144061571207),(1434,53330676531248),(1435,1121518367436087431),(1436,1139547610493419735),(1437,9261310487124505911462),(1438,1121530463204942039),(1439,1013430876934611104),(1440,139104127328388),(1441,114905475432540),(1442,9408852908468806017232),(1443,9003002018649833898131),(1444,1071986467646464175),(1445,9408852908469007302810),(1446,74357129233564152391417988),(1447,1139544861982818515),(1448,16711876777),(1449,9076798003793396162695),(1450,62871706577752443885592712),(1451,604186074354952544894001250472),(1452,1062977070777794597),(1453,1117020816129425449),(1454,609136020754362200886062203014),(1455,69825498456124),(1456,9076798003793396162710),(1457,1148557008301646017),(1459,968378385436033174),(1461,1026943868463816800),(1463,9335065929974743187652),(1464,1148557009039925461),(1466,136905708314840),(1469,8781713156154913759408),(1470,125906229469332),(1471,562985691710398496),(1472,8301958157414907936913),(1475,127006345150630),(1476,47834460635158),(1477,9408911461862038323398),(1478,1837528577726980174),(1481,1842018980395655174),(1482,563003285440069692),(1483,9335178535359059845294),(1484,563017029805056045),(1485,6510329873),(1486,73752924623204367514050724),(1487,468430992874053668),(1488,563003286044188737),(1489,56630687997974),(1490,136904298913973),(1491,35738289143837),(1492,68723839320093),(1493,563003286044024861),(1494,103912372183072),(1496,3837386691973906481161),(1497,1067410293070250020),(1498,69825498677277),(1499,69825498619933),(1500,1148557009576632508),(1503,140204712976574),(1504,490949539357368390),(1505,140200484135007),(1507,572025879535558743),(1512,7121298999746992775313),(1513,563003285440184340),(1515,9261364524271848161428),(1517,1044931881915957381),(1519,136904768757975),(1520,563017030140862524),(1521,116561924366501),(1523,1148522370530853014),(1524,1139538264174731440),(1527,544996034964398118),(1528,544994935452770340),(1529,4464575992129231691817),(1530,76469022657601430123618345),(1531,55531511930965),(1533,139104933036201),(1534,139104932864213),(1535,121510263562405),(1538,16712106153),(1539,495453140528414807),(1541,4949452701289053749914950640992326),(1542,9408965511654300860594),(1543,9408979022453182972082),(1544,139102986346669),(1545,563017029335531597),(1546,1918587496001439842308),(1548,139652338819167),(1549,9408852905719624155286),(1550,1013431975707672733),(1551,1139534415213011140),(1552,38386900045993434027507756),(1553,53332622811168),(1554,29319771904421380357472300),(1555,136903760986196),(1556,83019436843090),(1557,468430992672366599),(1560,16712007804),(1563,16711983273),(1564,1148557009912447198),(1565,16980582569),(1569,106111328813108),(1570,122060287959187),(1571,8744747577974843482260),(1574,864795044384989340),(1576,1783478785128718412),(1577,1648378493358686257),(1581,3726656680787848798228),(1583,3837377660034230853640),(1584,83020040880215),(1585,314474553411819013518439956524),(1586,1148555359906750654),(1587,69827377856604),(1588,589329282504707858800415850583),(1590,69823350931504),(1593,135252682383526),(1594,468429893160902701),(1596,572013783833829438),(1597,8117414157133615939717),(1598,31131795439656287464644612),(1599,56631157776469),(1600,74357424408491479600349390),(1601,309512213530320782689804173358),(1603,68726725238869),(1604,35738154827793),(1605,69827377856572),(1606,572025878662881333),(1608,2576175538225075449395465706487852),(1610,495453140528382039),(1611,56631157776435),(1612,468429893160738821),(1613,454896551270432809),(1614,55531042127892),(1615,810742502202318997),(1616,6678284371163511267413),(1617,68723436593188),(1618,572024229798355023),(1619,69825901322327),(1620,14905261978522338271264),(1622,4464575992130506661895),(1623,1842033274382549031),(1624,68726725271643),(1625,68726724976693),(1626,1787940598146211846),(1628,436895898468458528),(1629,1819524072808636460),(1630,563017029469773901),(1631,1783494178157273166),(1632,1139540463197888669),(1633,1071986468787191953),(1635,554003234286264358),(1636,33551012273072582468943916),(1637,468430992672546863),(1639,609138438938087863865838977175),(1640,1783493629475127340),(1642,50583239294981),(1643,436895897461628957),(1644,14647097629632178044934),(1649,572025878461669447),(1650,572025877991931983),(1653,563017030409134125),(1654,88859885123832280323784710),(1655,55531176370196),(1662,9335083946570127753244),(1672,139104127500494),(1676,9076843046387410583687),(1677,12953575596),(1678,1107991623152009366),(1679,468400752277233669),(1685,15053115172981817532478),(1686,4021858607171692167176)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755213,get4 s2755213 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755213 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x180e0cd858511d9 0x1c4239fc25304e1 0x7a40a387630c06 0x159c3068b86828f) (w 0x1fc41b485b10606 0x18dc22284491022 0x1db40cd84eb0e23 0x51c09c844102be)) (q (w 0xcd20a3c1e90882 0x57e162827703aa 0xc6c35e88a10a61 0xadc163872083d3) (w 0x131c37546bd8c3a 0x8ac0db46eb8c3a 0x1fe61ad83a48e43 0x29ca476c19b11d9))) (q (q (w 0x112440889c307aa 0x29ce1818d2a9423 0x2a6a1a0c1530681 0x346c0f34007800e) (w 0xbcc0918c470d36 0x54c660867f17ae 0x1fc20f3c4c705e6 0x28444088445040e)) (q (w 0xd0617983408d37 0x131c41982fb0dd5 0x295442142fb8cb2 0x28460c48b869023) (w 0x2a6e34f86b90195 0x2c0635280e71385 0x1af454d801704dd 0x23a432480a101ce)))) (q (q (q (w 0x24c4186892110ca 0x13ac3ad802d0ebe 0x79e30e81e690cb 0x37e30e858501bd) (w 0x19ec21e85a50051 0xfac280865b0836 0x93428e809d0136 0x15c43e840902aa)) (q (w 0x1a014c4b90c3a 0x58c014869b01ce 0x1d6417c83dd0eca 0x2e42a4844101be) (w 0xb43af84b90c3a 0x1db4432875d09d6 0x51c3ab80bb0182 0x21943ae81e70eb6))) (q (q (w 0x1d7c0a380b90ec6 0x1e3b4876d005a 0xfd436c8a730525 0x298c1cb8ced0312) (w 0x28454d80170022 0x221c00a844501c6 0x10dc307840b0692 0x2e43ab84c71076)) (q (w 0xa626b802d0ebe 0x308c28689e9145d 0x2ec09f8b0100af 0x15f423680290182) (w 0x135c28185490882 0x9ba014c7690c6e 0xa43ac40df8bde 0x1c3ad81470c06))))) (q (q (q (q (w 0x73c3ab40078eda 0x1e53680068053 0x18745b883b70221 0x446003802d0ebe) (w 0x51e317861d03d1 0x1d740e7c1450d05 0x1c016875f028e 0x208a088c1110ec6)) (q (w 0x257c22141478936 0x19ec13088f483cf 0x7a644c82930cfe 0x79e3f881e70d1d) (w 0x16440b189271935 0xbe6578867b0f96 0xa8c39a80b913a9 0x229413b43b78c3a))) (q (q (w 0x1aa21f5c1630e6a 0x140615f80bb0182 0x174a347c61b1101 0xc6c33e45d38c66) (w 0x1a6e1f085de8cfb 0xcf23f8c3171471 0x2fc218bc3170c66 0x18742e9483b82c6)) (q (w 0x19e40f2869a8ba7 0x170c5cb884b10f6 0x18cc32c83a5067a 0x2d5a34dc4b10cf3) (w 0x110a432c59d0afe 0x2e415148818bd6 0x1d5420085de914b 0x313434d82268eab)))) (q (q (q (w 0x1f942f78a551936 0x140c30e84410cca 0xadc26c8ac704ca 0x74c66842278f06) (w 0xd4c42585371602 0x1cd42f68255069a 0x21943d48c9b02c6 0x199411387ab177e)) (q (w 0x291c15b84d90c3a 0x303a113c2650f06 0x20cc29582fd0552 0xaa6258841b15d6) (w 0x110452a8c4d0cf2 0x42456382650c3a 0x2b9a113c503044e 0xbf625883a50b86))) (q (q (w 0x89c40a867f0b4a 0x89e56386590c3a 0xc5a33cc2f10fe1 0x200c40a84b10b4a) (w 0x110430e85030cf2 0x2efc154833c862f 0x7942ef42a98c3a 0x1bac15446798b4a)) (q (w 0x23cc25885c50cfe 0xaa632c861d067a 0xe9219ec3e10cf1 0x2b3c21a469b8b52) (w 0x18742638b268dd7 0x1f2c41d87cc8fe3 0x20ee3cb87cf0f12 0x18741db860705f1)))))) (q (q (q (q (q (w 0x1c9e1a4872685f3 0x23a63038591087a 0xbe415b867f0d02 0xbe630e82a30172) (w 0x181c2f68bb30cf5 0x12e430e83b71936 0x23a433f43b782c6 0x2e41db82b71622)) (q (w 0xede25c861d0546 0x187421e80b90255 0x1adc1f485de8257 0x327c21e43e987fa) (w 0x171c4d745458a8a 0xb8411b83fd0bbe 0x26bc11b867491d3 0xcf443d42e185c2))) (q (q (w 0xcf62e1863315ce 0x1db233ac4f112f1 0x201a479c4b915d6 0x2b1c53d89a305fa) (w 0x28c4470818485fb 0x742470c2ed04b6 0x28da47ac17b1526 0x181c176861d13aa)) (q (w 0x304447049279056 0x372470c4b90c3a 0x30443b6895f949e 0x30444af49d58972) (w 0x15ec64c495f8972 0x11a64d78468945f 0x13a251bc4030bbd 0x654424893f00ce)))) (q (q (q (w 0x72c12489d31a36 0xe9427889e080cf 0x2b1c41986331096 0x200a274c4b90eda) (w 0x18743b689d3867a 0x2f0c4964a398972 0x293e05680da948f 0x1fe434d8b4f16dd)) (q (w 0x283a34dc4b90c3a 0x326c5f8834d18ea 0x14942bb8163111a 0x29ce60880dc94c7) (w 0x1cca4bfca8f12fd 0x26743f28205144e 0x29400c86a51452 0xadc64d82770bde))) (q (q (w 0xbf617e87968e67 0x1e5e2e982270f4d 0x16c41f888af15cd 0x2a3e3c48a2915fe) (w 0x2fc42c887331029 0x1a1c0b18cad17e6 0x152457c8a8f0a4a 0x212c1f88ab68e67)) (q (w 0xaa426c8aff1736 0x1ccc31987cb0882 0x18ec30e85490b1e 0x1cce3cb82650ba6) (w 0xb1c33f84c70ef1 0x18743c68c9b056e 0xe9419e88149527 0x14dc20d8591156f))))) (q (q (q (q (w 0x58c12885ed181e 0x14ac57c878d1526 0x2a4e56386590c3a 0xefa0e7c1cf0f11) (w 0x1aa21dfc61d056e 0x95400c8a8d0caa 0x1cd413b85ef04a6 0x73c2bc81631936)) (q (w 0x16f418183bf065a 0x1e5c3998a93177e 0xbec0a48776839f 0x73c3e587d30d06) (w 0x1e520e7c7970e66 0xbee0e785d3007a 0x6a410e80711321 0x164415b8a23066a))) (q (q (w 0xfc424287fb0cfe 0x13640a28aff0a16 0x2a3c2b586590c3a 0x18ec17e85490b1e) (w 0x372038c2fb039e 0x163c3cd85e10b8a 0xcd4181821d177e 0x20cc33f82b7065e)) (q (w 0x2bfc28583f1090a 0x18ec30e84d9028a 0x73c17e80710cb2 0xf43cc407185f6) (w 0x298a01ec1cf00e2 0x28a42f784130b66 0x1db433280718fca 0x6a62208c190eb2)))) (q (q (q (w 0x6a413280070ecd 0xe743628a628353 0x1c41d8835309c2 0x1f3441d8bf3195a) (w 0x14c43e881110796 0x6a43c489ff05f2 0x99401e863b0cca 0x1f940c4899480e3)) (q (w 0x6a626b895312d2 0xf740d480070fa5 0xf403887cb0fb2 0x1c1c546407184ca) (w 0x28f426b88788353 0x310c3d841cf89ae 0x36437542f98cca 0x20ac49386810c0e))) (q (q (w 0x142a17dc2ed0c3a 0xbec3ae42fd9442 0x11b44b182fd090a 0x15e431d84410eb6) (w 0x1c417c84d70eb2 0x143a17cc763007a 0xcca17dc3f50936 0x73c3d043bf843e)) (q (w 0x17ac44346558f02 0x75429d8537070e 0x208c15d833512ae 0x1c1c60880dd03ee) (w 0x143428583f3090a 0x28f40a489e905f6 0x19943c987870ede 0xcd21c3c5770882))))))) (q (q (q (q (q (q (w 0x7dc15d832f010a 0x122c3838c1101ba 0x143428583f3090a 0x1dfc60c814905f6) (w 0x73c4b183870882 0xbe432a8963070e 0x1c8201ec03d00e2 0xf43b1407180be)) (q (w 0x174c3c9403d8eca 0x4ec49940858f06 0x73e2c88a2281bb 0x1c5a15dc30b077d) (w 0x15a417cc2e106e2 0x149c3c683490ff2 0xbc417688650a8a 0x207c30286070cb6))) (q (q (w 0xe1e2ce861d15e2 0x135c1c384851221 0x1e0c357876f010a 0x1fe2042c03d0b3a) (w 0x1f7c497834905f2 0xbc417688650a8a 0x207c30286070cb6 0x19944028aeb15e2)) (q (w 0x1674296861d005a 0xbe4242891885f3 0x89e2e98226870f 0x131c113813f0efd) (w 0x1e82113c38705f2 0x89e1138795062e 0x28c218bc61d156d 0xbb45548a3511ea)))) (q (q (q (w 0x167418b87b1070f 0xbe425884c3044e 0x10043a3850c844f 0xbe635782e107e2) (w 0x1eac4a98a7d12d1 0x4ac43287f905f2 0x1674431861d04ca 0x207c32d86070bfa)) (q (w 0x2bc4324868d0606 0x1c5a17cc22709ae 0x8dc1a485df1282 0xbb417888650a8a) (w 0x181440f859d0c3a 0x1d74578865d0c0e 0x192434485b105f2 0xbe611384d715e2))) (q (q (w 0xc5e09d897b135d 0x1a242d88a350bbd 0x167418b89730c92 0x14241f8875d09ae) (w 0x135c17c84850a16 0xf4042857d044e 0x38c0c48898810b 0x1a344b489530606)) (q (w 0x110432387870f1a 0x37a113caf90c92 0x30644a987e50356 0x11043ef83710726) (w 0xd2457c822716be 0x199413288650256 0x2bac296861d005a 0x207c15b8af10c0e))))) (q (q (q (q (w 0x26e413c843c81bf 0x8ac3aa412b8c3a 0x1fe42e38335043a 0x29cc67e81490256) (w 0x14b433286470f42 0x196c3038aeb0b3a 0x4ae40f82b715e2 0x37c095848f15e1)) (q (w 0xf40428657005a 0xcf4298403d8ec6 0x167430e8aeb102a 0x37e11c81d0810b) (w 0xf2095c1c90df1 0x39458041ab8a06 0x7ac09140e59386 0x16e434441c98786))) (q (q (w 0x89e0f781d083d7 0xdc42f5816d0891 0x5c54d416d8fca 0x1b54652870a8473) (w 0x1f940b685e70826 0x1bb4102873084f3 0xd6217cca29133a 0xc5e1ca838f0026)) (q (w 0xcf618b86fd18a1 0x9e21dfc5d30eb9 0x99400387671846 0xefc3b6875d08ea) (w 0xa22003c1ab034e 0x1d9c007819918c2 0x27b450f83f701a2 0x1d7423a875b1246)))) (q (q (q (w 0x37400343bf8356 0xaa2003c75d077e 0x200c4198a550f16 0x140c22086330c3a) (w 0x142c2428265064a 0x9e43b640dd800e 0x4443b38c2301ba 0x3760d581a704ca)) (q (w 0x303c2058c29138d 0x6ac30e852b1212 0xb92154c6330cb2 0x18cc12d82f70952) (w 0x66c4258b8685ef 0x8bc46782a902de 0x6ac1fb861d05ee 0x126c28542a984b6))) (q (q (w 0x258c3ab81a704f2 0x1d6c154876d0356 0x180c3b3427981ba 0xaa43b681ab04f2) (w 0x51426c80dd0eb6 0x287c1ed4007800e 0x4443b340dd85da 0x29cc11987ea84f3)) (q (w 0xbde35080068553 0x1c2b488ed1389 0x226c0d582f70212 0x1e0d5844105ee) (w 0x1d643b283b70eb5 0x6ae470875c8213 0xbde47487f90a89 0x248427585e70fc9)))))) (q (q (q (q (q (w 0x181c32d82f6876f 0x207c57882f10c0a 0x1874084875d0b3a 0xbde01e8af90972) (w 0x1d721dfc03d0356 0xbdc1df881f05da 0x42217bc03d0972 0x23ca084c03d15f2)) (q (w 0x12e40848af1091e 0x2752084c2f7007a 0x42417b8767076e 0xd244dc403d807a) (w 0x26bc19b8ad68213 0x1d8a17bc60f0c02 0x11040334007800e 0x37425c861d08d2))) (q (q (w 0xf6003803d0eba 0x2e9a033c06708d1 0x28e427443bf858e 0xf6003803d076e) (w 0x1f9223ac5e5180d 0xf43b3449b899a 0x12a618a88f0807b 0x130e2af88fb0ac1)) (q (w 0x1a088c1110079 0x1a0d5c1110356 0xc345d344e993aa 0x123c33f82b70eae) (w 0x1c25c89630c3a 0x4440d584e90222 0xaa41fe80488357 0x1104608858514e6)))) (q (q (q (w 0x44400384b9007a 0x18dc63940498356 0x28454d41ab8336 0x16745248b3a8553) (w 0xb942948af10afe 0x44425c8049007a 0x1c25c881f000e 0xf63b480078092)) (q (w 0x52c451404997fa 0x157c45681d08223 0x181432f866111ca 0xc6c2de898118ca) (w 0x123e2328acc8297 0x1562274c0d9130d 0x17e434984551666 0x13d442f86450bea))) (q (q (w 0x1742293c63908ca 0x15422a2c9bd1346 0x118422a45518ae6 0x16fc4d945598832) (w 0x17462fc84548b73 0x2dfa2e9c38308bd 0x21bc2174603861a 0x191e2d081808c1f)) (q (w 0x1c2c65f84911535 0xf3c44046558d4a 0x253c1c0465795aa 0x158c14785bf08a2) (w 0x45c07e46838ac2 0xe0a362c0b10556 0x1b1407e8457001a 0x2ccc1c146eb8556))))) (q (q (q (q (w 0x19fc2f98c808df3 0xb1c4ee46eb8dd6 0x23940e842c7818a 0x175422a8b330706) (w 0x19fc34085f30b4a 0x215c07c81170372 0x146428d83a3083e 0x1d8208bc4ad0cb6)) (q (w 0x55c08b81b9805a 0x12b428c84090a36 0x18d444184548e2f 0x215c2bb834f0dd6) (w 0xe8c3b08765083e 0x2bc4016851907e2 0x146c38b81530cb6 0x175c19f4717895a))) (q (q (w 0x1b1407e8681062a 0x1bac31a8b610162 0x196c1d1841f10ae 0x12b428d81530a32) (w 0x146428d840902ae 0x191208bc117095a 0x12b4309867b0baa 0x146408b87c70cb6)) (q (w 0x45e38b802d095a 0x45e08b87230ebd 0xcdc4d786c51091 0x15414945d590e2) (w 0x3c0758a6e8baf 0x186c1b181830062 0xaac15980810cfe 0xe8407e81cd055e)))) (q (q (q (w 0xc620f86390cb6 0x20668d8a5b03a1 0x20407ec2f115e9 0x3ec05a845f0706) (w 0x1ac018800d0162 0x54c03685d50063 0x12b441583a302aa 0x107c32d863910ae)) (q (w 0x1ae277811708c2 0x107c31c83a30061 0x2c8432d882b00da 0x12b408b846110ae) (w 0xd0a018c13709de 0x3e411b85a51a36 0x215c01882f31982 0x1c3af403180d6))) (q (q (w 0x27c2040c02d00d7 0xc43b040b589e2 0x1da45fe875e8063 0xc40408031005a) (w 0x20609b82848063 0x187425c80dd00cd 0x126024875e80cf 0x1ecc07dcc450055)) (q (w 0x297c47c84b90a22 0x1241c3808114e2 0x307c5678b108103 0x3a468e82f10ebe) (w 0x1d84131800b0c72 0x18743af41838092 0x202c06d8b2a850b 0x1d84155c41908c2)))))))) (q (q (q (q (q (q (q (w 0xa143af84b90682 0x20604080490306 0x2d320c1c4f30d6d 0x202c34d84f3188a) (w 0x1d8431c841908c2 0x124040875f0062 0xe92033c0670093 0xa3427983370782)) (q (w 0xaac13180e9188a 0x307c06e8041026e 0xc4033863908c2 0x3a468e40418092) (w 0xae12d8a190056 0xaa020c0410ebd 0xc54080402b8c72 0x1084074828d016e))) (q (q (w 0x26ba024c63904c6 0x86a033c3371092 0x11541d283e707ca 0x20625e85110a2a) (w 0x262a05bc34f1459 0x40619c88170676 0x2ba433f851508b1 0x66403386090bf6)) (q (w 0x19e09b80eb104a 0x5c400e883903e9 0x115c1f285de803b 0x144428a8517074a) (w 0x40441c8681097a 0xac036804901fe 0x18408280410846 0xa1c09b80310cca)))) (q (q (q (w 0x40419f8d1b003a 0x19c007813701fe 0x108c015806d0092 0x199403081050082) (w 0x2dc3b3401d8062 0x16442c485850eca 0xa2c5ed88630ad2 0x26bc17b81950102)) (q (w 0x40431c801d066e 0x19c007813701fe 0x108c015806d0092 0x199403081050082) (w 0x6e4020401d8062 0x1da200ec01d0057 0x3ea024c02b0106 0x74020842311f2))) (q (q (w 0x316c3b240618056 0x1843ad82db0eb2 0xac00e804109e6 0x12f41d284c1090a) (w 0xa8c3ad40618062 0xb6c033c7590eca 0x297c02483dd0082 0x19a036c01d00c2)) (q (w 0x18452f804907ba 0x60c1d24067803a 0x19c05c8123078e 0x1b41798cc102a6) (w 0x186015803100c2 0x33042d480310749 0x47c012807e80cf 0xf7c22f8ae10242))))) (q (q (q (q (w 0x19c279851d07fe 0x16a42d586070cba 0xbcc66081530cfe 0x186c01586390062) (w 0x1674170881e804b 0x422015c06107fa 0xadc13b89dd02b6 0xb6c1d285a90d02)) (q (w 0xe1c01280310056 0xe1c3ad804100c2 0xe1c3ad402580c2 0x2be2033c0610057) (w 0x25fc3b3406d92fe 0x62c0da81ff0aa6 0x9c4383805b057e 0x17bc2f5840f13b2))) (q (q (w 0x584219842f0696 0xe943ab83cb0d4e 0x19c211806d0eb2 0x121425e84c105b6) (w 0xc40308387004a 0x760208049003a 0x2cb2012c63110f5 0x13bc08b403189e6)) (q (w 0x1262f985d08083 0x2e2a030c4510709 0x1a62033c5c906fa 0x110a036c54f1236) (w 0x297203fcac10d76 0x13d44f04081844a 0x1544f340838c62 0xb4c3ce40558a9e)))) (q (q (q (w 0x3fe244839c81f7 0x40646d8a1b1905 0x42631280d71059 0x2ad209bc0030f49) (w 0x8da0c1c13d09b2 0x5c40dd418b84c2 0x86e05680ec82e3 0xa162fd8b05051d)) (q (w 0x1ed2155c46516a1 0x1a3a159c02d000e 0x4b419742e18b3a 0x104c2388442825b) (w 0xee1d7803a85e3 0x9217bc3b3094d 0xdb41c7433789ea 0x19644b9433995aa))) (q (q (w 0xd061e988228677 0x10ba1b1c0bf19b1 0x114605f83878822 0xe0a22ac3830ab1) (w 0x236421743df87be 0x116626e850888af 0x115222fc4f51225 0x319a22ac3a309de)) (q (w 0x12ec08445118b22 0xf9418d86988213 0x10d228ac4f50706 0x96c60645178c4a) (w 0x104c65884428b53 0x17562778b328ba3 0x6ea347c5e7088d 0x1444b6469b8332)))))) (q (q (q (q (q (w 0x276a35dc25b1342 0x23fc64d46c58946 0x1c5e1158c888dd7 0x143a390c80d0859) (w 0x16e2398c3f50932 0x185c41345b986fa 0x2c223a3c4670e67 0x8d416f47558c5a)) (q (w 0x1dbe231881c846b 0x2e323c1c4b7167d 0xcd20c8c1910db2 0x1e4a3c3c1e103b6) (w 0x2c408d47898d9a 0x11fc081478d815a 0x1c5a3c9c12308ff 0xd245124795859e))) (q (q (w 0x10e23cbc431085e 0x50459847998966 0x1254356850e8f37 0x167c2c485e28f3b) (w 0x1ec625583a48f43 0x1ee1d084bf00f5 0x217a10cc2190111 0x85c0e847b38c2e)) (q (w 0x36e00480da842f 0x20c23e3ca4f154d 0x1f2e28d852109de 0x178c2f081f1042d) (w 0x1e0c3d84217854e 0x1e0e23087cb12ba 0xd0a18ec31d1589 0x62c19f47b185be)))) (q (q (q (w 0x256411a82408317 0x2b044b88442846b 0x18d42dc47cb89d6 0x1f362cf82a08b73) (w 0x1f4656c8b530705 0xe0210cc3ed0431 0x2dd21f6c54f00aa 0x137c55147d38c4e)) (q (w 0x13fe1cf84fe8fd7 0x2f423fdc8d70d19 0x13ec0124805849a 0x15fc2dc40258b86) (w 0x7ae0f5868c8b73 0xfcc34483d5071d 0xe41bd43d589b6 0x14221bdc38f072e))) (q (q (w 0x2b0226dc4db07e6 0x1ffc14a866f06f2 0x2e6a1bcc64b0fd2 0x18c4552468989be) (w 0x98c074828e901b 0x934661481d8c72 0x20ae2698822904f 0x3a1b3c4ff06cd)) (q (w 0x13fe59b8b2f015a 0x1a2a0eec1dd0a75 0x3406d453b9996 0x18841b08a4481b7) (w 0x61e32c818686c3 0x118c58f84ff155d 0x18740c344ff8832 0x195e1e68656905b))))) (q (q (q (q (w 0x79615381e5068d 0x151c4228adf0525 0xd1e31b85850336 0xf8e1c083e31561) (w 0x20ce12d82a704fd 0x2bc41980b31325 0x2b44c940af8c46 0x184415682b1107a)) (q (w 0x96c2948637015e 0x2bf40e840af8c46 0x2bc31185290342 0x20cc12d880e9067) (w 0x7c4141480f8c6e 0x20ee311817b0a7e 0x2bc419880f1026 0x2be12d85290c6e))) (q (q (w 0x188c0bf86c3130d 0x5ec361883a901f 0x204e311825b0a52 0x14a431b81a30265) (w 0x203c057800f04b6 0x2bf2099c25b0a52 0x22a41d2480f8c46 0xac4308841b0ff2)) (q (w 0x15741c080530526 0x203c0e8862304b6 0x18dc099852911ca 0x5fc00742b18b7e) (w 0x3a2aec1a30703 0x68c2ae861191ee 0x2bc15885630347 0xac631b81330a52)))) (q (q (q (w 0x1576007817f0c21 0x2bc29481a30ac1 0x4ce15886370266 0x68e29480af0ab9) (w 0xac631b837f1a31 0xdfe007835f147d 0x21b41bf83810a85 0x157c0d0881303a2)) (q (w 0x188c12d86370ac6 0x4cc15881a3015e 0x21b4579437f8a52 0x5fc2a1835f074a) (w 0x96c31b8813001e 0xac40d180af0c46 0x4cc1bf837d0a52 0x4ce20f8896815f))) (q (q (w 0x2e72057c57f015d 0x234a0bfc62302f6 0x68e3118d1b05ba 0xc8a1bfc0eb1295) (w 0xc8e12d88e3119a 0x1d320dcc1b90ebd 0x1fe429e43818282 0x123414d455d8c42)) (q (w 0x11c4439455f881e 0x1a3434581ff07b2 0x192c56e83b3065a 0x208a308c2c90ffe) (w 0xcbc33b81fb075a 0x1d3658c8a1b066a 0xb8207bc29501ed 0x204e2ce82a117fe))))))) (q (q (q (q (q (q (w 0x19c435a83b30f09 0x19cc238864b0ffe 0x26d43f483d90c96 0x117e318845e8d6b) (w 0x142c28684891849 0x76c33847859846 0xe3a419c2cd065a 0x1c1c1e8859906a6)) (q (w 0x319c1d68bc09077 0x1c74352483d8076 0x1054411883b07a2 0x2b0422484430826) (w 0x1b9436f8c210e5e 0x81c560471d8dc6 0x182424c7e91077 0x1894414406180a6))) (q (q (w 0x218e2fb89f49053 0x2d2432c4c10d9d 0x107c2ea40b58cbe 0x68e18c81a2883f) (w 0x52a2eac5771189 0x2c03d414b8c66 0x85e0f2821680f7 0x1c822fec5fd1629)) (q (w 0x136417e4721869e 0x15602a806c85fb 0x722036c6190df5 0x18dc34141c981ae) (w 0xe1628a83848d07 0x2d6228ac5710fb9 0x10ac0e382570b22 0x12a237dc2c90692)))) (q (q (q (w 0x12a633182df01f2 0x17cc37886470541 0x198e32f86748c8f 0x150233ac03f0e19) (w 0x1bc60bb8b7d11ce 0xadc436c5911915 0x1582378c22f0de2 0x18bc30288b70416)) (q (w 0x198c41888ae90df 0x702438c5690b7a 0x178c20183650046 0x8fc2d0812f02e6) (w 0x15a44388af91382 0xb24117894c825f 0x1d440a08335056e 0x874124824b0f56))) (q (q (w 0x1f741d284030f42 0xf721b2caf91382 0x1562de834700aa 0x13c402a857106c9) (w 0x1104098884b09ee 0x108c001812f005a 0xd1e2b8877880ab 0x226a1b2c3a90be1)) (q (w 0x13ac03f43a98882 0x1e462be879080ff 0x1e062be80af0f01 0x21441a486470f95) (w 0x1e4429480090ad2 0x1e04132840d005a 0x13841ce40098006 0x245c9873903d6))))) (q (q (q (q (w 0x192c65e8ce50f02 0x1e440198549081a 0x284c001802d0752 0x2602a80030752) (w 0x273c4e2819d00fd 0x1034016800907ba 0x2602a80030ad2 0x1cbc6338b990b31)) (q (w 0x31c05f8b930caa 0x784571407f8c96 0x2f463386730d3e 0x2f632584a30186) (w 0x1ddc046899f0f51 0xf7403f89cd017a 0x2714672864b197a 0x103401689cf00aa))) (q (q (w 0xd42046c0030aee 0x12345c483650152 0x1034428842f0712 0x2a60018577197a) (w 0x192c2068ce5011a 0xc4e2802d139e 0x2e22046c0550a92 0xf7404683730272)) (q (w 0x52046c0030882 0x192c0544015881a 0x1e02054c40d19ca 0x15a43c440bd8d9a) (w 0x15404685290012 0x2fe001857d0882 0x1104054807f0179 0x14a429685490ad2)))) (q (q (q (w 0x32f42068ce50006 0x5400480bf0c96 0x1b343c84015811a 0x15a404685290882) (w 0xb400a80090006 0xfc4cf87aa8013 0x1bc44a68a3b0ef2 0x10342b489c115f2)) (q (w 0x154104802d0a2a 0x2600480030ae2 0x19ca00ac58d1139 0xe9202ac64d08e2) (w 0xfd465c407f87fa 0x3407485d2811b 0x346c14540a98c72 0x2c0068068817b))) (q (q (w 0x1e8c00487a48017 0xf4454140bf8f5a 0x2b042848951040e 0x260c4b940c38fd2) (w 0x2cca09cc61b0b3a 0x2d1a0cec63109ea 0x161c59e40cf819e 0xd962048abc8413)) (q (w 0xdce01680070f71 0x338a1c4c4f31391 0x4343ff43a987a6 0xf3c560410d8216) (w 0x3ac5b343d187a2 0x804103855689c3 0x146c1dd851e840f 0x191e37c80488ba7)))))) (q (q (q (q (q (w 0x1a0a366c57b18bd 0x11c04946838336 0x24e026824500ee 0x2ae2378c4dd0e0d) (w 0x10441a847818bea 0x1e26219842f081e 0x1f5a3c8c25b10cd 0x15ac51647a18afe)) (q (w 0x123424f87128f97 0x346c40b817090a3 0x15ec1cb4171862a 0x219e1fc834f00be) (w 0x7ce0f983c70b5d 0xf1e2ca8c751915 0x142c3ff810706f1 0x41e26b84890596))) (q (q (w 0x2902165c4d71091 0x32bc39c43798636 0x37e12280de90e3 0x191a104c6150411) (w 0x1bdc33742458bf2 0x1fa41818b068bf3 0xe742cc8c868c2b 0x1cdc0f546478e5e)) (q (w 0x3dc33948798e0e 0x1d0a07bc64b18ce 0x2bb434e47438b62 0x223a440c6070816) (w 0x19ba441c1d1116e 0x16640fc81ff198e 0x208c1848a690666 0x1c1c3968a571632)))) (q (q (q (w 0x226e05285f0912f 0xe72288c4850a21 0x1d3428748a38cae 0x22a624e82cf0e9b) (w 0x155e0fc81ff0aad 0x19ba456c2070666 0xeb624c8509075a 0x6da462c0790131)) (q (w 0x1772009c0130036 0x524454401b8b3e 0x13e1f3804e9153 0x33221f3c81f13c5) (w 0x27f4611850d03ae 0x24a43f58a0b10a6 0x1fae18681450666 0xff434c81e50bbd))) (q (q (w 0x12f41d284f70b86 0x2bc42ce8973095a 0x13dc35b44ad8cb2 0xb7616e875a8d6f) (w 0x1fc630e8bd70fe1 0x232a466c2ed0eb5 0x15fc40743af875e 0xab40e8480f8a52)) (q (w 0x234e204809a9197 0x2bc3d4420d841a 0xbfc3ad48d78eb6 0x238626b87e885ff) (w 0x10ca473c3491119 0xb0450048e98e92 0x54c25d851a91db 0x19b439384368a37))))) (q (q (q (q (w 0x13d40984727890a 0x62e0c588c091e3 0x1d5a460c3c50b5d 0xb5464548f385aa) (w 0x23de4b7875a91eb 0x147e28f847d0a41 0x23e63ba80090ee5 0x26d247dc95b0eb5)) (q (w 0x28543ad48ff8b62 0x246616a84569223 0xeb406181250abd 0x137c3f486530a16) (w 0x125463381e10c96 0x194e3c9811a8abf 0x62a3c9ca910eb5 0xf9a0fec67d03fa))) (q (q (w 0x291206ec0dd05da 0x77c13b42ed8c42 0x30a1f3c2d31916 0xb5c1618107075a) (w 0x30e24e864b0ffe 0x1f12083c4a308ad 0xacc3e042c386e6 0xb5e24c8c908567)) (q (w 0x1c9a1b9c4650081 0x58c38f87250172 0x1c96202852088af 0x1baa393c2cd0dc9) (w 0x259a1f5c3eb090a 0x87c3c2491b8632 0x51452b8335044a 0x131c557492189b2)))) (q (q (q (w 0x249e2bd83ea9247 0x25542fb85fb0d05 0xb5452c45fb980a 0x156c3b6468382c6) (w 0x1d5a2adc93b0bee 0x10343b289650cea 0x1dac23287610ebe 0x1d542ad8a6d12aa)) (q (w 0x18a43b185831012 0x147c3648520881b 0x156e17181228a3f 0x1c822fdc5830bf5) (w 0x1d942bd862982c6 0x1d543af84950eb2 0x160c4de875b081a 0x184c3b586170bf6))) (q (q (w 0x23241b5871c881b 0x1036206893a8b07 0x16fe2df837d1089 0x16ba2fdcc8d0ed5) (w 0x118c21a45af83e2 0x1e6233ac6170832 0xb3c3ba46c98836 0x54439247998f4a)) (q (w 0xb4c35886708e4b 0x12411d82448d63 0x8ee27a80498bea 0x18f2067c4bb019d) (w 0x18ac4a142458c26 0x1c9625f87248c7b 0x123a175c2eb0eb5 0x189c20684650476))))))))) (q (q (q (q (q (q (q (q (w 0x123e2758c7e8477 0x22ea21ac7f90869 0x202634985df0c92 0x22ee0a7824d16a9) (w 0x1ffa464c5f517ad 0x21e22afc4950abe 0x1faa43cc3f30a0a 0x4243ad47eb89be)) (q (w 0x24be06b875a8213 0x1a5242cc40310b1 0x1d6a49dc5c51692 0x13545324941934e) (w 0x252e16489009287 0x1f461d184f90fa1 0x142a12fc25f0eb5 0x17bc358494d8912))) (q (q (w 0x254e3cf8822929f 0x260a06bc0d70ab5 0x4fc3b9455b8bea 0x2b740ea82028ee7) (w 0x80e1628787066a 0x1d6a17ac2f50eb5 0x9f43ad416f82de 0xa06140875a84fb)) (q (w 0x1d6a148c2910eb5 0xba43ad427f84fe 0xa0e141875a85d3 0x1d6a13dc27b0eb5) (w 0x34c3ad47878fce 0x346068875a81a7 0x1d6a06cc0d90eb5 0x187c3ad46198c32)))) (q (q (q (w 0x1896312875a8c3f 0x1d6a311c6230eb5 0x96c3ad417582ea 0x97612e875a84b7) (w 0x1d6a0bbc1770eb5 0x9940c0417b82f6 0x1f9e423875a8303 0x1d6a423c8cf0eb5)) (q (w 0xb8c3ad47f38fe6 0x233e4d0875a85c7 0x1d6a471c8e30eb5 0x268c3ad42e585ca) (w 0x846108875a92ab 0xc024abc9870eb5 0x2a643ad430184ca 0x256e53d875a92b3))) (q (q (w 0x1d6a403c8070eb5 0xf0c3ad4965941a 0x112e225875a8787 0x1d6a4b3cacb0eb5) (w 0x26ec3ad486190c2 0x25c64d5875a92df 0x1d6a4bdcabb0eb5 0x276c3ad497f96fa)) (q (w 0x258e4b1875a9307 0x1d6a4c3cabf0eb5 0x99462643f787ee 0x2646650875a9317) (w 0x1d6a4c7c98f0eb5 0x99416d42318462 0x336066875a85b7 0x1d6a047c08f0eb5))))) (q (q (q (q (w 0x14cc3ad422f845e 0x1b6036875a8a67 0x1d6a4afc95f0eb5 0x9940f44885910a) (w 0x264e555875a83d3 0x1d6a3c5c2650f15 0x99413c41ab8356 0x7260e4875a84f3)) (q (w 0x1d6a4caca730eb5 0x99452745458a8a 0x145e28b875a9343 0x1d6a2d4c5a90eb5) (w 0x20a43ad49a3974a 0x1f1e13287c69053 0x1d6a35dc6bb0eb5 0x68c3ad40af815e))) (q (q (w 0xc8e191875a8347 0x1d6a00ac0150eb5 0x99406d417f82fe 0x996274875a81b7) (w 0x1d6a274c7910eb5 0x1b143ad47818f02 0x1e4644e875a8d8b 0x1d6a06ec0dd0eb5)) (q (w 0x35c3ad480f901e 0xd5c42e816881af 0x1eec20687b882d3 0x1d6e251891886af) (w 0x1bbe06386ef04ed 0x21123dcc15d04ed 0x1724302860b150a 0xdf61be84fb00ce)))) (q (q (q (w 0x6aa305c3bd0749 0x84c04d41ab8a66 0x82e17181510416 0x118420c86210869) (w 0x2cac0568b4c886b 0x13d431884191016 0x1c9a422c46108be 0x12bc3674727857a)) (q (w 0x192c63144af89e2 0x197c27c869290bb 0x76c645489d8c62 0x76e0ae82d30362) (w 0x2c444058b41183d 0x269e016876a9233 0x34b23bdc8f90ef5 0x294c39048f982ba))) (q (q (w 0xecc2cc49ab869e 0xfd426987069367 0x22f24dcc50f0a16 0x1bec5ca471b8e36) (w 0x1bee24a894b0592 0x1d2a4a5c13d0ee9 0x58c4d949bb8282 0x26ce0e28ca31966)) (q (w 0x51a1edc3db0315 0x50c3a241478916 0x26f642586948917 0xe924e1c4b10749) (w 0x14c2eb441b8836 0x17fe2ff8a948baf 0x30a4e2c1a30511 0x13444a640c389ae)))))) (q (q (q (q (q (w 0x190441d885289a3 0x1ca43968a810d46 0x136e336859909b6 0x2b0a41dc4df13f9) (w 0xf3c5d54853898a 0x19cc326850f1152 0x12145da464d893a 0x119e23387b29153)) (q (w 0x30e40c385c30a61 0x61a298c6170c4e 0x78426d41878c4e 0x125463383ad052a) (w 0xa5632587e917c2 0x136e03980d30245 0x119431e841f0705 0x31430743838c56))) (q (q (w 0x24342f78796883f 0xdd465a463d818a 0x1ab441e8411072e 0x1d242cc8433085a) (w 0x29da2ccc57118ce 0x1d26540864307b2 0xe723cbc30d1065 0x331a3d9c4e509da)) (q (w 0x225a486ca0903f2 0xe8c1c14897828a 0x5ec4784383881a 0xe8e2da89b482f7) (w 0x137626984dd112d 0x2e523c4c3630f11 0x125416481c704b2 0x20c3688680838f)))) (q (q (q (w 0x5a212cc4c1066e 0x25ac4f74169818e 0xe9425a84f90d02 0x12d60128a551086) (w 0x1c820eec1e103b9 0x21e41bd41e190aa 0x2dc29a87030bca 0x1b462498a0f0dda)) (q (w 0xdbc2cd83630e55 0xfcc2f2838f0a6a 0xdbe24986d107aa 0x10c4164840f141d) (w 0x2364507443193ba 0x283a368c40f084e 0x10b450e85f108e6 0x10c4136826b0da2))) (q (q (w 0xf342ea41df83be 0x9ac53043cd872e 0x260a135c52f0cce 0x1f52218c4a31476) (w 0x12f442044738afa 0x14be16d875e897b 0x251a2eac34f0ec9 0x14cc1454667904a)) (q (w 0x1daa368c25b0c66 0x1d2453f47038e1a 0x1c4c37e83168e1b 0x139c1eb46fd8e16) (w 0x1db21ebc3d10b66 0x1c0dc47038e06 0x199a381c4410e06 0xf74333c08f07ee))))) (q (q (q (q (w 0xf7612d86a1015e 0xe72333c25b0ccd 0x27a417d864114ca 0x142a389c6e30dca) (w 0x137c07e84850b6e 0xc6c3b6801d0ec6 0x29ac489472b9a36 0x25843b647d58c72)) (q (w 0x2106395876b0636 0x8c16a886b086d 0x205c0b883f7004e 0xc6c3b6864b062a) (w 0x9e230872b0ed6 0x5c628c85110bbd 0x12ac62986cd0a2d 0xe441d285490692))) (q (q (w 0xfc420183fd07be 0x1bc383873702e2 0x8dc051874510fa 0x9c3ac89b50b62) (w 0x156428d83690eae 0x210426684ed09ca 0x3a40758287001e 0x106423085770faa)) (q (w 0x1d9418a83030c72 0x1cac3b5831b0eda 0x28e4ba8760804f 0xc6c3b68303004e) (w 0x1d8a013c72b0ed6 0x1da40138171920e 0x1dac18d876d0606 0x23843b140278e56)))) (q (q (q (w 0x9c41b87470ec2 0x1dac18d876d0606 0x23fc2ed40278e56 0x1db411b85a10afe) (w 0x118437c85588723 0x1d841fe86390832 0x16c426684eb0bbe 0x8dc2d089b50fd2)) (q (w 0x1dac01383910eda 0xc0c18a8d1b0e56 0x1db418181710636 0x9e395876b0636) (w 0xc6c3b6855f0ebd 0x5c6395876b004e 0x28ec18ac03f0ead 0x1d7c39581a30ed6))) (q (q (w 0x5c60b88763004e 0x1d9c155848f0ec1 0x1a0c3ac42ab881a 0x1b2155c7570556) (w 0xfc15582dd002a 0x1d943af840d0c5a 0x1d5c49286c4802b 0x26ac39a406d807e)) (q (w 0x1da4036875e8557 0x563b2864b002a 0x5c400a855f0ec5 0x1cac3b580270ebe) (w 0x5618d83190eda 0x88c1fd834f06f5 0x1bb443987050e2a 0x13b427285930e16))))))) (q (q (q (q (q (q (w 0x15dc3f489b518ce 0x15243f587630012 0x9e00a875d0606 0x17c436e80a5085d) (w 0xaf436f895108ee 0x16d42c985950592 0x1fa44da8c670ffe 0xc0c01387670a4a)) (q (w 0x9e32580150eba 0x10240d3858f0bb9 0x164410e8745045a 0x29343cf832d0282) (w 0xe7437b86e90e4e 0x16cc2da83c70dda 0x270429289b50b62 0x1d7431d83030ece))) (q (q (w 0x1d8c246849f0a5a 0x21441bd406d892a 0x21cc3828223069e 0x1fa44da83d9197e) (w 0x2403685490aee 0x125424f848d0ec6 0x543ae8303004e 0x152430880ae804f)) (q (w 0x2963cf85f880db 0x1c9c36f872f0b31 0x2a02111c2bd0cda 0x88c3ff8055093e) (w 0x1a2c2d985b5014a 0x1d9c32588330d1a 0xc0c013876500da 0x9fa013c0150eba)))) (q (q (q (w 0x1d5c12d8625125e 0x19cc15b82cf0592 0x1d7c32580150eba 0x4243b1406d804e) (w 0x1d5c38182d70ec2 0x1d7416782c9057a 0x4f425342238d0e 0xcbc64583b30a0e)) (q (w 0x16cc03684710446 0xc0c3f489b51066 0x1d7c32580150eba 0x21d43ac406d804e) (w 0x2824102866712ca 0x1d5c5418761125e 0xaf416687030c4a 0xf6430882b7059e))) (q (q (w 0x1d743f489b50d6a 0x8163b3864b0d0e 0x88e38183dd0ec1 0x88a116c5770ec9) (w 0x1d7c03682050c22 0x543ae8303004e 0x8bc3ac40278d0e 0x286c215873e80db)) (q (w 0x15f43ac4205857a 0x1db4350822d13a2 0x12144044223804e 0x86435b822f89ee) (w 0x23f404e80430112 0x1d8c3a2840900ee 0x4ec0a28141043a 0x2ea43ab832f065a))))) (q (q (q (q (w 0x86411781228633 0x27402180cd0112 0x1d8c204812391fa 0x1d5c03b813b028a) (w 0x10240a88122845f 0x26e2091c75700ee 0x2b44415437b95a2 0xc3b043918f0a)) (q (w 0x259c066875f104a 0x96c3ab83210a66 0xdec24c839087bb 0xccc3b18a8d043e) (w 0x1d1406f822f0246 0xadc15e87590f36 0xc0c5d4831907ba 0xc8431980150eba))) (q (q (w 0x88c42581d3063e 0xc62091c0270eda 0xc8442581230592 0xc0c013876d0c66) (w 0x46a013c0150eba 0x40c00f85df03e2 0x10c00580690432 0x102403b88fd013a)) (q (w 0x4f43b18757095e 0x2e06f813b028a 0x102423280310a3d 0x1da43b180a302a2) (w 0x28e2b680b68063 0xe3c00880391829 0x125c3ab4011872e 0x2de24a88d48073)))) (q (q (q (w 0xb63df802d0f91 0x1d62081c4ef0905 0x192448f41239876 0x1e9425687c915e2) (w 0x13044a54223803a 0x743d28223045f 0x87443b4223899a 0x7449487a48633)) (q (w 0xdee15b84ad0f92 0xdec20182230a39 0xfa406f89ba8447 0x196c32e8223074a) (w 0x167400e87a515e2 0x1e941bd822f06f6 0x743d28299003a 0x177a111c4ad0f92))) (q (q (w 0xc3418c822f93ae 0x19243ba83fd027a 0x207c4b984c1052e 0x12b42ce87c90446) (w 0x1d62111c01d0f4a 0x9243ac41c18382 0x5de0bb87588493 0x9fa14cc25d0569)) (q (w 0x1d6215ac5f50c12 0xf4460543198b16 0x15cc001437b89ce 0xf462c68758872f) (w 0x22e21eec5a10bbd 0x153c2de83ed1302 0x13ec1bc43e98afe 0xbbc0ac834487ef)))))) (q (q (q (q (q (w 0x169c2ef8407067e 0x6846678be687f7 0x181c30483fb1106 0x18bc34a85f50c0a) (w 0x22741fb83a51302 0xde618d83790b7a 0x16bc19f43f787d2 0x26041cf83e10bbe)) (q (w 0x16f418d8a410566 0x10343e783f706f2 0x1a5432f8a4109fa 0xde42de862f0636) (w 0x1a5419883bc8567 0x109c0f087348663 0x7865fa834f113e 0x62a1bcc24303e9))) (q (q (w 0x11a441c8d1b1236 0xf6454140fd81fa 0x15dc11187c28317 0x224c01b81b6873f) (w 0xf141d2403782c6 0x5c15443c588fa 0x1dac08380cc802f 0x65417141078172)) (q (w 0x2312154c25b0516 0x13c427b83a5080a 0x69410a82130d32 0x18cc12d8293161e) (w 0x8541908ab2842b 0x8563ab863304b6 0x1da43f981e31351 0x212c01382f500ee)))) (q (q (q (w 0xe920f1c63304b6 0x3e459184091116 0x24c45b81d10532 0x11c026819f05c6) (w 0x96c10a81e30526 0x265a049c7570c66 0x1fd40e5820f0902 0x101406b811d0fee)) (q (w 0x24bc25d800d0122 0x1e43fa86ce801b 0x12ec469800d012a 0x212c18f800a801b) (w 0x1d7c004876912e2 0x12c0228761001a 0x1d14049875701d6 0x4f43438b290282))) (q (q (w 0x2e09d81450ec6 0xbd403b878d0ca5 0x144c105400d839a 0x217c145827f08ba) (w 0x246425863304b6 0xfba04ac4090129 0x1841ff84f70b9a 0x47c5a582e3074a)) (q (w 0x243af84bb019e 0x2c405980910ed2 0x1d7a030c0e90ec2 0x186431287690012) (w 0x3c074876100c2 0x18604a807900e6 0x246141836505c5 0x13d404885f50d2d))))) (q (q (q (q (w 0x1a449f80730042 0x1d8c319825b00c2 0xe92030c00d1096 0x21e32f88b7010e) (w 0x24fc03d84f5132e 0x21c3fa899680f7 0x1ec00780b11702 0x33400680610432)) (q (w 0x1d8c09d80930016 0x1d5c0a286871652 0x2e0a08745027a 0x74400780b10531) (w 0x6540068787056a 0x14cc36882910552 0x363ab8633019a 0x212c11e816f0d35))) (q (q (w 0x340cc80630516 0x4f40a087450016 0x2e319813b04b6 0xbd4570881b0fe9) (w 0x1814425831f0d26 0x1440298567107e 0x4ec2de866301da 0x9ea006c00b0c66)) (q (w 0xc8442582e30fda 0x172427b869c80a7 0x25ec08f85f50d96 0xe945c0854c80c3) (w 0x172c34c84f109ee 0x6ac029806105c6 0x96c00680ad0162 0x2c05786330276)))) (q (q (q (w 0x198434e400d93f2 0x46c365847f0b92 0x1a62029c07309b6 0x9c02982e30b96) (w 0x3c59480cd0e8a 0x1a1c09d81410ed2 0x140c005840d0c66 0x4f407580e909ea)) (q (w 0x1d8a006c00d13f2 0x360068053828a 0x18625d86250391 0x243b084f51481) (w 0x68417180610ebe 0x1da459480270526 0x1a1c09d825b0a06 0x23c057840d0c66))) (q (q (w 0x27e4082800b001a 0x5141c0400b80a6 0x18643168230801b 0xb8c109836480c3) (w 0x82a031c07311ee 0x260c24284db0812 0x255c3b2875f00c6 0xa2c07480eb001e)) (q (w 0x1f9c3b580270522 0x5043a2813b04b6 0x1c0c3b081090c72 0x18e02983250016) (w 0x24f43b5898f10c1 0x3340758291004e 0x1c0c3b0863900c6 0x414005832500a6)))))))) (q (q (q (q (q (q (q (w 0x1ce4cf89a680c7 0x334075807b8ec2 0x1db43af861904fe 0x96c4b381050ed2) (w 0x21e005806305c6 0x4144c980310ed5 0x21a018c30d0a06 0x12c0228971041a)) (q (w 0x14c3b687690062 0x153409d800b00c6 0x26c58489fa8063 0x1340cc87f30812) (w 0x34c06682e3008e 0x18b4030828f0422 0x2c09d825b0ed2 0xc40298063020a))) (q (q (w 0x1f2a005c9f90a9a 0xdea018c593075e 0x22841e2404786d6 0x212c4018959102a) (w 0x1dba025c61f0c66 0x2a7a026c7590c2e 0x1d62030ca4b09a2 0x25fc3ac4063986e)) (q (w 0x23e26387f0810f 0x201a048cbfb0eb1 0xeac4d34093890a 0x26e31887d0812b) (w 0x61a056c4071175 0x53c11a40b18c26 0x33e30d88128167 0x2a205ec25b0179)))) (q (q (q (w 0x18cc4de40a98842 0x1262f9804881a7 0xa7a06bc1ff1219 0x125442840ed8ad6) (w 0x46e300888081f3 0xf3208ec64b0941 0xddc1eb411f8aee 0x50622b83ea827b)) (q (w 0x17d447188cb0569 0x8fc3ac41878c12 0x5be0b78758833f 0x1d620d5c2470eb1) (w 0x16043ac41c98b12 0x78e2c28758839b 0x1d62105c24b0eb1 0x1943ac420d8466))) (q (q (w 0x5d60ba875880cb 0x1d620cac1950eb1 0x66c3ac4197832e 0x5ce0b987588337) (w 0x1d620bcc1790eb1 0x6f43ac41998332 0x6ee0dd8758837b 0x6920dfc1bf0eb1)) (q (w 0x69c0c241a5834e 0x6060d38180830b 0x1a2107c1a7049d 0x68c1484069834e) (w 0xb4c47c8c8a8347 0x84e24489e4834f 0x150c29e81ed0301 0x8560cd856283db))))) (q (q (q (q (w 0x14ea118c249037d 0xc6c1ed42338b6a 0x18cc4d8828a846b 0x32435f8010847b) (w 0x2e540b280a7059e 0x1c8455088bf1112 0x3265698495069e 0x22fa11fc34f0555)) (q (w 0x12543908b9504da 0x18dc10a4247869e 0x92e1e88644842b 0xd12127c86d0a81) (w 0x1543a642838492 0x3a14cc50f079e 0x1d9a010c021103a 0x10a4353429f881a))) (q (q (w 0xaa60b18bf3084a 0xaae0cf820d03a1 0xe9215ac19b12d9 0x11942e9895d0706) (w 0xdae232838886cb 0xdde2cf835b0a81 0x10e04e80430131 0x1daa00fc01f00d1)) (q (w 0x18340f3406b80d6 0x38c144828f0606 0x27631b819b0e22 0x394000805d1331) (w 0x12dc1d240018daa 0xc3430840e58956 0x664075828883cf 0x13141ad843686f7)))) (q (q (q (w 0xeae57b8b028703 0x9fa1e6cb1d1341 0xf3e3128439134a 0x2cda006c20b0019) (w 0x106431580eb08b6 0x35400743d78e46 0xeaa1edc923083a 0x17ac1cd43ab8832)) (q (w 0x1b64275816c8737 0xf86653883d073a 0x6fe0cd81e3037d 0x1cfa1f5c5791125) (w 0xf4c22243ef8582 0x26244c243d3888e 0x4b21fbc6090312 0x4b64bb87e5026a))) (q (q (w 0x6f209ac3b30c85 0xe8a1fdc28b03ca 0x152c0d743a38616 0x332c1a041af836e) (w 0x254434588011582 0x14da1a0c64b0a4a 0x19f21ffc59502ce 0x65405e44058c62)) (q (w 0x24ea05ec2e905ba 0x2ee433d82e50776 0x107630f86590b46 0x58c06284970d4d) (w 0x78c155860a884b 0xc7c4088771084a 0x1e8c20e8bbf0b7a 0x227401287a9158e)))))) (q (q (q (q (q (w 0x6f2213c6310b7a 0x5bc13e442982de 0x2034024860905d2 0x18c42e184fb0d26) (w 0x17140ca823c85d3 0x132c1e08138847b 0x183c35382b702b6 0x3143ec859d0c36)) (q (w 0x3162118425092e 0x4e60f181970cd5 0xd241d288310791 0x23745f48be2832f) (w 0xab430282ab0a7a 0x186c2ce881f15e2 0x148c54442ad8392 0x78c2e08139041a))) (q (q (w 0x19e410785de841b 0x225446e420f8b9e 0xbe01781808783 0x67c2f1418188f2) (w 0x107a212c1c90b42 0x150220fc77d0e76 0x2d7221bc1c902ee 0x111631884f5033a)) (q (w 0x10de3fc859f086d 0x266c400887101d9 0x28ac457886e81db 0xd7c2ad44478b7a) (w 0x11120bec5ad02fa 0x11842ac869907ca 0x30721afc4f50832 0x197c1d2445782a6)))) (q (q (q (w 0x18c427a8b230d2e 0x17841ee8b5a88b7 0x1ec21eec3fd0b86 0xef403f447182a6) (w 0x198c0f182491456 0x169c2ef407f8b7a 0xb6c3ad44778806 0x11f63b5875f0eae)) (q (w 0x3c07585d71835 0x169c2f18b5b02fa 0x2a4303860911e2 0x100c31984f51292) (w 0x2d418d8b23074a 0x211c0b78d1a8153 0x2d612480bd067e 0x186c2d581730a7d))) (q (q (w 0x66407584e882fb 0x4de09b87a288ff 0xb2424a82990a15 0x12e4aa804a8533) (w 0x26c1d288110ead 0x335c0018761004a 0xe92240c63b08de 0x9404d8483883a)) (q (w 0x256c025448f8c62 0x120424787608097 0x1206001863b08de 0x120402982990ed5) (w 0x1e7426e87668533 0x1dac00584950a16 0x26da14cc4810532 0x109410b8ae5099a))))) (q (q (q (q (w 0xe9426483bb068e 0x1964575833b004a 0x26c31889c10ad2 0x26c2b887c48137) (w 0x15a437d8515134e 0xa74321409b9382 0x44c0ec83b503f6 0xd1c08a832f066a)) (q (w 0x65405c82e3016e 0x1b41fd8087056e 0x15dc2b4800b04b6 0x44e24a89c102ee) (w 0x26c318848f0a2a 0xb0a08ac63b08de 0x18cc08941d98ae2 0x26c08a81d90a2a))) (q (q (w 0x26e31d846f0532 0xcbc0fd8a570721 0x45654089528227 0x116204dc09b0ebd) (w 0x26c3ae41d987e6 0x4ac189409b8ec6 0x21c15b81068257 0xe92083c47f00da)) (q (w 0xefc3ab41fb90b2 0x20c2d2830304b2 0xefa10bc8f10ed6 0x85c04d42598606) (w 0x6e60dc876a8533 0xa5c34042998532 0x215a14ec0250b4a 0x17141d281d1055e)))) (q (q (q (w 0xcdc01284bd053a 0x9ac4ee429d8106 0x19cc56e876505b2 0x1f43248425032e) (w 0xe8420185a7097e 0x1d5c591845b0d2e 0x18c427a82c9004e 0xa643b388f11476)) (q (w 0x4bc47841978136 0x243b0809b032e 0x25643b5412f8136 0x4bc04d84f5032f) (w 0x1b14066878084d7 0x41c01387650d2e 0x13d423f86650c62 0x4bc04d88f102de))) (q (q (w 0x243b0412f84d6 0x1d7c04d812f04d7 0x101411a409b8eba 0xb7a097c6310ed6) (w 0x1d5c18d8235047a 0x18c4161ca3b0533 0x2644083876485b3 0x26c09782d90cca)) (q (w 0x743b541078ec6 0x18c4161812e85b3 0x244404d412f8136 0x1d7c08384f5025e) (w 0x26c41a87608137 0x9414b409b8ebe 0xe9412d8132820f 0x12e025876a825f))))))) (q (q (q (q (q (w 0x18ec3bd87990009 0xa1c0f281ba800b 0x6ae0d58bd083cb 0xa1e3ab8a3b0ed5) (w 0xb0e3d482470f5d 0x279a16fc0cf15d5 0xcc2171c09b0336 0x22741d283bd001a)) (q (w 0x18bc3b58659004a 0x3604d81e30b7a 0x151c2ff845316cd 0x66c01385650ac2) (w 0x78c2de862f001a 0x242c4f3400d8136 0xe9219dc09b0627 0x942138347913a))) (q (q (w 0x15dc12385bd0f5e 0x343d3833b0f52 0x218c261400d8136 0x17842ed8401078a) (w 0x834088874b0416 0x13343e1834f0aee 0x1f045df887b05be 0x16f431789a70ed6)) (q (w 0x1bea088c09b03c6 0x1ff43b2420b83c6 0x44404d820b0ec2 0xc1718b6a8223) (w 0x44600681110f82 0x4dc2bb83130f51 0x3604d800d0222 0x181422380671031)))) (q (q (q (w 0x19e33184f512f2 0x34c3fa819f08ed 0x66c2b086050d26 0x340f185bd0c5e) (w 0xdf41d2400d8136 0x25e2069c5bd113a 0x19bc2848649099a 0xfc42c8876b092a)) (q (w 0xacc51585db126a 0x26c12485bd03c6 0x26c006807f001a 0x16441a487ee801b) (w 0x5dc311853f0a86 0x10741a341118a52 0x9741404137804a 0x188c09c86c303a2))) (q (q (w 0x78c294880f02ee 0x5d41fd8846833f 0x11fc2b0800f0bee 0x78c12d819b103a) (w 0x3404d862f0b7a 0x4460e681108417 0x1f0a025c00d0095 0x125408889151322)) (q (w 0x12c105809b001a 0x2bc4c887a88223 0x3404d804b0222 0xc0578b6a8097) (w 0x26c105804b0f82 0x96c15a404b801a 0x78c1de80d28223 0x28ca069c2490b7a))))) (q (q (q (q (w 0x164424a8677056e 0xacc4b785db0ed6 0x12c12485bd03c6 0x12e006809b0c5e) (w 0x67a0e6ca790905 0x484002419f8c5e 0x18ec05f83310276 0x100c2ec85910012)) (q (w 0x1bcc0f982af054e 0x111c2ec82ab1182 0xe9420183bd115e 0x7343b5819f1166) (w 0x16f40f1866300ce 0x12c006809b0c5e 0x1d7c04d804b00fe 0x212c1558428800b))) (q (q (w 0x96c0cd8b87063e 0x24ac197400d83c6 0x63c239404b8666 0x26e1b1873c80ff) (w 0x2fe160864f17c1 0x114435288ed0dbd 0x67e68f8cd48243 0x1c1a0e6c7310721)) (q (w 0x7ce4f9808d15a2 0x584063801311bd 0x1d8c0a281f28027 0x82e18283090dc6) (w 0xcd212ec57d0009 0xa9e1628763028a 0xcd428582b70125 0x25642668763028a)))) (q (q (q (w 0x24e10582a70ed6 0x18c45df81fd0eb9 0x7f63b589a70ec2 0x7f2105c4b50eed) (w 0x1bc2049c3030126 0x1b8c3ce8ba10426 0xc240a28335059a 0xa9e3b18093060a)) (q (w 0x260437988c70685 0x5740ec8a80855f 0x2a2c33b82570762 0xd42159c495172a) (w 0x10cc20781d908e6 0x8040d8826d17a6 0xacc16982c10256 0x4aa15ac49508a2))) (w 0x1bac651820105a6 0x125415a81631126 0x4ae00286870afa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,119989724978938122053525545),(1,66527433515093),(2,140201960611880),(3,139102516093015),(4,123703179010133),(5,4362502177),(6,140203235115048),(8,31435023095305515913355282),(9,3837305602440192925701),(10,1581247),(11,3099219652964123844614),(13,8781695140107338227888),(14,16980385985),(15,81922811281449),(16,968365190423847046),(18,140204712845519),(19,12818817145),(20,702631367368253493),(21,139103590424628),(22,1144053407936053374),(23,887303695665373225),(24,4612235524109293625421),(27,727940178934704265738620092457),(28,85768417288277),(29,57180846399558),(30,139104865656919),(31,15101075613),(32,1139534415481471191),(33,7674638256168252833927),(35,4949452701289053853514785641652303),(36,9408942985959314227415),(37,14905261979621514354720),(38,136903627808808),(39,15436669071),(41,15032918049),(42,68725852823612),(43,14610393316863263375389),(48,21104030036372685446239567487525290016),(49,16711983144),(50,79723788017704),(51,1148545463832289495),(52,75325540171817),(53,68177841807444),(54,125906698272808),(55,563005483926134801),(56,468410098126192657),(57,69824827531329),(61,117656267694145),(63,544992182982221831),(64,562985690569449504),(65,1148557008301646014),(66,140204712960213),(67,125904013918248),(69,69827377356839),(70,53332018831392),(71,9335011875782755852436),(72,139104933036072),(73,9408848352083828006960),(74,572010484829167648),(77,982950083080106754056984248324),(78,1040401339219894312),(81,59380540940373),(82,309521886043722883689515171884),(84,631424381922875749240390680617),(86,923344037020311688),(87,15504023604),(88,1148557009912316124),(89,12953297041),(90,1108019661704167464),(91,563009333559468052),(94,1107991623889223720),(95,563003285439995957),(97,38388006895679900590964765),(98,42208120870445093193144868982560727069),(100,309516445619334247870114463785),(102,81922609283100),(103,1139537714687484116),(104,117107988783156),(105,1148544913002471464),(107,572014334193311791),(108,117107988668468),(109,85771907293237),(110,139102986444852),(111,12483698833),(112,468429892288651341),(114,123709890928846),(118,2555883222985489329609869976092716),(120,140200685994144),(123,314474552304838721562902642716),(124,4612104899927413997584),(125,562979093835259945),(126,626472017819387300834381889714),(127,15053106167432971141196),(128,2535529008627654552108231844962350),(129,74055008477141535223668893),(131,1148557008301695191),(132,1013428127953821748),(134,572025874367619093),(135,418870503634346005),(136,1148544911524921384),(137,309514329076668589650536136736),(138,309515236287600690278607208492),(139,1139534415682822360),(141,9408911450314413629510),(142,572025876515356719),(143,4464566976134622248968),(144,309512818251381413798393987076),(145,16980582440),(148,563000536124137532),(149,42373442546001751009378329577604423728),(150,463918595878428732),(151,626472017819337758490574290996),(152,17114579116),(153,76473634987712128990503090),(154,4021840619162602684460),(155,9408979023553499947060),(156,1108012517094187048),(158,572025879065714767),(160,534854476883351222128501760041),(163,29319882571365127322697757),(165,140203303690433),(166,123153691680853),(175,292763115857379348),(180,55531041890309),(181,247606143699950350403966746630),(182,10847153946333620658216),(183,95118829191208),(184,15369511103),(185,125905692565544),(186,90718635196456),(187,125905154768936),(188,125905155432488),(189,9408870925616027050036),(190,9335097462319832473640),(191,8449626711987856973876),(192,5132024103121443125865275728502825),(193,563003285574262813),(194,1026915284114505769),(195,138000387440692),(197,4095636603756207259692),(200,18112841068213528822707608410265026566),(202,11745419304),(203,140202631725108),(204,11208286248),(205,15503515688),(206,9408852906269715611783),(207,3837337145229770563589),(209,1108011415367761972),(210,1035923583015108649),(211,38388006927186405009727496),(212,27203708975713964821717033),(213,7121298999745717608488),(215,3800349061148741763080),(220,14363033724),(221,792724804889280552),(222,1044931881714614312),(223,127005405282344),(224,1044931881580167208),(227,4612140935321771057205),(228,15638241320),(230,4612122899480167415840),(231,1067409743313969188),(236,6510313551),(237,38388006927186405009727526),(238,468429891147636781),(239,18112780208601387838662921077018501157),(240,76469022671121025300078633),(241,15638257704),(242,7047507506656709771304),(243,572025878998425653),(244,42041825443641699967257067564167249973),(245,13503588686185123004494),(246,604184865318429929678664278057),(249,222657614880800),(253,9335065933273613664462),(254,1148522366906310720),(257,562985691106353184),(258,4612068862333228113973),(259,468430990793498671),(260,136904567431383),(261,9408979013656350851100),(262,74357461090248864230309928),(263,345768926414258358594878222341092171448361),(264,135251675496500),(265,68725987041312),(266,1044962122311188520),(267,9408852905713851703349),(268,16040190086),(269,117657878831238),(273,1139536614907363414),(275,103916332499085),(276,81372182478900),(278,15301812329),(279,8707800048278948495422),(280,1044941227563221032),(281,4686022491058282971183),(282,1148553160346312892),(283,12953534641),(284,3099219652963989602310),(285,1148554809748234455),(286,140200484659240),(287,37782769240634788462010404),(288,106115489857681),(290,1139547611433074904),(291,4612154448320481894453),(292,12953460776),(293,16711876648),(295,70126147029229946549542972),(299,563000534983155748),(300,105007722962973),(301,1466420),(302,140201960611945),(303,12013690932),(306,1031441424602669108),(309,123709420413013),(316,139095066730549),(317,103365100077108),(318,1098981675118133300),(319,1098981675118002228),(320,1098976176620339252),(321,106115624075304),(322,9076901548644090290263),(323,138548934778933),(324,12752044182),(328,135252682129460),(330,4686035999657739141205),(331,139103322218702),(332,9408947489556993998876),(333,4612109407376003186714),(334,1148557008301646012),(335,2039910),(336,1099008066954502340),(337,76472675126447617643716628),(339,9408848330642009088048),(340,36573806527532013881565225),(341,12483698728),(342,9335083949321524772904),(343,77077544265493856125952092),(344,1044962122311327879),(345,37782621648667800745975849),(349,571992889958408224),(351,1819487788119474205),(353,623990695655567844409849937973),(355,382843356084346909),(357,572025878663061551),(363,314474553005990655443782287404),(364,15101075580),(365,85767611654165),(366,106115557081140),(368,139103724937380),(370,139100905914420),(371,139100905914525),(372,631418941240133608950915825704),(373,106115556941876),(374,8449599695888791928980),(376,51133398310982),(378,103915459944500),(379,32946770778245046251143196),(380,38084963802053049397657676),(381,53331481591837),(382,85768417280087),(383,9408969986661927780404),(384,1135011021691519029),(394,15101075484),(395,97926828761958442332684358),(396,1121531562515169320),(398,1148555360443310255),(401,9076897068137361604660),(411,1148557009174143191),(412,468430992672677956),(414,2109618216107587199033608698953798),(416,2576175536109455283082613892792364),(424,3320796782121629925382),(427,116556286443604),(431,77078097834468498770403518),(432,8449599695888791535749),(433,1787975784867209222),(434,1121520017173307552),(435,9371972933319761895556),(437,1121520017039089871),(439,11602052034090598922057724543400923929888315244565),(441,1139547610023682263),(443,1044961021927202980),(444,8707732500884695056524),(445,118210251776040),(447,127008022872199),(448,8449581680390233628820),(449,136904298946775),(450,9408875429214580908166),(451,50583239294995),(452,1013430876934693071),(459,544992185599828009),(461,69825901387863),(462,224306412503116),(463,9335065928869056684118),(465,572025879065534511),(468,69827377619015),(469,74357424381469331945603206),(470,563017030140936269),(471,68727664648261),(475,69825901289537),(476,125358352932996),(480,1139538264443027620),(481,564567156693471044645457993780),(483,4686036001857030864941),(486,4949452702198146668771154420998197),(487,534854480019612990823908458548),(488,16712015912),(489,47834259382294),(490,4686022491057880162372),(491,628950013702551278729628917895),(493,76473745542069733964357766),(494,631424381922875744841203294249),(495,126457864577158),(496,314474552747736232913283891240),(497,77078245480472634096861318),(499,572025875709927444),(500,1148544913942167745),(501,4464566958540355608614),(502,1148544913942167758),(503,68723436593172),(507,631423775984019224051927801943),(509,74357498046828092725690408),(511,4612154448320548741165),(518,2040039),(525,117112150016204),(526,1148557009710850100),(527,76168082578369572420198453),(530,125908041441320),(536,563016480653484061),(538,69219305198682468769243342),(539,69219046912733641701752872),(541,9002984002601856114836),(543,1148557009912430812),(546,77077507516135194125549774),(549,9408960999258379182132),(552,50583239565331),(554,74357424422003927749927046),(555,1013431975707943069),(557,1148541614467678398),(558,140202632167596),(559,1148541614467752086),(563,140204444491989),(564,1139544860908855470),(565,135255165485222),(568,8301904132362797957277),(569,544961945942671367),(570,554003234286264407),(571,1071980420131061933),(572,9335097462319832858797),(574,138552693456949),(575,118206560108584),(581,9664471073),(589,122602459422802),(596,986394433817002141),(602,140204712845469),(606,139103322087612),(624,968378385436033159),(639,1121518367771648213),(640,2250741493063529701382),(655,8302007725051845279901),(659,140204444491991),(663,116558701961237),(664,1148557009912316117),(668,3837377684772436910085),(672,1062977070777794724),(674,140204713123892),(675,1071984270166614182),(679,140203236565190),(680,4464607518428148318249),(683,468430990793383983),(684,9076811516241478590662),(686,71335183677961896652873934),(687,69827377766485),(690,1148545463832068262),(698,463926292661051433),(705,11602063208964857975671800951727438177526618636332),(724,9408965511654300860468),(731,139101173719073),(732,127008962699471),(735,1044962121573064870),(744,563009333156831302),(746,15301517381),(747,1107994922492248199),(765,1134976931595821109),(766,1139548710005170348),(767,1148548762098712766),(769,572025876515299360),(775,414377898989232148),(776,4686036000755103023157),(778,609120301213415947555918561367),(780,16712114228),(783,16980549684),(785,16443547700),(786,16443416628),(788,3837377681477190721577),(798,9335083872345307652125),(800,1824027674583752780),(801,4021840609816753848364),(802,16712007896),(803,123315045737117300424278060),(806,4612122903329397538845),(810,309513120224685469469543284740),(811,468430991934496847),(817,140203236532443),(826,1121517267924459716),(832,139104060407996),(833,4612140928722553610269),(834,3837386693624248025165),(836,8523620369),(839,67625804152854),(844,140203706269886),(847,213856219611140),(848,15436030057),(849,213858904293420),(850,218254266122244),(851,414377898519330836),(852,222652312633348),(853,224851335888900),(854,68725181653069),(855,1139540462392582301),(856,563017027187785773),(857,1139536614571647133),(858,4686036000755103023164),(861,140200685658164),(862,9335178518306226675765),(864,238715522013962260),(867,16711983230),(868,9002997515050206601364),(869,123709890871453),(871,1013431976714281105),(876,3350823),(877,216057927548972),(879,217707194990636),(880,213861052039244),(881,222105241501740),(882,224854020571180),(883,2361444477154332344336),(885,4612140932571314167849),(887,46733271146501),(889,140204511649982),(890,3837386691973973835783),(893,70126146709437536547643445),(894,2109618215805171263175116624281616),(895,3318085),(899,222657145061452),(900,131406002446473),(902,21103969156959247079961815770043105324),(903,85770296336469),(905,38386973702348846057914397),(907,35738154770449),(908,1139544860908699805),(909,76473745600614874080878657),(910,21104030004188359786749591658854465580),(911,4612172464368527310884),(912,468429892758446116),(914,1013428677172764817),(915,1842040971433844782),(920,68725986926624),(921,16711876821),(922,3837377668281373466665),(925,1134992872366907445),(928,3763342978061292322820),(929,1044961022732509295),(931,16711950549),(932,2576135920818977133846715372519468),(938,2040037),(953,954848889419759649),(961,123709488275616),(964,14647129172425581174790),(965,7084410015748688412725),(967,1148545463832322223),(968,136905708339252),(969,117110941655092),(970,562985690300915729),(971,572025880340602925),(973,35738288988177),(974,563003285440143392),(975,68726725025851),(976,1135035214705164388),(985,224308895670348),(988,270245117720600596),(995,4949472509238775234855552806846517),(998,1099005318041018564),(1001,140204444524760),(1010,56631157776466),(1012,69827377741886),(1013,8523620417),(1020,1031444175731146949),(1021,38387379737914290452594750),(1022,66527232188501),(1023,69827377725500),(1025,1148557009576755388),(1026,869299194304897169),(1029,1139534415213011077),(1039,139103590645948),(1040,139104663568468),(1041,3320765255823988736044),(1043,1071986468787331217),(1044,117110606028852),(1046,9408979023552426246357),(1047,140200484683926),(1049,563017027993190445),(1051,16711868629),(1053,8523620411),(1054,572025879132741702),(1057,139101979771037),(1058,1148557008301646037),(1059,134153036398644),(1060,69827377741871),(1061,17114325164),(1062,138544975421525),(1063,139102985756733),(1065,64382863906313925882445969),(1068,1139534415682797773),(1069,110016861721360227189096492),(1070,38388006922695450907066412),(1074,1139534415682314385),(1075,454916894382956561),(1076,563017030140600349),(1077,121504424476732),(1081,4095636601008770613294),(1083,69823350833184),(1086,9664012297),(1087,468427692258238472),(1089,77078024051996352979517612),(1090,140204712976436),(1091,572010484829143110),(1094,463926291520200745),(1095,9224471042172615540923),(1096,995365343147515936),(1100,138001461330070),(1101,549493036112060435),(1102,140203706245335),(1103,454910295165706260),(1105,123314270987379752888311884),(1106,76472675329111253364154409),(1107,1139544860909068476),(1108,121504558489629),(1109,869299193498804257),(1110,3837386676580475330592),(1111,130857454665901),(1112,136904768676053),(1114,1121531562716561622),(1115,140204578291884),(1118,1139547610292060348),(1119,55531511914516),(1121,572025878662610973),(1124,1130524467044843668),(1126,139101174472756),(1127,140200685781044),(1128,2515276312909971341079932716826660),(1131,1040437073750261812),(1132,68725651431484),(1133,563000536661000252),(1134,1139538264443338916),(1136,572025878663061566),(1137,1098976177224319028),(1138,127558852821167),(1139,887265758219247657),(1140,110016271425549869557055508),(1141,436900846605959197),(1142,68725651234869),(1143,122606351818844),(1144,140202833797292),(1145,85770296074293),(1146,572025879400980509),(1149,12953321524),(1152,563000534983155732),(1153,572025878662783005),(1154,454896551270359060),(1155,69827377766462),(1156,9224480056518695886995),(1159,562985691106394148),(1160,140202632290356),(1161,9076811516241478590614),(1163,69825498677313),(1164,1139534415213011132),(1166,1013431975908450337),(1168,4612122915424361218089),(1171,65289853135170858488602665),(1172,69823350931488),(1174,4058752127208035762198),(1175,117108525670452),(1176,69823350874141),(1177,16980123808),(1179,1107976776321843251),(1180,136905708282069),(1182,139650863194285),(1183,14362534021),(1184,16711876660),(1185,53332153065504),(1186,468429892288282644),(1191,563017029201076269),(1192,38387490413869084560539692),(1196,140204712902708),(1197,140204712501300),(1199,1148557008301629492),(1200,105011884302430),(1201,139102516387892),(1203,959364588843016244),(1204,56631157776406),(1206,140200686010534),(1209,139105000005820),(1210,69827377684542),(1211,56630687973398),(1214,1040457422433992870),(1216,140203236270257),(1218,495453140528324646),(1219,117107988676660),(1221,864795044049289269),(1222,85768417058849),(1225,139097213927452),(1226,139102986289204),(1230,56631627538470),(1231,69827377684545),(1232,702644564997996597),(1233,136904298913844),(1235,8322211925),(1238,1139534415213011092),(1239,139101174472878),(1241,13429792686745225437225),(1242,69827377872958),(1243,1148553159809417388),(1247,68725987065885),(1249,1139532216055480524),(1250,1031430428681224244),(1253,1148541614803321039),(1257,1148557009576755407),(1262,382843355748802580),(1263,31131979875570177766735876),(1267,140203236565158),(1268,572010485097168925),(1269,572010485097603104),(1271,1148557008100319422),(1272,140204511576257),(1275,1148540514956067020),(1278,8523595835),(1281,68725651234845),(1282,9408965508355497582782),(1283,14429642884),(1284,69827176046639),(1285,69825296998447),(1287,4575283472122610548780),(1288,127006345150503),(1291,68725651152941),(1293,68725651284027),(1297,486445391383175204),(1299,468430992672809039),(1300,60480052568151),(1303,55531914207237),(1307,1071986468787429552),(1309,68725181423645),(1310,69825297129531),(1312,140203236507838),(1313,544992186538844167),(1314,9003002018100078477460),(1315,631406847849362325410199158806),(1318,572025876515348512),(1320,604181237950603200797040853126),(1322,140204712632477),(1323,68723839295520),(1330,53332622827552),(1331,1148555359436914878),(1338,3763397025106856566790),(1340,1148557009711014095),(1343,314473646016437503046470606892),(1344,4021840617514677665836),(1345,4095636594410358423596),(1347,127557308907629),(1349,68725584339004),(1350,1819489987478298665),(1355,648575525644173353),(1357,3099179116718851145732),(1358,604180029024783576819063898120),(1359,314465183056012789434441646124),(1360,68726255476821),(1362,1148553159809441964),(1366,9371981942711529709673),(1367,1121517267924459668),(1370,563003286043754525),(1376,69827377872990),(1379,140204712829133),(1380,137997098647612),(1383,130307430326404),(1384,6510207008),(1385,68726255427661),(1389,42374132388109497791028127430919815206),(1390,563017030878896181),(1397,140204712960220),(1399,16980582616),(1400,139105000005852),(1405,4686036011203013910615),(1411,9076653866057747701847),(1412,16712122597),(1413,17114800357),(1414,468429893161099300),(1417,106114617499709),(1419,563003285842878496),(1422,9003002018649834406021),(1423,9187469459386929922181),(1425,140202833731774),(1426,1139540462862344349),(1434,53330676531248),(1436,1139547610493419735),(1441,114905475432540),(1442,9408852908468806017232),(1453,1117020816129425449),(1455,69825498456124),(1457,1148557008301646017),(1469,8781713156154913759408),(1475,127006345150630),(1481,1842018980395655174),(1482,563003285440069692),(1484,563017029805056045),(1485,6510329873),(1487,468430992874053668),(1489,56630687997974),(1492,68723839320093),(1493,563003286044024861),(1494,103912372183072),(1496,3837386691973906481161),(1498,69825498677277),(1499,69825498619933),(1507,572025879535558743),(1512,7121298999746992775313),(1513,563003285440184340),(1519,136904768757975),(1523,1148522370530853014),(1527,544996034964398118),(1531,55531511930965),(1543,9408979022453182972082),(1545,563017029335531597),(1551,1139534415213011140),(1552,38386900045993434027507756),(1555,136903760986196),(1557,468430992672366599),(1560,16712007804),(1587,69827377856604),(1588,589329282504707858800415850583),(1590,69823350931504),(1596,572013783833829438),(1597,8117414157133615939717),(1598,31131795439656287464644612),(1599,56631157776469),(1605,69827377856572),(1606,572025878662881333),(1610,495453140528382039),(1611,56631157776435),(1613,454896551270432809),(1614,55531042127892),(1617,68723436593188),(1618,572024229798355023),(1619,69825901322327),(1620,14905261978522338271264),(1625,68726724976693),(1629,1819524072808636460),(1635,554003234286264358),(1643,436895897461628957),(1653,563017030409134125),(1655,55531176370196),(1672,139104127500494),(1677,12953575596),(1678,1107991623152009366)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755213 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7448888ef11f5 0xa9c0958201892a 0x27da049c7630126 0x18c44f78025083a) (w 0x125442d8b948257 0x125447480b6854f 0x19c424f8642816f 0x20c3b542b58ce6)) (q (w 0x243b080930606 0xd2454b42df8126 0x5fc1b682e38d9e 0x2943b287670eae) (w 0x19bc56e82cf090a 0xc141848643056a 0x247433940a5874e 0x294002417f866a))) (q (q (w 0x192430289b705be 0x197c1d286990b7a 0x2c8c27a86310d2e 0x1d9a052c0930606) (w 0xe1a189c66d0146 0x2fbc4ef84111136 0xc4c3b3819f0a4a 0x294201817f057a)) (q (w 0x197c2d885bd074a 0x13d434b86990c92 0x24c59180050c62 0x24a052c2df0606) (w 0x2a2052c0a504d6 0x1431d87af0486 0x244422b847c8153 0x1a5c32f83a50eba)))) (q (q (q (w 0x20c31884f51646 0x243b0830302ff 0x26da052c093014a 0x1d8416fc63109ea) (w 0x2412e80a503a6 0x1d8a049c3030126 0xb2400540a5966a 0x29604980a48627)) (q (w 0x10bc21985eb1761 0x6c40da8adb04da 0x114400980bf13be 0x29040028767092a) (w 0x7f431887630402 0xe342194331814a 0x6c40da82b304da 0x4c05f89df07d6))) (q (q (w 0x11ca009c49508a2 0x191c4f386ab0312 0x91c0cf81d90586 0x114428480130f56) (w 0x143d384950402 0x133405281fd0cca 0x13e427d83a5074e 0x4c3b340bf8662)) (q (w 0x133424a8509000a 0x1334285813b055e 0x2fc3b18201092a 0x4e05281fd0662) (w 0x1d7205fc31b0f5d 0x4c052819f8636 0xccc189832c8027 0xabe02d83508363))))) (q (q (q (q (w 0x1d8209bc1370ed5 0x7f2009c0030026 0xb4c12b41fd833e 0x140ae81fd092a) (w 0x2943b181fd0402 0x45c0fd40138026 0x29627a863114f2 0xcca08bc2170025)) (q (w 0x1d8404981170016 0x16f43b341178006 0x45a0fdc4f50d32 0x2a2049c0930362) (w 0x27bc16f86990b7a 0x2d8c3ae40a989ea 0x45c05f80a8822f 0xc0bf87608153))) (q (q (w 0x1d72009c0130126 0x4e009831b0126 0x235a049c8850ed5 0x97400940bf8296) (w 0xc140f986e28027 0x45e112821f0652 0x14025c1f30095 0x1d8c08b814b828a)) (q (w 0xe4a0d8c0050026 0xecc54081ad06da 0x1e7c50d82051946 0x7ce1648a8b044a) (w 0xad404d85e51855 0x89410f81f30dbe 0x12a04dc2c90dde 0x4ac3b5404b828a)))) (q (q (q (w 0x256c3b5412b8362 0x4ae0d8812b1096 0x1e7428783f30c8d 0x1b9439482a70656) (w 0x6c624a8a1b0d46 0x14b410f82250ec6 0x4ae0958013000a 0x1d9c4ef80590365)) (q (w 0xa9c063826d06c6 0x1a8c3738729016e 0x4c50b84510dbe 0x16624a800511da) (w 0x12543398cc70ecd 0x9b41c581b2816f 0x155c2f58bd3085a 0x7fc0fc84950aa6))) (q (q (w 0x1de45e887aa818f 0x2dc15b80c70ea2 0x1640fc81ff0442 0x1451d8013043a) (w 0x1eac06382b2816f 0x1405b831b00b2 0x14b410080598026 0x2de3b1812b03fa)) (q (w 0x2342063c20b0fad 0x1cd42f6825306aa 0x52a095c1631936 0x87c0a5c12b064e) (w 0x335c0638013000a 0x187c20e812e83e7 0x1d8c0f9876b004a 0x2de05b852b0c62)))))) (q (q (q (q (q (w 0x87c0d881c70191 0x2dc3b180c9844a 0x17c205bc013000a 0x9a43b385250552) (w 0x1c7c12b86a70cd2 0x1254002805902c6 0x2dc0fe87630402 0x142be80030ec2)) (q (w 0x2bc08b804a80b3 0x12e00280590026 0x177c20381e10e9d 0x9444e83a50b46) (w 0x16f4009821d000a 0x2dc0a587d6816f 0x87c02580590456 0x18bc09b8013000a))) (q (q (w 0x1f0a05bc0590b7a 0x2dc3b5809303c2 0xc02c80050096 0xe92025c1fd0ec6) (w 0x24e2fa865f0f9a 0x14241d283f10035 0x2dea00dc4cd09f2 0x22dc04983a50b42)) (q (w 0x6c3c78a670cbe 0x16f424a857f0b72 0x6e009821d00b2 0xe541c784d3055d) (w 0x17740ec83f10a12 0x114400d884b0b42 0x1d8424a85bd043a 0xc00280130096)))) (q (q (q (w 0x1642a783690afe 0x164296857f017e 0x14009804b0192 0x142c45582b28037) (w 0x1ea418d8a41099a 0x16410e8247092a 0x14009804b0192 0x1406482010036)) (q (w 0x6e3b1804b0026 0x2a8408081ad023d 0x2b4c10f834f0e42 0x142be801a8097) (w 0x166575876a8037 0x121408386cb083d 0x87431d83dd00b2 0x6c4788013000a))) (q (q (w 0x31c12c808280b3 0x65c00d80590fae 0x1e8202cc01b09ea 0x1642de8067066e) (w 0x88c3b540598036 0x6c00480590f86 0xa742ba87dc80b3 0x20e10f812b056e)) (q (w 0x14b40518b5b150d 0x25643ee87530812 0x8ac10e863b0106 0x13d402c8013000a) (w 0xcdc3b540598036 0x6e400d80590b7a 0x24054876080b3 0x97402c40838036))))) (q (q (q (q (w 0x1b2c36740598106 0xf7404d87510ef2 0x4c115821d0c76 0x28ec002801b09ea) (w 0x20e00d88f100b2 0xbd40fa80770e89 0xb3c32482b480ef 0x1d5c34b84a31406)) (q (w 0x89410f8077004e 0x168427a817b0c62 0x164115808311e2 0x1400d8013043a) (w 0x1b3c3ab40778eca 0x12c24284a30e8a 0x6c02c80130456 0x1dc00d84f5000a))) (q (q (w 0x1a6401380588027 0x4c00d84f50b7a 0x6c13580050afa 0x1d840cf817e800b) (w 0x1d7c00d80050012 0x4e37f8316800b 0x2b1c01289c31059 0xb3c326401b8c62)) (q (w 0x19244358b1c8097 0x9c1648a050bea 0x16600284190ed6 0x2322025c1490095) (w 0xf2c1d2407786ba 0x24e06a83608107 0x26e002801b0ed5 0xb2410181130669)))) (q (q (q (w 0x26c02987310153 0xb5424e8ac8816f 0x2fe3ae829913e2 0x3260e28a811965) (w 0x18c404d80b7017d 0x9c3b540b78ec6 0x78c0cd85610bfe 0x6c31880b70b7a)) (q (w 0x5d4503401b800a 0x18944c383230502 0x6c488847f04b6 0x19a00dc631000a) (w 0x19404b406783c6 0x10940ab87c700ea 0xc7c425831b0556 0xd7c024878308be))) (q (q (w 0x15640ce83df009e 0x11144e584bb0c62 0x126230841900ce 0x124174898705fd) (w 0x170c4e586930976 0x11840ce8067088a 0x1420c86310036 0xcd439881a88037)) (q (w 0x14c568821314ae 0x26c3ae80498592 0x884411404f8036 0x84c43f81af1946) (w 0x21f43a2815b15a2 0xd0c40283790276 0x21a43ab82ef00fa 0xe9c12181d30ece))))))) (q (q (q (q (q (q (w 0x170c1d2857d0b4e 0x290434c86490cbe 0x13c552831b13e2 0x13e00d86310136) (w 0x1d74033c04b0ead 0x13e027876280eb 0xcd419983090e4d 0x2b441ce8707151a)) (q (w 0x1f6398821314ae 0x13c00d875d0016 0x1d8c02789110136 0xf9402c875c8037) (w 0x7ec2a48445070a 0x3c42286310ab2 0x10640ce845f01d2 0x14013801b08c2))) (q (q (w 0x261c21d845a809f 0x674013804f0c4a 0x1400d84610832 0x6c00288450ed6) (w 0xe9456380048037 0x13e00d84fb09f2 0x1daa02cc7f905d9 0x13d43b1404f809e)) (q (w 0xac435040978036 0x14c054409b8ad2 0xe941d384f50eba 0x13c00d84fb09f2) (w 0x2ad414c40a9812e 0x34c07880970276 0x133431880a90492 0x3a04bc04f0036)))) (q (q (q (w 0x8f4074818701b2 0x14ac2d486910522 0x18c421b847f001a 0x13ec27c83a50832) (w 0x1404b86250036 0x24bc1758852812f 0x32a2054c7450eae 0x1ca44d9875d0592)) (q (w 0xe941d386e10e0e 0x14341f984fb09f2 0x133404b850b0912 0xc7205bc04f0036) (w 0x224034801f00ee 0x1e400fc0990086 0x1d1412680ad029e 0xfe424280b70eae))) (q (q (w 0x14342858ab507e2 0xe942668631000a 0x25c00d84fb09f2 0x14c3ae404f809e) (w 0x1e4262801e80d3 0x1d5c203824d015a 0x1a45cd813f0e8a 0x1334318804f0276)) (q (w 0x13e41d2809709ea 0x7e002801b09f6 0xf0a027c07d0eb9 0x2e6c02c8745029e) (w 0x12743ab892f05d6 0x1064027850b090a 0x7c3b58097099a 0x13ec27c83a5158e))))) (q (q (q (q (w 0x1d72027c0050036 0x14c0a1813f0152 0x1400f804f0276 0x13ec27c83a509ea) (w 0x6c27a87630036 0x7e0a2875c8037 0x1db2027c19b0ac9 0x16626f80538036)) (q (w 0x2a7c65d8a0b0665 0xdd437a40698e0e 0x9bc2f485ed03d6 0xcd45c9842b03aa) (w 0x142c03482c502be 0xfcc3838737073a 0x1a604689eb0a1a 0x1d94181834f0ff5))) (q (q (w 0x2c9440f88050b22 0x1d743a2876b05e6 0xfcc24280f900d2 0x164286850b07f2) (w 0x2012034c75f00a6 0x23ac3ab407785e6 0x1663af806900b2 0x6ac2454069828a)) (q (w 0xbcc03cc75d002a 0x2263ae84950ed6 0xadc17987ff0ed5 0x1d74044807980f2) (w 0x1d7c02c805300d2 0x2260ca89ae80d3 0x4ec00f8933050d 0x1a43b9805900d2)))) (q (q (q (w 0x1fac029401f80b2 0x6fc01081bc80b3 0x1a841bd82490336 0x15a402c875d002a) (w 0x17942a8401f803e 0x1a665285b306da 0x23602d818f0365 0x227c1b781dd0e69)) (q (w 0x25e2438495069e 0x1dac3b286b30eb9 0x125404b87eb0153 0x5403b4097890a) (w 0x1de3b5875d0e8a 0x137c14a850907f2 0x14c04b86290fd6 0xe404bc441003e))) (q (q (w 0x28ec06287e2815b 0x1fac05bc5030efe 0x2fe00f801b012e 0x4ec4998bb50ee1) (w 0x1df2062c4df0a16 0x2fc062855f176a 0x7c04b80b7015a 0xd641ea40978036)) (q (w 0x1cb40b08a810dfe 0xb044d98ca31936 0x192c0e282531966 0x208a056c4890932) (w 0xadc16288430106 0x7dc15b82b9114e 0x242041cb5f0e32 0x2de3b480918c56)))))) (q (q (q (q (q (w 0x10fc05884f91a21 0xf4459c40b1804a 0x268406d83aa817f 0x11046138644818b) (w 0x1dac24a876907a2 0x32343b640b7816e 0x1d9c44687650fa6 0x1d7c20686750692)) (q (w 0x110424a8769184e 0xd9a069c0b7090a 0x118c58f88b10b0e 0x2c420c84ff0cea) (w 0x125c041877881ab 0x1f7c3098493090e 0xd5c20684850162 0x140c24287dd01aa))) (q (q (w 0x20e3b4840d01a6 0x3563de80b10f7d 0x161c44680c70fb1 0x35433a88b10692) (w 0x2abc3af40c7820a 0x14f206ac4850172 0x2bc430288dd005e 0x1ef44738674805f)) (q (w 0x3c61eb83da81b7 0x3e62208c270ebe 0x35424282a301b5 0x2dc2b780d30ed2) (w 0x118c07840d58106 0x36c38d87b681b7 0x31c34385030ed6 0x2dc06987690106)))) (q (q (q (w 0x312063c0d5090a 0x10642318aaf163e 0x36e315840d01ab 0x181432e847903a1) (w 0x22f42c38af11316 0x1ef2078c0db0f6e 0x18ac20680f101aa 0x3c606d875e81ab)) (q (w 0x31e3b480c7090a 0x184c2c3859d005d 0x184c38c81cb0eca 0x2232017c76b090a) (w 0xe4017889f0856 0x34c3b48083018e 0x46448c402f816e 0x1d92041c9ad0f06))) (q (q (w 0x2e448287630412 0x2de3af82c9155e 0xf440268bdf0f69 0x1c2026c76b016e) (w 0x1c943b2874502c6 0x91405f83a50ad2 0x824232836b06e6 0xbc242862b0ec6)) (q (w 0x2fe0178762816f 0x148409d86030ed9 0xe0c1d28403168a 0x1dac232848506d6) (w 0x92a05bc0bf016e 0x197411340bf88ca 0xd2433d898b0792 0x22342d18403097a))))) (q (q (q (q (w 0x184c1b580d5074a 0x11da063c32506e6 0x19740e885cf01be 0x12f433d898b041e) (w 0xdac1d285a30806 0xdcc0588613081a 0x1d8c19284850ed6 0x82448287768163)) (q (w 0xb6c05884a30592 0x3c43b180bf0ec6 0x1da405b802f090a 0x2c649e878a805f) (w 0x216402083890749 0x2de1e684388083 0x1daa05fc7330ebd 0x2fe57780bf029a))) (q (q (w 0x2c9433f860901f9 0x34e309862b05e6 0x11040698039184d 0xbc3ae8763090a) (w 0x11046134039817e 0x2fc01c8763109a 0x2fe426875e8073 0x1da2069c2d30f71)) (q (w 0x13cc21a40398072 0x1c3c3af40d589de 0x36c00e876b01e3 0xe94201852102a6) (w 0xe4232836b0706 0xbc3ae84850ed2 0xa24044833e805f 0x131425983a48073)))) (q (q (q (w 0x103c1a58a808113 0x36e21784330cde 0x10c04c8219104d 0xd1468d81ef03e2) (w 0x10e20481550482 0x118425c80d50081 0x130404182ac8083 0x63406b81b48133)) (q (w 0x3f63158b0881af 0x309a080c3d11861 0x92c3b2856d048e 0x3f4080829f0882) (w 0x11943b141018ed2 0x4063b481010496 0xb6a083c8370ed1 0x219c45f87450166))) (q (q (w 0x41c059c7650ebe 0x1da4080802f0b0e 0x22c43aa80b2820f 0x1da4080802f020e) (w 0x1dac34183148167 0x1d8c3b2875f003a 0x1d8a00ec587106e 0x2cc00e810797be)) (q (w 0x763ae81010ed2 0x8243b689170ec5 0x1db448b81068167 0x12e4063410187a2) (w 0x31e21186650106 0x108c3b484bb0099 0x7407c8028809b 0x140c3b484230eda)))))))) (q (q (q (q (q (q (q (w 0xa600e876d0bf6 0x1343b5873b0ffd 0x4040148763018e 0x743b6840d0ece) (w 0x1d7a014c02f0ed2 0x1d9c3b280290aea 0x103401780b30202 0x236a014c01d0ed2)) (q (w 0xd3c048876b0592 0x20dc3af8b0b0eca 0xadc297860e809b 0x20dc3af88bd096a) (w 0x24437d876a8123 0x24641b875f0b0e 0x244059c5750ec9 0x1d7c2068767009a))) (q (q (w 0x5443a2404d906e 0x58c34180710eae 0x1d942b483d10ed6 0x82411d80a506ca) (w 0x1343b1846509ea 0x7401488370ebe 0x85200ec769005e 0x18dc0cd81e308d6)) (q (w 0x175c30283e28053 0x200a017c5610a8e 0xbdc338404d94aa 0x132038c64b0ffe) (w 0x108c410804d898e 0x29616489208123 0x31e27180f50535 0x3d6137850104e5)))) (q (q (q (w 0x237207cc62d1169 0x212a080caf10c0a 0x41e59185c3115e 0xf44281801d01f1) (w 0x28bc4ef40f98ed2 0xcfc15b8c9a8227 0x2c1c1288261046e 0x18b400a87550eca)) (q (w 0x1d843b4829f0eba 0x1da208bc0f9003a 0xedc3b04119853e 0x46608b8119003a) (w 0x1db208fc5050679 0xd241c741198232 0x5cc2d083f10a82 0x1daa095c371084a))) (q (q (w 0x1d8404280a5814a 0x12144e94085803a 0x944607850b0836 0x263435e84cd1936) (w 0x24432c8ac70a62 0x1da4206852b0c2e 0x1d8405280850eca 0x135417c4085803a)) (q (w 0x21408c4091899e 0x2163af80f9022e 0x2143b187470ed1 0x18c3b440858ebe) (w 0x18b4142863e80c7 0x18c3b28ba301c6 0x21420683d10ece 0x763b4801d0ec2))))) (q (q (q (q (w 0xa7c05987550ed1 0x7600e80850ed2 0x21600e80970ebd 0x25e1b88a4712d1) (w 0x26d2052c1950515 0xf9c4a88823040e 0x15c409e8ca7107a 0x2ce00e83ef06e2)) (q (w 0x84158860d06fd 0x78c1248231037a 0x2c40f440218336 0x12e4405861d0f8e) (w 0x118402080831232 0x197415540b18832 0x2b3c1dc867b0bc6 0x307c25c880b0082))) (q (q (w 0x3e62b4839f0c3a 0x6d2067c0cf0559 0x45e3258a090116 0x46665982f711d9) (w 0xf02017c02f009d 0x346c01c404f8392 0x20c40580c48073 0xc444da408388c2)) (q (w 0x13b408c40c58b6a 0x15616089fd00aa 0x1c1a08cc1530f05 0xbec4f4864114ca) (w 0x1d9c010875c825f 0x16400e40218ec2 0x2774427853480b3 0x1d9464e834f0bd6)))) (q (q (q (w 0xa5c058875f019e 0x16fc00e801b0c6a 0x1d8a058c1e30336 0xc94058813780b2) (w 0x6c0f3876c8163 0x2c43b54143803a 0x223a058c7670286 0x17f40e8800f0842)) (q (w 0xb8430d817d02f2 0x78c04d81430ed6 0x2c411685290272 0x1d8431a801d0042) (w 0x12c4234409b8ece 0x1fac3b140b18aba 0x6c3b689ad0273 0x8404d80b90ec2))) (q (q (w 0x40c1d24143803a 0x16940e8819b0b7e 0xb9c38c84bd0d02 0x13043b2834f041a) (w 0x7c2978763019e 0x18d40f181430ebe 0x743b0809b0ece 0x26c0f3876a8137)) (q (w 0x843b0801b0eda 0x33c3b1409b803a 0x1d843b38143003e 0x40e00e809b045a) (w 0xc2c183813515b9 0x192c16487ff0c22 0x26c2bb81030ed6 0x1d8400d876d0042)))))) (q (q (q (q (q (w 0x3e40674103803a 0x2d7c30887630ed6 0x8b408182c5061a 0x6c3b680210136) (w 0x863b3801d0ec2 0x2e1c01487090a8d 0x78c0cd8015037e 0x1d9c220875d0492)) (q (w 0x15dc2c140298042 0x26e32586431842 0xa413c899f0ed5 0x9c01740298042) (w 0x16f431781e30336 0x9e43b580290eda 0x743b380210882 0x1d5c0fb87128043))) (q (q (w 0xcfc17989af1076 0xb643b180150b6e 0x1d8400d876d0ed6 0xa63ae8249003a) (w 0x2b040e682d700f1 0x20ec48384df0622 0x6c3b689030eae 0xbe00e80210eba)) (q (w 0xe241d285cf146d 0x118422a84850b22 0x1d7c18087ff1916 0x1d5c143833f05aa) (w 0x15240178763007e 0x7400d876d0042 0xdec31c86650492 0x1d84014875d002a)))) (q (q (q (w 0xbe04189ac8053 0x1dac0108549026e 0x18f42ea40798c72 0x49c1974083858e) (w 0x1b7c65d8a3d054a 0xe3c1ba87890d52 0x7dc2f785e7014e 0x1a1407083b313ba)) (q (w 0x1a040ef82b705ce 0xd3c58685910672 0x1d9429280a302d2 0x20c3ab80990982) (w 0x1e43af801f0ec6 0x1d8400d876d0ed6 0x7401085710052 0x208c2838a4c80f3))) (q (q (w 0x192c6528489153e 0x24c402a885c8147 0x1ffc1d98423061a 0x1db43258add0592) (w 0x77a02ac01d0036 0x14941a78b0d144e 0x1d7c5458a7f0e92 0x2b741d980a300aa)) (q (w 0xe8c32582c90ffe 0x842b8802900f2 0x743b0801b0eda 0x26bc2e389c28053) (w 0x13c1bb81010bb6 0x59c3b281c90b3a 0x2942027c24902b6 0x121413a81bb0172))))) (q (q (q (q (w 0x654285893700ca 0xbcc4d784df02b2 0xcfc074800f056e 0xe4141837b0b6e) (w 0x187402780150c72 0xb643b180850832 0x1db401085710ed6 0x74c00e87610036)) (q (w 0xe63ae82490052 0x18e407482631a39 0x19629283fe809f 0x5e40e08023049d) (w 0x3c03287650392 0xb4c00a837b009e 0x15c43ae82490072 0x1d8400d876d0042))) (q (q (w 0x8e01481d3003a 0x18e42a4802f0271 0x6c3b680230042 0x2e7a01cc761003a) (w 0x1d5c04c876502ce 0x1d7c00f87630106 0x8c01487610072 0x7e00e80210ae2)) (q (w 0x7c3b5864b0f2d 0x6c3b680290046 0xf8200fc01d0ec2 0xc0358371027a) (w 0x740108571003e 0x20bc1fb82888047 0x54319809701c6 0x7c011876d0053)))) (q (q (q (w 0x1d7400e80210ae2 0x32ec08780708047 0xe8c05987070146 0x4f441e8ca70ffe) (w 0x742b8800306e2 0xec08f40398592 0xdc44b4897711b2 0x13e00e85710006)) (q (w 0x9c403cc11f192d 0x15c400183711202 0x1e412b4099803a 0xc1b8801702d6) (w 0x264050801d0ae2 0xd454e4017809e 0xe942e180170236 0x26405c83810d92))) (q (q (w 0x188400e857106e2 0x4a41c74017809e 0x1d9201ac3f50932 0x1db4013875f002e) (w 0x12c19280750072 0x110431d850308da 0x1ac01182c9006a 0x15c400f83710006)) (q (w 0x9c200bc01d0042 0x1054521890f0472 0x2443f289690bde 0xdc40258035002e) (w 0x1ac01180390592 0x7c00e85710006 0x1d0c1d240178042 0x4c426684f1192a))))))) (q (q (q (q (q (q (w 0x1a5201ac1c90256 0x26742d881891132 0x38c01a87651452 0x5c3b18b23012e) (w 0x9c01c876d0c66 0x15c400f800300d6 0x5e011801d0042 0xe6325894f110d)) (q (w 0x1ac00b81450405 0x7c01085710006 0x1c2025c01d0046 0x4f465380b3021a) (w 0xb2400e85710006 0x1d942f38cea809f 0x2c8c26680350fca 0x13c3b680270262))) (q (q (w 0x74c101804b0ec6 0xc0358023002e 0x740108571003e 0x167447280b0802f) (w 0x18742dc85290afe 0x12145da8756803f 0x2e4522808f0043 0x58c39a82770692)) (q (w 0x6c3b6801f0eca 0x5c2be80850c3a 0xd6c4e1401f803a 0x16e42ce82a1103e) (w 0x4bc15f40238c3a 0xa8c234810b03ee 0x1db4454801d0afa 0x8c3b2861d0036)))) (q (q (q (w 0x15f4042801f056e 0x1da011c01d002e 0x1d8c01187570d12 0x6c3b6875d05b2) (w 0x602011c76b003a 0x167430d82a1052e 0x16e4294857f05c2 0x12e445289ac806b)) (q (w 0xd43b281e10ebe 0xd600e80170afa 0x8e3b58023026e 0x2b041a483d51505) (w 0x241c26f81ed0622 0x188404480931076 0x192c2dc85290afe 0x8c4818757010a))) (q (q (w 0x1db400b857d0ece 0x1a8a025c01d0036 0x32c02d86b9022e 0x1cd412a80191536) (w 0x58c651826f04ee 0xfaa00cc01d0afa 0x192c00e8a090116 0xdc5cd86e6809f)) (q (w 0x13c36d86d309be 0x12c3b281631946 0x5c2be801b0eda 0xde00e87670046) (w 0x6418384990c85 0x1ad456e87ff023a 0x240c21180370592 0x192c00b857d010a))))) (q (q (q (q (w 0x6c3b687670046 0x3544894019803a 0x46431080e5016e 0x147a01bc41908c2) (w 0x100c22b897d089a 0x12a40da83a50312 0x874126823710fa 0x54c00a88e508e2)) (q (w 0x15fc01b875f050e 0x15f43b285b90a52 0x199431a801d002e 0x643b187670046) (w 0x4644798926806f 0x1d7a025c01708c2 0xdc0b1804b047e 0x8c00e80170afa))) (q (q (w 0x6600c87630ece 0x8c00c81e70eb9 0x7400d876d0ece 0x20ec0a38bb48033) (w 0x1874454846903ee 0x2142ce86af0eae 0x6c3b6801900d2 0x7400b857d0ec2)) (q (w 0x8cc12a80f48047 0x1ca432887570d3e 0x16442cd8a0f0d5e 0x234511834d06a6) (w 0x1d940b1888d0a4a 0x1d8c04280690046 0x15f400d876d05b2 0x1d8400c801d002e)))) (q (q (q (w 0x133443240238ed6 0xc3438b868d0e8a 0x19ec3408649056e 0x1d5c2ce861b0982) (w 0x1d7c2ba80830eca 0x152402c8763005e 0x6c3b680190c72 0x8c3ae8017003a)) (q (w 0x23b2011c7610ed6 0xbe00e857d015a 0x17ac20b811307d5 0xb5c633847b0c86) (w 0xeb409286e70e0e 0x7345cd86e31582 0xbc062890709be 0x192c00c801700d2))) (q (q (w 0x1d8400d876d0046 0x3cc1524037803a 0xecc3218253061e 0xb5447a80c50ffe) (w 0x1d8c08c804b0eae 0x192c00c8423006e 0x1d8400d876d0046 0x31ea01bc75d003a)) (q (w 0x38c00780ab01de 0x138404f8411090a 0x6244ef81210526 0x9841b1816104ce) (w 0x8dc03f81b7036a 0x20141a1887d043a 0x192c15a86df056e 0x15f42ba8639002a)))))) (q (q (q (q (q (w 0x6c3b680170032 0x13b4540404b803a 0x32cc4fe849f091a 0x54c062804b11da) (w 0x21423e85750ec6 0x1db43ae80370ebe 0x7400b857d0036 0x8c33287610032)) (q (w 0x15d4545870c806f 0xecc05180550ebe 0xb241d18add0ffe 0x192c00c8017006e) (w 0x1d8400d876d0046 0x17c03b4019803a 0x75c16881b70eae 0x1d8c02c875d003e))) (q (q (w 0x743b0857d006a 0x1dac00b801902ba 0x137c09f8056803f 0x1b0406080bb0d4a) (w 0x1db400c815d011a 0x7400b857d0036 0x73c05440238ec2 0x8c3ab84c70d5e)) (q (w 0x1d7416c8763010a 0x57400e857d0ec2 0x1d9c3b580170032 0xb14636401f803e) (w 0x1d8400d876d044a 0x7c00b8019003a 0x64c2d98ac0803f 0x165c36b87b30caa)))) (q (q (q (w 0x2e6433886a90d56 0xb4c02d805d04aa 0x69c07d81db0c96 0x640e1801f01a6) (w 0x15f43b0801b0eda 0x1b7a00cc01d002e 0x13ac188830f0002 0x64001806b12ea)) (q (w 0x600e80170afa 0x16443368b430bbd 0x140c2368141124e 0x1ac3af84410c76) (w 0x5c2be80190006 0x11dc441401f803a 0x2c8c63483a50342 0x182432f801f0ec6))) (q (q (w 0x13342fa86050c0e 0x260434c86950eca 0x18bc2de83e90636 0x1d0200fc0190882) (w 0x76c12a805b00ba 0x435881c3034e 0x1d7400f876d0c96 0x15f400c800300d6)) (q (w 0x63b3801d002e 0x47418383b30135 0x7e35a8c8b0ffe 0x1ac00085030091) (w 0x7400b857d0006 0xff408340238032 0x1bca01ac3ed0afe 0x121405c80271192))))) (q (q (q (q (w 0x1cd437582770692 0x1d8c01a876502c6 0x1d9c3af84410046 0xc03580010592) (w 0x6400e80170afa 0x76c1288a108047 0x1ad400f86b10606 0xb24011876d0c96)) (q (w 0xc03587670002 0x7400b857d0032 0xb2c01786e28003 0x7e00e857d0006) (w 0x32402f80d71045 0x742be883d0dfa 0x58c65183408047 0x20f4383801f0046))) (q (q (w 0x15f40018ca7027a 0x228a00fc371003a 0xc32183170ba2 0x1b943808371003a) (w 0x1cb432b80128047 0xec17889b31502 0x15f400188ed1966 0x1a62009c371003a)) (q (w 0x15542d885eb0936 0x62017c371130a 0x7400b857d0052 0x17c37e40298002) (w 0x7c03281a70072 0xc653813d107a 0x7e1b8801d0afa 0xd610f82070659)))) (q (q (q (w 0x1ce433985bb08e9 0x8c37283990076 0xdc400e857d0026 0xd4c63e4013803e) (w 0x4c446899d1936 0x3ec2f7812c8027 0x1d7416480350026 0xdc400f876d0052)) (q (w 0x64001806b0002 0x600e80170afa 0x1efa009c0050059 0x126407f4017800a) (w 0x764d3806a8033 0x21a00fc61d0099 0x842011c47f130e 0x8a014c001140e))) (q (q (w 0x8440f40238002 0x1fac3ae88cd12c6 0x86000801b0eda 0x1daa015c0010055) (w 0x1043b140218042 0x1e4a010c76b0042 0x1c3b0402d8002 0x1d543b480210ed6)) (q (w 0x122402388728043 0x1d5c07b892f090a 0x30c1658bc7075a 0x432584d711c2) (w 0x104c24880c6806b 0x97c0688280806f 0x129463340398002 0x21cc2b8816c8077))))))))) (q (q (q (q (q (q (q (w 0xb2c00c84890db2 0x2f1c1d6850b1286 0x261a00cc64b09ae 0x21c01382890332) (w 0x19c2020c0010042 0x17ac46c83d90322 0x25dc019892d0d1e 0xadc4c3896906e2)) (q (w 0x21c07187670d42 0x8402080af00da 0x8e00080230ec2 0x9940138a070521) (w 0x1d84010825b0c72 0x51403e40338002 0x22b458b81148083 0x2c1e587310102))) (q (q (w 0xe04364875d074a 0x188c2968793125e 0x1d9c1b8857d0042 0x11e00080af0046) (w 0x11c3ab849d05f9 0xcc220876308da 0x293441140478042 0x22b409e8ca7107a)) (q (w 0x624017404986e2 0x204024876d17ce 0x9c2be825b0016 0xe6c2aa402f8002) (w 0x233c4e2876d0312 0xdc42be802f0eba 0x12600080af0ece 0x24bc25d82e30879)))) (q (q (q (w 0x12e00083710afa 0x1e5433984a50df9 0x1d5c2be875d059e 0x25b4275876c809b) (w 0x15540c4804b009a 0xf6420585eb0826 0x25dc496868f099a 0xdc402480e312d2)) (q (w 0x11c281857d0ece 0x188c29680af04b6 0xcc01180210846 0x863aa87690002) (w 0xa02011c00104f9 0x414840338002 0x126000827e808f 0x24ba025c00104f5))) (q (q (w 0x406c404d8002 0x1560008618809f 0x189202bc0010c3d 0x412d40598002) (w 0x176000884680b7 0x233a02fc00105b9 0x447140658002 0x1c600082e480d3)) (q (w 0x112a03ac00105fd 0x44b340778002 0x1f6000822880f3 0x257a03fc0010199) (w 0x44c940838002 0x2260008994810b 0x422045c0010a89 0x44a0408d8002))))) (q (q (q (q (w 0x24600089a2811f 0x1aea049c0011051 0x419140978002 0x26e00089868133) (w 0x1e4204fc001015d 0x406e40a18002 0x29e00081768147 0x42054c0010345)) (q (w 0x40ba40118002 0x2e000800a8157 0x1072056c00102dd 0x403640af8002) (w 0x21e000808680db 0x2d2058c001079d 0x423f40b38002 0x2de00080bc816b))) (q (q (w 0x3205dc0010221 0x2a2c3a440018002 0x3632387271916 0x26d415e82cd0315) (w 0xc6205ec6b50fd2 0x42060c62b08ca 0xebc35680db0822 0x16cc006849f1826)) (q (w 0x192c4da87e91066 0x460488768801b 0x1d8a00bc0170f75 0x143b640918182) (w 0x843af40c18ed2 0x18e40e483fa8187 0x65406189a70ec2 0x29c02d876b00e2)))) (q (q (q (w 0x1ffc060407180da 0x31603682b70042 0x2c2c04889170ed9 0x2d403f84a3018a) (w 0x1c603880c3010e 0x243b180950181 0x18c3b080210c76 0x18e00580c300e2)) (q (w 0x92402f81950379 0x1b405381c90eba 0x84060405f80c6 0x8ba036c13900c7) (w 0x1d144b984090c92 0x24a43cd821d056e 0x1674005830d10ee 0x18c036876b00be))) (q (q (w 0x1c62be805e80db 0xb3c3b3830d0019 0x192c2968081056a 0x30c04f82bb149a) (w 0x18c02f80710016 0x3f4006c76900da 0x1b1c010875f00f6 0xe5c3b4400d801a)) (q (w 0x1b602f809f0ece 0x1d8c015855f0ed5 0xae061800d0eba 0x3c40d28b130ffd) (w 0x2a401f828b01d6 0xac3ae817105b2 0x17c04f805b0042 0x363b08639001a)))))) (q (q (q (q (q (w 0x18a010c06d0185 0x1da2006c021001a 0x1d540064021800a 0x13c0558032801b) (w 0x4e43ae402b80b2 0x13c055804a80bf 0x1f2025c093001e 0x4fc075809b1186)) (q (w 0x54016828d0eae 0xc943af805b0c72 0x212027c76300be 0x157c075876b176e) (w 0x16c31c8015051a 0x56c05c894480c7 0x13c031876280db 0x282027c76100be))) (q (q (w 0x743b4405f87a2 0x2c00c4063809e 0x2bec04e87aa8033 0x18c3b484d70032) (w 0xc0c63c4019809e 0x18e02d862d160e 0x103426b87d70fba 0x640278123001a)) (q (w 0x16c316861480e3 0x6544b0828a80f7 0x18b402d84d700f2 0x345d5877680fb) (w 0x2eac30a877880ff 0x1f402d862d00fe 0x1eaa03ec40d09ae 0x135c03e87a900f6)))) (q (q (q (w 0x64006840d009e 0x31fc14f407180e2 0x1c402784d70ebe 0xf43b540198032) (w 0x1fac3d1403d809e 0xf602789a7007a 0xeb4165808100c1 0x13c00584d70c96)) (q (w 0x6601e80190eba 0x1d9a01ec0690309 0x13c26b876500c6 0x660068019081a) (w 0x24cc051813b1121 0x18602780190ed6 0x1d9457d85770069 0x3402c83250ed2))) (q (q (w 0xd6027801900c2 0x1da43b287fd0ebd 0xd60278035001a 0x16c3168015160d) (w 0x56006829f0eca 0xd202fc62d00bd 0x1d8c0278019002a 0x660068764802b)) (q (w 0xa201acba90ead 0x2243b0880b0c72 0xd2014c76b0972 0x1d8400a808d061a) (w 0x122014c0150052 0x1d7c02b805d00da 0x8b40058bad00b6 0xa43b5800d0032))))) (q (q (q (q (w 0x2f401888228053 0x1fa450483d909ca 0x29341868877136a 0x2c00c864b19d6) (w 0x443b040298052 0x2c2014c0150052 0x1d7c20c84610136 0x1d5c02380510862)) (q (w 0xfc31c80270516 0x1d7416c864b00b6 0xa43b08019002a 0x4600a87610022) (w 0xa6008899f0039 0x1bc2ca83710e39 0x18dc3a28c8b0ece 0xcfc0598043056e))) (q (q (w 0x25d44fe88490606 0xfc124875709d6 0x743af875d00b2 0x5400480190052) (w 0x3411640098022 0x42004c7690012 0x164c01d401d803a 0xd601f875c8063)) (q (w 0xee29283c70681 0x29d40b285390365 0x39c1e386e30d52 0x110c22485eb082a) (w 0xdc01d88730752 0x13ac42489fd1582 0x6400885790062 0x2400a80350eae)))) (q (q (q (w 0x263b4801d0052 0x76006803d0065 0x5449c80730ebd 0xa600880090c5a) (w 0x1d745fb803f01e1 0x24e43af8029134e 0x6400a80090c5a 0xb43ae40098022)) (q (w 0x12a008c75f0eae 0x14c3b04015816e 0x16c09940298012 0x15c01280af074a) (w 0x1c00940258c62 0x243b580290882 0x3c03a89088027 0x66403c802d8136))) (q (q (w 0x1db4319828b032a 0x16c0158059004e 0x2ab400140318012 0xa40188017000a) (w 0x152429583250026 0x292001c009001a 0xce319805b0642 0xb631980590059)) (q (w 0x212c05681e500b9 0x664147828b008a 0x1640158079005a 0xb6019863300b6) (w 0x12001c0030ed1 0x2429587df0062 0x9c5c34031801a 0x16c00980310336))))))) (q (q (q (q (q (w 0x792009c3250006 0xe4011800f008a 0x1f6a007c05b00b2 0xc00987e10002) (w 0x1db2000c05f0012 0x2b400740038012 0x66c5c3828f1096 0x3e02d802b0c66)) (q (w 0x14ac01680970029 0xc00b8633001e 0x8d2007c009001a 0x18cc05d80b70c66) (w 0x3c21180050f5a 0x602f80010006 0x13400e893f0131 0x402d862700b2))) (q (q (w 0x7c020876a800b 0x1aa007c0010ec6 0x1d8c007802900ce 0x140c18756801f) (w 0x23c41b876b184e 0x3c3b187690116 0x42002c3250006 0x26fc3ab400f820a)) (q (w 0x1c3b584d9001e 0xc00d87630ec2 0xc6c5834007800a 0xa7c047875d184e) (w 0x143b280070ed2 0x34001863300b6 0x24fc04d801c800b 0x1d7a003c065012e)))) (q (q (q (w 0x10541e94005800a 0x28bc07689df01c6 0x14941b8899d005e 0x1d9400580810af6) (w 0x3400480010052 0x37c43e81b4801f 0x6840e88477043a 0x19842668c690312)) (q (w 0x1bcc34c83a50c0a 0x2c8c02d85bd0cc6 0x295c00740118002 0x15ec01480110ece) (w 0x1dac3b28769004e 0xc3af808308ce 0x3400080050016 0x1d7400d80068017))) (q (q (w 0xc02d84670ed2 0x14005875f00b2 0x1e21180058002 0x2e00380210005) (w 0x1d8c3b280bf117d 0x2e40068007000a 0x4c402a805b00d2 0x1034295802500ee)) (q (w 0x149c00680030016 0x363b0800b0006 0x38c04c80b919dd 0x2c02a8ba30c5a) (w 0x1d9c002800d0032 0x72002c00b081a 0x1174227893f0436 0x23c4b681a50396))))) (q (w 0x15402d8065012e 0x400180c1081a 0x38009000a 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h36 h44 h58 h59 h64 h76 h91 h92 h100 h120 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755213 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1140 21),(R u120 Z2047 120),(R u121 Z2937 121)⟩,⟨(R Z297 u69 69),(R Z1338 u92 92),(R u101 Z2322 101),(R Z3208 u128 128)⟩,⟨(R (R Z668 u69 69) u79 79),Z1551,(R Z2434 u79 79),Z3641⟩,⟨(R Z930 u81 81),(R (R Z1813 u97 97) u100 100),Z2677,Z4017⟩⟩,⟨⟨(R u65 Z64 65),Z1188,(R u121 Z2106 121),(R u121 Z2980 121)⟩,⟨(R u1 Z408 1),(R u21 Z1464 21),Z2347,Z3318⟩,⟨Z721,(R u91 Z1597 91),(R Z2487 u128 128),Z3765⟩,⟨(R u91 Z980 91),(R u101 Z1891 101),(R u120 Z2792 120),Z4049⟩⟩,⟨⟨(R u1 Z104 1),Z1222,Z2170,(R (R Z3101 u92 92) u128 128)⟩,⟨Z476,Z1507,Z2371,Z3445⟩,⟨(R u15 Z785 15),(R (R Z1655 u92 92) u128 128),Z2590,Z3871⟩,⟨(R Z1041 u92 92),(R u101 Z1937 101),(R u120 Z2839 120),Z4124⟩⟩,⟨⟨(R Z162 u12 12),(R u121 (R u91 Z1274 91) 121),Z2250,(R u121 Z3144 121)⟩,⟨(R Z511 u76 76),Z1530,Z2394,Z3522⟩,⟨Z897,Z1758,Z2642,(R (R Z3930 u12 12) u76 76)⟩,⟨(R u21 Z1085 21),(R u101 Z1986 101),(R (R u120 Z2910 120) u128 128),Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1154 u151 151),(R u120 Z2057 120),(R u121 Z2941 121)⟩,⟨(R (R Z352 u69 69) u79 79),(R (R u91 Z1388 91) u92 92),Z2332,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z677,(R u15 Z1561 15),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3663⟩,⟨Z936,(R u36 Z1821 36),(R u120 Z2686 120),Z4025⟩⟩,⟨⟨(R u65 Z68 65),Z1196,Z2126,(R u121 Z3027 121)⟩,⟨(R u1 Z420 1),(R u85 Z1478 85),Z2353,Z3325⟩,⟨(R u15 Z729 15),Z1614,(R u121 Z2516 121),Z3810⟩,⟨Z990,(R u37 Z1906 37),Z2796,Z4071⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1226 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3105⟩,⟨(R Z480 u12 12),Z1513,Z2375,Z3488⟩,⟨Z793,Z1712,Z2594,Z3903⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1957,Z2849,Z4132⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1294,(R (R Z2271 u76 76) u100 100),Z3167⟩,⟨(R u91 Z554 91),Z1537,(R u15 Z2400 15),Z3546⟩,⟨Z903,Z1765,Z2647,(R (R Z3937 u12 12) u76 76)⟩,⟨(R u85 Z1107 85),(R u101 Z1998 101),(R u57 Z2925 57),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1166 85),(R u57 Z2074 57),(R u121 Z2945 121)⟩,⟨Z395,(R (R u91 Z1392 91) u92 92),Z2339,Z3253⟩,⟨(R Z692 u142 142),(R u15 Z1573 15),Z2465,Z3670⟩,⟨(R (R Z957 u17 17) u27 27),(R (R u36 Z1841 36) u164 164),Z2753,Z4032⟩⟩,⟨⟨Z87,Z1213,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨(R u65 Z443 65),(R u85 Z1488 85),Z2361,Z3375⟩,⟨(R u15 Z734 15),(R (R Z1630 u64 64) u160 160),Z2551,Z3820⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1911 37),Z2806,Z4078⟩⟩,⟨⟨(R u65 Z128 65),Z1235,Z2205,(R u57 Z3117 57)⟩,⟨Z495,Z1517,Z2385,Z3498⟩,⟨Z818,(R u36 Z1727 36),(R (R Z2615 u59 59) u179 179),Z3911⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1961 37),(R u120 Z2886 120),Z4140⟩⟩,⟨⟨(R Z272 u5 5),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2278 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z619 15),Z1541,Z2411,Z3598⟩,⟨Z921,(R u36 Z1773 36),(R u36 Z2655 36),Z3946⟩,⟨(R u85 Z1111 85),Z2011,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1171 85),(R u121 Z2093 121),(R u121 Z2976 121)⟩,⟨Z403,(R u21 Z1455 21),Z2343,(R Z3261 u128 128)⟩,⟨Z709,(R u91 Z1584 91),(R Z2482 u128 128),Z3742⟩,⟨(R u91 Z970 91),(R u37 Z1873 37),(R (R Z2776 u53 53) u56 56),Z4042⟩⟩,⟨⟨(R u1 Z92 1),(R u120 Z1218 120),Z2166,(R u121 (R u91 Z3041 91) 121)⟩,⟨Z459,Z1501,Z2367,Z3412⟩,⟨(R (R u15 Z748 15) u143 143),Z1640,(R (R Z2565 u58 58) u178 178),Z3825⟩,⟨Z1016,(R u101 Z1932 101),(R (R Z2829 u53 53) u56 56),Z4117⟩⟩,⟨⟨Z147,(R (R Z1256 u17 17) u27 27),Z2219,(R u121 Z3132 121)⟩,⟨Z505,Z1521,(R u15 Z2389 15),Z3506⟩,⟨(R (R Z825 u76 76) u79 79),(R Z1737 u33 33),Z2626,(R (R Z3922 u12 12) u76 76)⟩,⟨(R u21 Z1079 21),(R u37 Z1972 37),(R (R u120 Z2906 120) u128 128),Z4147⟩⟩,⟨⟨Z288,Z1331,(R u37 Z2296 37),Z3204⟩,⟨Z654,Z1545,Z2420,Z3610⟩,⟨Z925,Z1785,Z2662,Z3954⟩,⟨(R u21 Z1130 21),(R u36 Z2029 36),(R u121 Z2933 121),(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1141 21),(R u120 Z2051 120),(R u121 Z2938 121)⟩,⟨(R Z298 u69 69),Z1339,Z2325,Z3209⟩,⟨(R (R Z670 u69 69) u79 79),Z1553,Z2435,Z3644⟩,⟨(R Z931 u81 81),(R (R Z1814 u97 97) u100 100),(R u120 Z2678 120),Z4019⟩⟩,⟨⟨(R u65 Z65 65),Z1190,Z2117,(R u121 Z2981 121)⟩,⟨(R u1 Z411 1),(R u21 Z1467 21),Z2348,Z3319⟩,⟨Z723,(R Z1603 u79 79),Z2488,Z3769⟩,⟨(R u91 Z982 91),(R u101 Z1895 101),(R u120 Z2793 120),Z4068⟩⟩,⟨⟨(R u65 Z115 65),(R u120 Z1223 120),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3102 u92 92)⟩,⟨Z477,Z1510,Z2372,Z3449⟩,⟨(R u15 Z786 15),(R Z1656 u128 128),Z2591,Z3872⟩,⟨(R u21 Z1044 21),(R u101 Z1938 101),(R u120 Z2840 120),Z4125⟩⟩,⟨⟨Z173,(R u121 (R u91 Z1277 91) 121),Z2252,(R u121 Z3150 121)⟩,⟨Z512,Z1532,(R u15 Z2395 15),Z3524⟩,⟨Z898,(R (R Z1759 u97 97) u100 100),Z2644,(R (R Z3931 u12 12) u76 76)⟩,⟨(R u85 Z1103 85),(R u101 Z1995 101),(R (R u120 Z2911 120) u128 128),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1156 85),Z2064,(R u121 Z2942 121)⟩,⟨Z363,(R (R u91 Z1389 91) u92 92),Z2333,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z683,Z1562,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3665⟩,⟨Z942,(R u36 Z1822 36),Z2688,Z4026⟩⟩,⟨⟨(R u65 Z69 65),Z1199,Z2135,(R u121 Z3028 121)⟩,⟨(R Z429 u137 137),(R u85 Z1481 85),Z2356,Z3327⟩,⟨(R u15 Z730 15),Z1620,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3813⟩,⟨Z992,(R u37 Z1907 37),Z2797,Z4072⟩⟩,⟨⟨(R u65 Z125 65),(R u120 Z1227 120),Z2197,(R u57 Z3106 57)⟩,⟨(R Z481 u12 12),Z1514,Z2377,Z3491⟩,⟨Z797,(R u36 Z1723 36),Z2604,Z3908⟩,⟨(R u85 Z1060 85),Z1958,Z2850,Z4133⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z1296,(R (R Z2273 u76 76) u100 100),Z3168⟩,⟨(R u91 Z558 91),Z1538,(R u15 Z2401 15),Z3551⟩,⟨(R Z906 u17 17),(R u36 Z1770 36),Z2649,(R (R Z3938 u12 12) u76 76)⟩,⟨(R u85 Z1108 85),(R u101 Z1999 101),(R u57 Z2926 57),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1167 85),(R u57 Z2076 57),(R u121 Z2973 121)⟩,⟨Z400,(R u91 Z1393 91),Z2340,(R Z3258 u128 128)⟩,⟨(R Z694 u142 142),(R Z1575 u27 27),Z2466,Z3689⟩,⟨(R (R Z962 u17 17) u27 27),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2770,Z4033⟩⟩,⟨⟨Z88,(R u120 Z1215 120),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u65 Z447 65),(R u85 Z1490 85),Z2362,Z3385⟩,⟨(R u15 Z736 15),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2560,Z3821⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1913 37),Z2823,Z4114⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1242 57),Z2214,(R u57 Z3118 57)⟩,⟨Z502,Z1518,(R u15 Z2386 15),Z3500⟩,⟨Z819,(R u36 Z1728 36),(R (R Z2616 u59 59) u179 179),Z3916⟩,⟨Z1076,(R u37 Z1969 37),(R u120 Z2889 120),Z4141⟩⟩,⟨⟨Z284,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2284 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z621 15),Z1542,Z2413,Z3601⟩,⟨Z922,(R u36 Z1774 36),Z2656,Z3950⟩,⟨(R u85 Z1112 85),(R u36 Z2016 36),(R u121 Z2930 121),(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1180,(R u121 Z2096 121),(R u121 Z2977 121)⟩,⟨Z404,(R u21 Z1456 21),Z2344,(R Z3262 u128 128)⟩,⟨Z718,(R u91 Z1586 91),(R Z2484 u128 128),Z3746⟩,⟨(R u91 Z971 91),(R u37 Z1879 37),(R (R Z2777 u53 53) u56 56),Z4043⟩⟩,⟨⟨(R u1 Z101 1),Z1219,Z2167,Z3052⟩,⟨Z465,Z1503,Z2368,Z3415⟩,⟨Z777,Z1646,(R (R Z2567 u58 58) u178 178),Z3854⟩,⟨(R Z1036 u92 92),(R u101 Z1933 101),(R (R Z2830 u53 53) u56 56),Z4121⟩⟩,⟨⟨(R u36 Z151 36),(R u121 (R u91 Z1265 91) 121),Z2220,(R u121 Z3137 121)⟩,⟨(R Z506 u76 76),Z1524,Z2390,Z3517⟩,⟨Z883,Z1755,Z2630,(R (R Z3923 u12 12) u76 76)⟩,⟨(R u21 Z1080 21),(R u37 Z1974 37),(R (R u120 Z2907 120) u128 128),Z4151⟩⟩,⟨⟨Z291,(R Z1335 u92 92),(R Z2299 u173 173),(R Z3205 u128 128)⟩,⟨Z663,Z1546,Z2425,Z3613⟩,⟨Z927,(R Z1791 u33 33),(R u36 Z2663 36),Z3958⟩,⟨(R u21 Z1131 21),(R Z2035 u56 56),(R u121 Z2934 121),(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1142 21),Z2052,(R u121 Z2939 121)⟩,⟨(R Z323 u5 5),(R Z1340 u92 92),Z2329,(R Z3210 u128 128)⟩,⟨Z671,(R u15 Z1556 15),Z2437,Z3645⟩,⟨(R Z932 u81 81),(R (R Z1815 u97 97) u100 100),(R u120 Z2680 120),Z4023⟩⟩,⟨⟨(R u65 Z66 65),Z1193,Z2122,(R u121 Z2982 121)⟩,⟨(R u1 Z414 1),(R Z1470 u157 157),Z2349,Z3321⟩,⟨(R u15 Z727 15),Z1606,(R u57 Z2490 57),Z3773⟩,⟨(R Z985 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2794 120),Z4069⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1224 120),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3103 u92 92) u128 128)⟩,⟨Z478,Z1511,Z2373,Z3471⟩,⟨(R u15 Z787 15),(R (R Z1657 u92 92) u128 128),Z2592,(R (R Z3895 u12 12) u76 76)⟩,⟨(R u21 Z1046 21),(R u101 Z1939 101),(R u120 Z2841 120),Z4126⟩⟩,⟨⟨Z179,Z1288,Z2255,Z3158⟩,⟨(R u15 Z525 15),Z1533,(R u15 Z2398 15),Z3525⟩,⟨Z899,(R (R Z1760 u97 97) u100 100),Z2645,(R (R Z3932 u12 12) u76 76)⟩,⟨(R u85 Z1104 85),(R u101 Z1996 101),(R u57 Z2923 57),(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1157 85),(R u57 Z2067 57),(R u121 Z2943 121)⟩,⟨Z373,(R (R u91 Z1390 91) u92 92),Z2335,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z684,(R u15 Z1563 15),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3666⟩,⟨Z943,(R u36 Z1831 36),(R u120 Z2691 120),Z4027⟩⟩,⟨⟨(R u65 Z70 65),(R Z1205 u56 56),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 (R u91 Z3029 91) 121)⟩,⟨(R u65 Z434 65),(R u85 Z1482 85),Z2358,Z3328⟩,⟨(R u15 Z731 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2541,Z3816⟩,⟨Z1001,(R u37 Z1908 37),Z2798,Z4076⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z1228 120),Z2201,(R u57 Z3111 57)⟩,⟨Z491,Z1515,Z2382,Z3493⟩,⟨(R Z803 u12 12),(R u36 Z1724 36),Z2610,Z3909⟩,⟨(R u85 Z1062 85),(R u37 Z1959 37),Z2852,Z4134⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z1305,(R (R Z2274 u76 76) u100 100),Z3178⟩,⟨(R (R Z560 u76 76) u79 79),Z1539,(R u15 Z2402 15),Z3557⟩,⟨(R Z908 u17 17),(R u36 Z1771 36),(R u36 Z2650 36),(R (R Z3939 u12 12) u76 76)⟩,⟨(R u85 Z1109 85),(R u101 Z2000 101),(R u57 Z2927 57),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u85 Z1168 85),(R u57 Z2080 57),(R u121 Z2974 121)⟩,⟨Z401,(R u21 Z1449 21),Z2341,(R Z3259 u128 128)⟩,⟨(R Z697 u142 142),(R u91 Z1580 91),Z2474,Z3690⟩,⟨(R u91 Z967 91),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2771,Z4035⟩⟩,⟨⟨(R u1 Z90 1),Z1216,Z2164,(R u121 Z3039 121)⟩,⟨(R u65 Z449 65),Z1496,Z2365,Z3388⟩,⟨(R u15 Z743 15),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3823⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1915 37),Z2824,Z4115⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1245 57),Z2217,(R u57 Z3124 57)⟩,⟨Z503,Z1519,Z2387,Z3501⟩,⟨Z823,Z1729,(R (R Z2618 u59 59) u179 179),Z3917⟩,⟨(R u21 Z1077 21),(R u37 Z1970 37),(R u120 Z2897 120),Z4145⟩⟩,⟨⟨Z285,(R (R Z1313 u58 58) u154 154),(R u37 Z2285 37),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u15 Z622 15),Z1543,Z2414,Z3604⟩,⟨Z923,(R u36 Z1775 36),(R u36 Z2657 36),Z3951⟩,⟨Z1128,(R u36 Z2022 36),(R u121 Z2931 121),Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1182,(R u121 Z2100 121),(R u121 Z2978 121)⟩,⟨Z405,(R u21 Z1461 21),Z2345,Z3263⟩,⟨Z719,Z1588,(R Z2485 u128 128),Z3749⟩,⟨Z972,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2790 120),Z4047⟩⟩,⟨⟨(R u1 Z102 1),Z1220,Z2168,(R Z3099 u128 128)⟩,⟨Z466,Z1504,Z2369,Z3417⟩,⟨(R u15 Z780 15),(R Z1653 u92 92),Z2588,Z3866⟩,⟨(R Z1037 u92 92),(R u101 Z1934 101),(R u120 Z2837 120),Z4122⟩⟩,⟨⟨(R u36 Z157 36),(R u121 Z1268 121),Z2221,(R u121 Z3138 121)⟩,⟨(R Z507 u76 76),Z1527,(R u15 Z2391 15),Z3519⟩,⟨Z894,Z1756,Z2639,(R (R Z3925 u12 12) u76 76)⟩,⟨(R u21 Z1081 21),(R Z1983 u167 167),(R u120 Z2908 120),Z4152⟩⟩,⟨⟨Z293,(R Z1336 u92 92),(R u101 Z2304 101),(R Z3206 u128 128)⟩,⟨(R (R Z665 u69 69) u79 79),Z1547,(R Z2430 u79 79),Z3635⟩,⟨Z928,Z1808,(R u36 Z2667 36),Z3959⟩,⟨(R u21 Z1132 21),(R u120 Z2045 120),(R u121 Z2935 121),(R u21 Z1132 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1144 21),(R u120 Z2053 120),(R u121 Z2940 121)⟩,⟨Z336,(R u91 Z1384 91),Z2330,Z3211⟩,⟨Z674,Z1557,Z2439,Z3661⟩,⟨(R Z934 u81 81),(R u36 Z1819 36),(R u120 Z2684 120),Z4024⟩⟩,⟨⟨(R u65 Z67 65),Z1194,Z2124,(R u121 Z3026 121)⟩,⟨(R u1 Z415 1),(R u85 Z1475 85),Z2351,Z3322⟩,⟨(R u15 Z728 15),Z1608,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3774⟩,⟨Z989,Z1905,(R u120 Z2795 120),Z4070⟩⟩,⟨⟨(R u65 Z117 65),Z1225,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3104 u92 92) u128 128)⟩,⟨Z479,Z1512,Z2374,Z3475⟩,⟨Z791,(R (R Z1658 u92 92) u128 128),Z2593,Z3896⟩,⟨(R u21 Z1050 21),(R u101 Z1941 101),(R u120 Z2842 120),Z4130⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1293,Z2261,Z3166⟩,⟨(R u15 Z530 15),Z1536,Z2399,Z3545⟩,⟨Z901,(R (R Z1761 u97 97) u100 100),Z2646,(R (R Z3933 u12 12) u76 76)⟩,⟨(R u85 Z1106 85),(R u101 Z1997 101),(R u57 Z2924 57),(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1159 85),(R u57 Z2070 57),(R u121 Z2944 121)⟩,⟨(R Z376 u136 136),(R (R u91 Z1391 91) u92 92),Z2336,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z690,(R u15 Z1569 15),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3668⟩,⟨Z946,(R (R (R u36 Z1839 36) u44 44) u164 164),(R Z2697 u100 100),Z4031⟩⟩,⟨⟨(R u65 Z71 65),(R Z1206 u56 56),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨(R u65 Z441 65),(R u85 Z1487 85),Z2359,Z3352⟩,⟨(R u15 Z733 15),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2548,Z3817⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1910 37),(R Z2804 u117 117),Z4077⟩⟩,⟨⟨(R u65 Z127 65),Z1229,Z2203,(R u57 Z3112 57)⟩,⟨Z492,Z1516,Z2383,Z3495⟩,⟨Z817,(R u36 Z1726 36),Z2613,Z3910⟩,⟨(R u85 Z1066 85),(R u37 Z1960 37),(R Z2858 u117 117),Z4138⟩⟩,⟨⟨Z262,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2275 u76 76) u100 100),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z618,Z1540,Z2409,Z3560⟩,⟨Z920,(R u36 Z1772 36),Z2651,Z3943⟩,⟨(R u85 Z1110 85),Z2009,(R u57 Z2928 57),(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1170 85),(R u57 Z2083 57),(R u121 Z2975 121)⟩,⟨Z402,(R u21 Z1452 21),Z2342,(R Z3260 u128 128)⟩,⟨Z700,Z1583,Z2476,Z3694⟩,⟨Z969,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2773,Z4041⟩⟩,⟨⟨(R u1 Z91 1),(R u120 Z1217 120),Z2165,(R u121 (R u91 Z3040 91) 121)⟩,⟨Z455,Z1500,Z2366,Z3390⟩,⟨(R (R u15 Z745 15) u143 143),Z1635,(R (R Z2563 u58 58) u178 178),Z3824⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z1931 u166 166),(R (R Z2827 u53 53) u56 56),Z4116⟩⟩,⟨⟨Z141,(R u57 Z1254 57),Z2218,(R Z3129 u53 53)⟩,⟨Z504,Z1520,Z2388,Z3505⟩,⟨(R (R Z824 u76 76) u79 79),Z1732,(R (R Z2619 u59 59) u179 179),(R (R Z3918 u12 12) u76 76)⟩,⟨(R u21 Z1078 21),(R u37 Z1971 37),(R u120 Z2901 120),Z4146⟩⟩,⟨⟨Z287,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2287 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z643 u5 5),Z1544,Z2416,Z3609⟩,⟨Z924,Z1782,(R u36 Z2661 36),Z3953⟩,⟨Z1129,(R u36 Z2024 36),(R u121 Z2932 121),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1187,(R u121 Z2102 121),(R u121 Z2979 121)⟩,⟨Z406,(R u21 Z1462 21),Z2346,Z3317⟩,⟨Z720,(R u91 Z1592 91),(R Z2486 u128 128),Z3756⟩,⟨(R u91 Z979 91),(R u101 Z1889 101),(R u120 Z2791 120),Z4048⟩⟩,⟨⟨(R u1 Z103 1),(R u120 Z1221 120),Z2169,(R (R Z3100 u92 92) u128 128)⟩,⟨Z469,Z1506,Z2370,Z3420⟩,⟨(R u15 Z781 15),(R (R Z1654 u92 92) u128 128),Z2589,Z3868⟩,⟨(R Z1040 u92 92),(R u101 Z1936 101),(R u120 Z2838 120),Z4123⟩⟩,⟨⟨(R u36 Z160 36),(R u121 Z1271 121),Z2222,(R u121 Z3143 121)⟩,⟨(R Z508 u76 76),Z1529,(R u15 Z2392 15),Z3521⟩,⟨Z896,Z1757,Z2641,(R (R Z3929 u12 12) u76 76)⟩,⟨(R u21 Z1083 21),(R u101 Z1985 101),(R (R u120 Z2909 120) u128 128),Z4153⟩⟩,⟨⟨(R Z296 u69 69),(R Z1337 u92 92),(R u101 Z2311 101),(R Z3207 u128 128)⟩,⟨(R (R Z666 u69 69) u79 79),Z1550,(R Z2432 u79 79),Z3639⟩,⟨Z929,Z1811,(R u120 Z2674 120),Z3960⟩,⟨(R u21 Z1133 21),Z2046,(R u121 Z2936 121),(R u21 Z1133 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
