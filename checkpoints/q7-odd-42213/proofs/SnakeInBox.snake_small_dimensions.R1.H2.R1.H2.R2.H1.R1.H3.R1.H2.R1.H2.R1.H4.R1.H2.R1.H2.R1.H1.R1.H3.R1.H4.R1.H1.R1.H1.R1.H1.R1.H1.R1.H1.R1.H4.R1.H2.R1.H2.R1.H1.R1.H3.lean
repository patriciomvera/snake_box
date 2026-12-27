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
private def s2755665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 876611) (lf 57349) (lf 57349)) (lf 1044931881915957412) (lf 14832771277) (lf 140203773452495)) (node (lf 92918464454789) (lf 11215841098488869093392) (lf 47834259308566) (lf 3293443)) (node (lf 954862087049461892) (lf 95509714816837451367415836) (lf 53332690034775) (lf 3318163)) (node (lf 6509830161) (lf 5704818693) (lf 61029808136231) (lf 15033172003))) (node (node (node (lf 1409359877) (lf 136353669906516) (lf 1409359877) (lf 1409359877)) (lf 1433763) (lf 7449731087) (lf 811059)) (node (lf 1171471) (lf 3959857203) (lf 136354006221012) (lf 3162407)) (node (lf 2214764553) (lf 9298010295745849426076) (lf 105785658228184424664186958) (lf 3219847)) (node (lf 1368227) (lf 6912925767) (lf 7047274597) (lf 105564391079976))) (node (node (node (lf 1105927) (lf 138553498501216) (lf 1105927) (lf 1105927)) (lf 12684992677) (lf 53331750395921) (lf 8389615707)) (node (lf 1812111379) (lf 1556630) (lf 53332555816989) (lf 3162419)) (node (lf 1286173) (lf 1144019871287689390) (lf 436900847076114464) (lf 139647641436176)) (node (lf 125906229469349) (lf 7046995977) (lf 16712016041) (lf 116560312827956))) (node (node (node (lf 11208417415) (lf 16913358972) (lf 11208417415) (lf 11208417415)) (lf 12819243183) (lf 1744981) (lf 69827176546398)) (node (lf 5704491029) (lf 68723839311931) (lf 139103322218715) (lf 3162443)) (node (lf 423372451980951566) (lf 106115624304800) (lf 6913040483) (lf 138548935098396)) (node (lf 127004935774343) (lf 1925325) (lf 15906676909) (lf 126456722931776)))) (node (node (node (node (lf 9518817198302440767492) (lf 16643981379) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044931881915941000) (lf 14832738445) (lf 15906513073)) (node (lf 92368641532036) (lf 12953460911) (lf 119311441649815) (lf 3293455)) (node (lf 5838659603) (lf 103916399665309) (lf 69825498701911) (lf 3195245)) (node (lf 123705863938193) (lf 97926681115943859833552900) (lf 468430992672604198) (lf 15435874339))) (node (node (node (lf 2483200005) (lf 125358687682646) (lf 2483200005) (lf 2483200005)) (lf 1925307) (lf 16040730831) (lf 2040037)) (node (lf 113261375774854) (lf 33538661834773) (lf 6241869907) (lf 3326247)) (node (lf 2147663880) (lf 4362592303) (lf 140202833862871) (lf 98965710602256)) (node (lf 29139809902597) (lf 56630687883271) (lf 7047274537) (lf 117659019165736))) (node (node (node (lf 4764803079) (lf 15772450916) (lf 4764803079) (lf 4764803079)) (lf 15906349229) (lf 123709085573265) (lf 2072701)) (node (lf 3422740499) (lf 4228358203) (lf 68725987057749) (lf 3178813)) (node (lf 8117288054694580748428) (lf 35738221944865) (lf 123710025212065) (lf 98966515908636)) (node (lf 8412526040113757855906) (lf 57179973926920) (lf 909419) (lf 126455917625396))) (node (node (node (lf 1140924423) (lf 139654620758136) (lf 1140924423) (lf 1140924423)) (lf 16040452263) (lf 50583239802900) (lf 140203773386943)) (node (lf 46732801187861) (lf 35738221977645) (lf 139103053766813) (lf 3293515)) (node (lf 6509830173) (lf 1597507) (lf 59930162520101) (lf 12080021539)) (node (lf 1384489) (lf 1794243) (lf 9298226494919463764140) (lf 138551351017536)))) (node (node (node (node (lf 1597573) (lf 17046683715) (lf 1597573) (lf 1597573)) (lf 483375) (lf 5436465223) (lf 1071986469257216176)) (node (lf 112709673787525) (lf 106114751766673) (lf 122060287959190) (lf 3244315)) (node (lf 5838659603) (lf 139101174472885) (lf 8523620447) (lf 3162479)) (node (lf 123156108116112) (lf 1026937276964839618) (lf 131407143297191) (lf 1925283))) (node (node (node (lf 10000343173) (lf 136353804124246) (lf 10000343173) (lf 10000343173)) (lf 4094042157) (lf 14966972559) (lf 2072789)) (node (lf 2951623176328392572936) (lf 32988906012692) (lf 4501428942933745877018) (lf 3260715)) (node (lf 102814874558611) (lf 8523341871) (lf 1008928926708973774) (lf 116557896908816)) (node (lf 55528894275589) (lf 963883583311200390) (lf 8121032745) (lf 11275165736))) (node (node (node (lf 4765048839) (lf 15435915366) (lf 4765048839) (lf 4765048839)) (lf 3288719399) (lf 15101206673) (lf 68727664902236)) (node (lf 84672462880915) (lf 4501284810151336230938) (lf 68725987057693) (lf 3350935)) (node (lf 4228128795) (lf 35738289045536) (lf 123709890961569) (lf 116558702215196)) (node (lf 1368103) (lf 745549) (lf 1958123) (lf 138550545711156))) (node (node (lf 1140924421) (lf 1450033) (lf 14832836821) (lf 140203706269886)) (node (lf 117108525670547) (lf 68723839311917) (lf 139103322218701) (lf 3244369)) (node (lf 4362346513) (lf 811075) (lf 486445941139456036) (lf 548899)) (node (lf 468400752277372964) (lf 5436448837) (lf 69826438094895) (lf 14362001475)))) (node (node (node (node (lf 1335443) (lf 125358553464916) (lf 1335443) (lf 1335443)) (lf 1433773) (lf 6375989319) (lf 1007715)) (node (lf 112711552966797) (lf 12953460905) (lf 136903762043093) (lf 3227941)) (node (lf 117657878806662) (lf 103915996946589) (lf 69825364418639) (lf 3309935)) (node (lf 319523) (lf 1630279) (lf 1071984270166769830) (lf 16912769148))) (node (node (node (lf 13221601413) (lf 126458870415456) (lf 13221601413) (lf 13221601413)) (lf 7315365933) (lf 5436465169) (lf 1745077)) (node (lf 7674638256168252850312) (lf 103366241058964) (lf 122060556427418) (lf 3211569)) (node (lf 102265051635858) (lf 17114341567) (lf 53332690051105) (lf 126453501706256)) (node (lf 99517413531813) (lf 4765294601) (lf 15638257833) (lf 139649252048936))) (node (node (node (lf 13355786375) (lf 139653412798566) (lf 13355786375) (lf 13355786375)) (lf 4228243495) (lf 5704933395) (lf 68726725247036)) (node (lf 5704425491) (lf 104466222637210) (lf 105180088500219139439820828) (lf 3342661)) (node (lf 6375858199) (lf 106115691323553) (lf 1013431976714764448) (lf 126454307012636)) (node (lf 10847144907794593103878) (lf 12175328519692063703106) (lf 13429720636300764741676) (lf 116561118134336))) (node (node (lf 139273) (lf 35737416605737) (lf 1761367) (lf 3195139)) (node (lf 117110136348821) (lf 68723570810909) (lf 139103053717661) (lf 3277139)) (node (lf 6509830173) (lf 5704884293) (lf 1062977070777794724) (lf 14227767331)) (node (lf 97318121824421) (lf 7315497029) (lf 16040911055) (lf 15301640259))))) (node (node (node (node (node (lf 155655) (lf 1925187) (lf 155655) (lf 155655)) (lf 8560081976655523119240) (lf 15906513101) (lf 9372022478413690945710)) (node (lf 79174032212100) (lf 11215908654132681342992) (lf 51682885550102) (lf 3326211)) (node (lf 954862087519248516) (lf 106115557187765) (lf 69825498701915) (lf 3342687)) (node (lf 6510092321) (lf 6778560517) (lf 495453140528414790) (lf 15033720928))) (node (node (node (lf 2483101701) (lf 138552693194836) (lf 2483101701) (lf 2483101701)) (lf 1532079) (lf 4058707078566841466894) (lf 679987)) (node (lf 5301739535) (lf 3557187603) (lf 136354476007636) (lf 3211559)) (node (lf 17593662603272) (lf 1564735) (lf 123710025195735) (lf 85771570872336)) (node (lf 1351717) (lf 5839052807) (lf 57731273498665) (lf 11274838056))) (node (node (node (lf 1006706695) (lf 139653010145376) (lf 1006706695) (lf 1006706695)) (lf 11611185293) (lf 6510223377) (lf 8389615675)) (node (lf 3422724115) (lf 1360022) (lf 68725718605909) (lf 3227955)) (node (lf 51131384602653) (lf 1581121) (lf 53332622934048) (lf 10469269532)) (node (lf 125905424130181) (lf 57179973926980) (lf 1117020816129425576) (lf 117659824472116))) (node (node (node (lf 13355901063) (lf 17046683755) (lf 13355901063) (lf 13355901063)) (lf 11879702671) (lf 51132995624981) (lf 69827176546366)) (node (lf 3556941829) (lf 33539064504349) (lf 123709890977949) (lf 3195211)) (node (lf 1318945) (lf 869299194305052832) (lf 106993846205060452603936802) (lf 139648446742556)) (node (lf 15503581351) (lf 1695939) (lf 16980484301) (lf 12885778496)))) (node (node (node (node (lf 1106053) (lf 16644595832) (lf 1106053) (lf 1106053)) (lf 483373) (lf 15906480269) (lf 15638077617)) (node (lf 42333143965709) (lf 11879702673) (lf 122609976533143) (lf 3178773)) (node (lf 188423) (lf 139100906021021) (lf 6510338135) (lf 3244397)) (node (lf 123708011454621) (lf 125908377247941) (lf 495453140528185382) (lf 15436374118))) (node (node (node (lf 4630683653) (lf 126458199326806) (lf 4630683653) (lf 4630683653)) (lf 1053944579064430754) (lf 14966972615) (lf 2040021)) (node (lf 44532435656713) (lf 29140480991253) (lf 8255152219) (lf 3162411)) (node (lf 2147647496) (lf 69823350956079) (lf 140202833862863) (lf 105562780467216)) (node (lf 55528894308389) (lf 98531217821735768159698950) (lf 8121032805) (lf 123156577386536))) (node (node (node (lf 1543626759) (lf 136354743648356) (lf 1543626759) (lf 1543626759)) (lf 15906218125) (lf 15101206733) (lf 68727732019293)) (node (lf 5570224147) (lf 4094124083) (lf 53332555767837) (lf 3244349)) (node (lf 8117414157133615939732) (lf 292768064666468384) (lf 123710025179297) (lf 105563585773596)) (node (lf 8412490009117514285188) (lf 57179973910536) (lf 876643) (lf 12080472116))) (node (node (node (lf 2751537159) (lf 139654889193596) (lf 2751537159) (lf 2751537159)) (lf 12819226767) (lf 46734747664404) (lf 17114710238)) (node (lf 46732801122309) (lf 35738221977629) (lf 123709890928845) (lf 3342667)) (node (lf 270353) (lf 565315) (lf 55531981545509) (lf 12080930868)) (node (lf 26940786663461) (lf 1925339) (lf 1957999) (lf 139650862661696)))) (node (node (node (node (lf 1204359) (lf 17047249022) (lf 1204359) (lf 1204359)) (lf 876591) (lf 6376005711) (lf 130857723101360)) (node (lf 95118293082253) (lf 12953460909) (lf 118761685827734) (lf 3293467)) (node (lf 5838659591) (lf 106115557073053) (lf 69825364451415) (lf 3211631)) (node (lf 123158188531856) (lf 954875284410613892) (lf 130857454854342) (lf 16643981347))) (node (node (node (lf 11074084997) (lf 138552827412566) (lf 11074084997) (lf 11074084997)) (lf 7315267629) (lf 16040714383) (lf 2072757)) (node (lf 7674566190327676371080) (lf 29140413874196) (lf 14967087323) (lf 3309867)) (node (lf 120407060603027) (lf 12953575611) (lf 1144037465621479630) (lf 117657408552976)) (node (lf 88253503491431971867082756) (lf 1035941177349128326) (lf 15638257893) (lf 15771959336))) (node (node (node (lf 9597689991) (lf 15772467302) (lf 9597689991) (lf 9597689991)) (lf 4228259887) (lf 1008921229322190992) (lf 68727664902204)) (node (lf 1220629) (lf 12819341499) (lf 68725718556749) (lf 3178821)) (node (lf 4228128791) (lf 35738154827808) (lf 123709890896033) (lf 117658213859356)) (node (lf 56628003282983) (lf 647235) (lf 1941613) (lf 139650057355316))) (node (node (lf 2751537157) (lf 35737416622121) (lf 14564368581) (lf 140203706269886)) (node (lf 117110136283283) (lf 68723839311901) (lf 123709890863261) (lf 3293521)) (node (lf 6510092321) (lf 1614019) (lf 468429893160960036) (lf 1597475)) (node (lf 468396903785332744) (lf 6241787981) (lf 13503516619794991923246) (lf 14362894422)))) (node (node (node (node (lf 1597587) (lf 126458065109076) (lf 1597587) (lf 1597587)) (lf 1417379) (lf 7449731143) (lf 1007699)) (node (lf 918828891648401540) (lf 11879653521) (lf 136904298930391) (lf 3260709)) (node (lf 2214780949) (lf 139100905971869) (lf 6376054863) (lf 3342703)) (node (lf 417827) (lf 5839118407) (lf 130857387475110) (lf 17046683683))) (node (node (node (lf 11074183301) (lf 15033262176) (lf 11074183301) (lf 11074183301)) (lf 11879686309) (lf 53331750412305) (lf 2039929)) (node (lf 7674638256168252833928) (lf 12819161239) (lf 1810525) (lf 3244337)) (node (lf 119857237680274) (lf 140200686117039) (lf 53332689952801) (lf 15771762704)) (node (lf 95119098552453) (lf 5436399625) (lf 136904835915945) (lf 105565196386356))) (node (node (node (lf 10134610055) (lf 16643981419) (lf 10134610055) (lf 10134610055)) (lf 7449468967) (lf 6107619411) (lf 139104060407996)) (node (lf 46732801122323) (lf 1548349) (lf 105181121531399715726917660) (lf 3211591)) (node (lf 423355958903881742) (lf 106115557105825) (lf 1013431976714698912) (lf 10469859356)) (node (lf 11745435815) (lf 1695949) (lf 13429788191944845393964) (lf 117660629778496))) (node (node (lf 2751602697) (lf 26941055115281) (lf 52232641372183) (lf 3227907)) (node (lf 117110136283269) (lf 68723570745373) (lf 139103053652125) (lf 3178845)) (node (lf 35736342732817) (lf 6778626117) (lf 1892455) (lf 14228414548)) (node (lf 128104984289447) (lf 7315628109) (lf 16040911023) (lf 15302418532))))) (node (node (node (node (node (lf 548871) (lf 1597547) (lf 548871) (lf 548871)) (lf 1044928033423917192) (lf 14832738501) (lf 16040960209)) (node (lf 92368171745412) (lf 106114751783081) (lf 122610110881991) (lf 3350935)) (node (lf 1237015) (lf 106115557187741) (lf 6510338139) (lf 3309923)) (node (lf 53330676293649) (lf 55531042086981) (lf 495453140528414758) (lf 15301640227))) (node (node (node (lf 4630585349) (lf 139652204838996) (lf 4630585349) (lf 4630585349)) (lf 1925295) (lf 14027448519) (lf 67076786634802)) (node (lf 9961593105863934074886) (lf 11289668610479358230546) (lf 1794139) (lf 3227943)) (node (lf 2147663892) (lf 4362592315) (lf 140202833862875) (lf 10939924496)) (node (lf 29140078370853) (lf 6912794631) (lf 8121032807) (lf 13087604776))) (node (node (node (lf 1543577607) (lf 126459138850916) (lf 1543577607) (lf 1543577607)) (lf 15906218149) (lf 12396644407632502292496) (lf 8523833435)) (node (lf 5570207763) (lf 12752044182) (lf 51133398294557) (lf 3277107)) (node (lf 103914654638235) (lf 35738356260913) (lf 53332622835744) (lf 10940022812)) (node (lf 99517413499013) (lf 43985163288584) (lf 1925227) (lf 123157382692916))) (node (node (node (lf 13356032135) (lf 17047576702) (lf 13356032135) (lf 13356032135)) (lf 12819226791) (lf 51132995510293) (lf 69827176415294)) (node (lf 5704425477) (lf 68723570860085) (lf 139103053766869) (lf 3244363)) (node (lf 270365) (lf 106115624206496) (lf 1876069) (lf 11274616867)) (node (lf 15503515783) (lf 1794255) (lf 16980484269) (lf 15772155968)))) (node (node (node (node (lf 1204357) (lf 16912449603) (lf 1204357) (lf 1204357)) (lf 876589) (lf 8707854109071898083468) (lf 130857723298000)) (node (lf 9887797121271134789636) (lf 106114751766697) (lf 122060287959238) (lf 3227925)) (node (lf 712727) (lf 106115557138605) (lf 69825498701903) (lf 3309933)) (node (lf 123708011454609) (lf 117111747289221) (lf 131407277777095) (lf 1925155))) (node (node (node (lf 4630814725) (lf 14362173526) (lf 4630814725) (lf 4630814725)) (lf 1417261) (lf 16040714439) (lf 2039989)) (node (lf 44533509398537) (lf 33538661720085) (lf 6376087635) (lf 3195179)) (node (lf 1269787) (lf 8523358271) (lf 140202699612375) (lf 9664225296)) (node (lf 55528088969221) (lf 127008023109831) (lf 66527500738601) (lf 125355600674856))) (node (node (node (lf 2617434119) (lf 138553766936676) (lf 2617434119) (lf 2617434119)) (lf 8707709976289488437388) (lf 123709085556881) (lf 68727731888189)) (node (lf 10134659219) (lf 4094124059) (lf 68725987057741) (lf 3277117)) (node (lf 8117414155484147122316) (lf 35738289143856) (lf 123710025113761) (lf 10469531676)) (node (lf 8412526037914533249156) (lf 647245) (lf 1007723) (lf 15772057652))) (node (node (lf 73735) (lf 16040583343) (lf 414377900465750036) (lf 17114710206)) (node (lf 83418980840616371454885892) (lf 68723839311925) (lf 139103322218709) (lf 3178833)) (node (lf 532513) (lf 581699) (lf 59930162274341) (lf 12885426211)) (node (lf 22542605918217) (lf 1053962173398220994) (lf 69826438291535) (lf 14227767363)))) (node (node (node (node (lf 1335431) (lf 117661971955796) (lf 1335431) (lf 1335431)) (lf 876603) (lf 7449747535) (lf 130857454665904)) (node (lf 112710479126669) (lf 11879686289) (lf 122060220711062) (lf 3178789)) (node (lf 14429642899) (lf 139101174472877) (lf 6376087639) (lf 3244399)) (node (lf 1335331) (lf 1026932878448541828) (lf 130857454854310) (lf 16644333688))) (node (node (node (lf 13221568645) (lf 139652339056726) (lf 13221568645) (lf 13221568645)) (lf 4094009381) (lf 1712209) (lf 1876181)) (node (lf 7674638247921714299016) (lf 32988905898004) (lf 14832853147) (lf 3326251)) (node (lf 120409073885339) (lf 140200686117051) (lf 1843297) (lf 123154966773776)) (node (lf 88255274378863047984037892) (lf 5436399685) (lf 128108608659625) (lf 136350717116456))) (node (node (node (lf 10134560903) (lf 136354877866086) (lf 10134560903) (lf 10134560903)) (lf 3288719375) (lf 5839167571) (lf 68727664771132)) (node (lf 1946329107) (lf 12685107355) (lf 68725718556701) (lf 3227973)) (node (lf 6375612439) (lf 106115691421873) (lf 1013431976714764496) (lf 123155772080156)) (node (lf 56627600613383) (lf 745551) (lf 68726792429645) (lf 12885450816))) (node (node (lf 73733) (lf 26941189333009) (lf 14564368533) (lf 3162371)) (node (lf 99516339626117) (lf 33538661785629) (lf 139103322218653) (lf 3342673)) (node (lf 2214830097) (lf 1630403) (lf 486445941139210276) (lf 1335363)) (node (lf 468400752277372936) (lf 7315529805) (lf 13503584176538449985582) (lf 15033172035)))) (node (node (node (node (lf 873787397950718084) (lf 14227955796) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532077) (lf 5302181903) (lf 1007667)) (node (lf 918828892453732493) (lf 12953460881) (lf 136904298930389) (lf 3309861)) (node (lf 1543675913) (lf 139100905906333) (lf 8523604055) (lf 3252619)) (node (lf 811043) (lf 6912860231) (lf 1908841) (lf 17046986878))) (node (node (node (lf 13221798021) (lf 15772418144) (lf 13221798021) (lf 13221798021)) (lf 12685025453) (lf 6510223437) (lf 16712007896)) (node (lf 1204243) (lf 12752044182) (lf 53332555817045) (lf 3260721)) (node (lf 119859250954395) (lf 17114325179) (lf 53332555735073) (lf 136349106503696)) (node (lf 125905692598437) (lf 7047012361) (lf 16712016101) (lf 12080144436))) (node (node (node (lf 11208351879) (lf 16644923512) (lf 11208351879) (lf 11208351879)) (lf 7449600047) (lf 5839151123) (lf 2089087)) (node (lf 1946329093) (lf 35738222026805) (lf 105181121517887267174711324) (lf 3227975)) (node (lf 423372451980984342) (lf 869299194305052832) (lf 1013431976446263456) (lf 15771861020)) (node (lf 11342766215) (lf 1679555) (lf 16980484325) (lf 123158187999296))) (node (node (lf 335881) (lf 35737416605713) (lf 51682885648454) (lf 3252619)) (node (lf 810733704834072708) (lf 95507501207548606221221916) (lf 8265136760400524181660) (lf 3277149)) (node (lf 53330676293661) (lf 5167947781) (lf 61029808365639) (lf 14362001443)) (node (lf 128104984289445) (lf 3984911095072614285324) (lf 17114718415) (lf 15435874371))))) (node (node (node (node (node (lf 548883) (lf 1925315) (lf 548883) (lf 548883)) (lf 1044931881915957384) (lf 13758931085) (lf 15906709713)) (node (lf 92368641532038) (lf 106114751783057) (lf 122610110881943) (lf 3260685)) (node (lf 188435) (lf 139101174472891) (lf 53332690001999) (lf 3178861)) (node (lf 106113677893777) (lf 55531042021381) (lf 4058752127208773959718) (lf 15302156388))) (node (node (node (lf 1409392645) (lf 123159664394326) (lf 1409392645) (lf 1409392645)) (lf 1532067) (lf 14966989007) (lf 2072825)) (node (lf 113809185431687) (lf 1482805) (lf 6376104027) (lf 3309863)) (node (lf 1476558856) (lf 69823350956091) (lf 123710025162959) (lf 92368640737296)) (node (lf 55528357437477) (lf 56630687948871) (lf 66527500754985) (lf 116559507521576))) (node (node (node (lf 2617319431) (lf 15301697636) (lf 2617319431) (lf 2617319431)) (lf 12684992653) (lf 15101206735) (lf 8523833403)) (node (lf 1812127763) (lf 1531963) (lf 53332555767885) (lf 3309875)) (node (lf 6936696433977169445004) (lf 35738356162593) (lf 53332488618016) (lf 92369446043676)) (node (lf 6641602578041397330052) (lf 57179302821896) (lf 893035) (lf 125356405981236))) (node (node (node (lf 1122313) (lf 138555109113976) (lf 1122313) (lf 1122313)) (lf 11745419407) (lf 50583239802948) (lf 69826371108926)) (node (lf 5704687637) (lf 68723570860061) (lf 121510733455517) (lf 3260747)) (node (lf 4362346525) (lf 106115489988768) (lf 59930162520133) (lf 11275624488)) (node (lf 8486285992611741450374) (lf 1925327) (lf 15906480301) (lf 136352327729216)))) (node (node (node (node (lf 1335429) (lf 16913031292) (lf 1335429) (lf 1335429)) (lf 385059) (lf 1695823) (lf 130857723297968)) (node (lf 86321394720901) (lf 11879686313) (lf 999917878962077846) (lf 3277077)) (node (lf 5838659591) (lf 106115557138589) (lf 6510338127) (lf 3342701)) (node (lf 105563922071696) (lf 125908377182341) (lf 128108608413863) (lf 1335403))) (node (node (node (lf 9463472261) (lf 15772336214) (lf 9463472261) (lf 9463472261)) (lf 3288703013) (lf 13893165199) (lf 2072805)) (node (lf 44533509529617) (lf 32988906012708) (lf 8255168603) (lf 3244331)) (node (lf 10404369013426366930962) (lf 8523341883) (lf 140202699579599) (lf 13087408144)) (node (lf 55528894341157) (lf 127008023044231) (lf 7047258153) (lf 126455112319016))) (node (node (node (lf 4764917767) (lf 139653278580836) (lf 4764917767) (lf 4764917767)) (lf 1433647) (lf 14027432081) (lf 68726792364093)) (node (lf 10403111059) (lf 4228341811) (lf 53332555702301) (lf 3326269)) (node (lf 8117414157133615890572) (lf 35738289143840) (lf 123709890961617) (lf 13087506460)) (node (lf 8412526040113556504708) (lf 630851) (lf 1941739) (lf 136351522422836))) (node (node (lf 2751537159) (lf 16040452239) (lf 50583239688212) (lf 17114579134)) (node (lf 99516339626131) (lf 35738221912093) (lf 123709890928797) (lf 3211601)) (node (lf 794657) (lf 680003) (lf 486445941139456068) (lf 12886237248)) (node (lf 26940786647049) (lf 1679437) (lf 69826438291503) (lf 14228676692)))) (node (node (node (node (lf 1597575) (lf 123159530176596) (lf 1597575) (lf 1597575)) (lf 10994736881380318609442) (lf 5436465167) (lf 129757943038128)) (node (lf 112710479093893) (lf 106114751733905) (lf 123709622509781) (lf 3195173)) (node (lf 14429642887) (lf 139101174472861) (lf 8523604059) (lf 3285391)) (node (lf 303139) (lf 1026937276495052932) (lf 127558852591782) (lf 16912449571))) (node (node (node (lf 11074117765) (lf 125359358771296) (lf 11074117765) (lf 11074117765)) (lf 7315234853) (lf 6510223439) (lf 1876149)) (node (lf 7674638256168252850316) (lf 12148056213) (lf 14967070875) (lf 3178801)) (node (lf 120409073868947) (lf 12953575599) (lf 53332690051153) (lf 125353990062096)) (node (lf 88255274414894044026257412) (lf 7047012421) (lf 16712016103) (lf 138549740404776))) (node (node (node (lf 11208302727) (lf 138553901154406) (lf 11208302727) (lf 11208302727)) (lf 7449485359) (lf 6107603027) (lf 563017030879117372)) (node (lf 3556941843) (lf 12819325083) (lf 68725718491165) (lf 3293509)) (node (lf 6375858209) (lf 106115691421857) (lf 8302034753247350751392) (lf 125354795368476)) (node (lf 10846892702916925472774) (lf 876623) (lf 68726792429613) (lf 13087801408))) (node (node (lf 2751602697) (lf 35737416622097) (lf 990910679573102740) (lf 3187075)) (node (lf 117108525670533) (lf 68723570810925) (lf 121510330736797) (lf 3162451)) (node (lf 4362346525) (lf 1613893) (lf 15638241445) (lf 1597603)) (node (lf 468400752277356552) (lf 6241755205) (lf 17114718439) (lf 15033983072)))) (node (node (node (node (lf 1089541) (lf 15772319828) (lf 1089541) (lf 1089541)) (lf 1925293) (lf 7449862223) (lf 811091)) (node (lf 918828892453707908) (lf 7084346957107568115856) (lf 123159866687700) (lf 3326245)) (node (lf 2214780937) (lf 9298023808194401697964) (lf 8523604047) (lf 3187075)) (node (lf 1351843) (lf 5302181895) (lf 66527500755045) (lf 98967321215016))) (node (node (node (lf 7231862348606289805445) (lf 136354475212896) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906250925) (lf 5436448785) (lf 8523849851)) (node (lf 1543675923) (lf 1556646) (lf 68725987057755) (lf 3326257)) (node (lf 119859250946194) (lf 17114325167) (lf 53332622934096) (lf 138548129792016)) (node (lf 99517145063557) (lf 5436383241) (lf 15638241449) (lf 13087703092))) (node (node (node (lf 13355835527) (lf 16912449643) (lf 13355835527) (lf 13355835527)) (lf 11879702695) (lf 102157552558725185994768402) (lf 69826438225983)) (node (lf 3557007381) (lf 35738222026781) (lf 123709890978005) (lf 3342663)) (node (lf 423372451980984334) (lf 106115624304816) (lf 1013430876934635680) (lf 136349911810076)) (node (lf 15503532199) (lf 1794253) (lf 15906676941) (lf 125357211287616))) (node (node (lf 92918464454791) (lf 35737416572945) (lf 51682885648406) (lf 3260675)) (node (lf 954862087519248530) (lf 95509714830349899919622172) (lf 1826911) (lf 3293533)) (node (lf 4362346513) (lf 6778691653) (lf 56631493189671) (lf 14362632278)) (node (lf 792726454291169416) (lf 14027432133) (lf 17114718383) (lf 15436636262))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x492436c3a108f9 0xc6415c486f81ce 0xae2438c0f5038a 0x1992439c0f5037e) (w 0x115423f48758c7e 0x194430d846690ef 0xcd419d822a90f3 0x21f630d866490f7)) (q (w 0xac243fc50b0905 0x14bc246488181ce 0x221626685429107 0x5240a782d5027d) (w 0x2226311847e910f 0x1952445c45508d1 0x37c158488d8c7e 0x21fe086887e911f))) (q (q (w 0x22463e885dd0f8d 0x224e41185dd1031 0x18b444ac63310cd 0x22662b08582912f) (w 0x1b8a44dc45508f9 0x187c2b9489d8e42 0x22860ef8596913f 0x11f4451c61b0cc1)) (q (w 0x229e2cf8836914b 0xd9a454c28d0455 0x189c3e848ab8532 0x196a457c62d115b) (w 0x18c441048b18bba 0x1f0245ac6271167 0x22e631988b78c62 0xf6435987010dd1)))) (q (q (q (w 0x189c3e748bb842e 0x77416148bd8c66 0x107421088a4917f 0x108614c835e883b) (w 0x1ad2452c1b90571 0x15ca35ac2170d0a 0x8ec11548c18c42 0x1e54405801c9187)) (q (w 0x23162f1865a9017 0x76c15e48c789f6 0x232e19e822a9193 0x11aa466c5d30cb5) (w 0x191433248cf88aa 0x234e278855491a3 0x85a46ac62308d5 0x4cc25c46b38d66))) (q (q (w 0x235e14c83648267 0xb0a46cc87d08fd 0xbe432a48db8342 0x188c15848dd89a2) (w 0x23860b9854291bf 0x22761ec889d0e25 0xcb41a848e38be6 0x19ea473c17311cb)) (q (w 0x2435788e98e3a 0x23b6196887491d7 0xf6400488e90dc9 0x23be30c857091d3) (w 0x119a478c50908f9 0xc7411548f386fe 0x6ac2b9430b8616 0x23de288854491eb))))) (q (q (q (q (w 0x15ba341c6850d05 0x23e623386858c3e 0x23b247dc1ab03e1 0x3a423448fd89fe) (w 0x68c15948ff8996 0x240e17686549203 0x16bc2b949058c7e 0xccc1b049078356)) (q (w 0x242e22185449213 0x121431e490d8a22 0xdfc3ef490f8cd6 0x185411f860c9223) (w 0x19ac242849e847f 0x163c29a84610c7a 0x18ac40a49138b22 0x8fc2f44915921e))) (q (q (w 0x18ac24f49178c1a 0x14d423c89198c7a 0x163c48989150b1e 0xbb41a949138b22) (w 0x246e2128614922b 0x194a48ec10d0251 0x414094491f8ba6 0x248e2d781f29243)) (q (w 0x1e9c492c1ab00fa 0x20640e881df124f 0x18ac31687c10c52 0x24ae07087489253) (w 0x22496c4350a8d 0x213a33dc67d0cf6 0x11a233ec1ab0c52 0x24c6073892f8c46)))) (q (q (q (w 0x39c498867d0565 0x244c0ef84c90f72 0x127c31e467d9252 0x24a4230858f0a6a) (w 0x24c61bf846e9227 0x24ce14e818706cd 0xd7a49ac9310fbd 0x1d5a49bc26504be)) (q (w 0x114c0c3846f06fe 0x185430783670806 0x114c30649398a6a 0x8ac1f085cf1277) (w 0xccc49c8293053a 0x18f424489370582 0x68429a8629126a 0xbb416d85910b1e))) (q (q (w 0x132431f865505f2 0xeb449480e70cfa 0x24bc159467d9226 0x24be0b7812a9227) (w 0x10d4306493980fa 0x39c2648930927b 0x185420185e8927f 0x16bc1e349418c1e)) (q (w 0x251628885429287 0x16bc4a3c37f078d 0x1e7c3e3894980fa 0x77c1cc862d0c52) (w 0x250a33ec67d1252 0xdfc3e3492980fa 0x252e35a871a9287 0x7d24a6c3f90ca1)))))) (q (q (q (q (q (w 0xc8c331494f80fa 0x23ae475821692a3 0xbb4073861d0561 0x1e843cf89039206) (w 0x1abe357821692a7 0x2556234861b0ca1 0xf1a4abc6190add 0x1b941ec495980fa)) (q (w 0x256e181822a8dcb 0xc2618c83090455 0x19524aec7e50e96 0x2586233895f8c36) (w 0xaca4b1c0670255 0x39c159496591aa 0x24ae073892a92cf 0x1c9a4b4c0930499))) (q (q (w 0x19924b5c07d00f2 0x19d4004496d8c3a 0x39c09546758cee 0x5bc03e88af0cef) (w 0x19f431381df0f6e 0x25c6086812492df 0x150a4b9c39910fd 0x5e42a149758996)) (q (w 0x25e60b7897092ef 0x120a4bdc3390cd9 0xc8c160497d820a 0x65c0cd896692ff) (w 0x260e27f85429303 0x261608280d30249 0x252a4c3c16312e1 0x199412e85f3064e)))) (q (q (q (w 0x1d4095494b8cc2 0x248e0d589229313 0x4aa4c5c07d0251 0xbb448f498d81c6) (w 0x189c33e8822923f 0xdd41d8467d92de 0x2da4c7c06512df 0x187432a49918126)) (q (w 0x4924cac2b11327 0x18fc46e499781ae 0x26661c7847691bb 0x21d24cdc1ab0569) (w 0x267e196899d8a22 0x26863d485090f71 0x19f24d1c1df0f41 0x3a4158467d8c56))) (q (q (w 0x269e17682ae934b 0xc7a4d4c50b11c1 0x41424049ab85aa 0x238628888e0935b) (w 0x150a4adc30d12b5 0x10ac1d849af8a16 0x1941ba890f0cd6 0x20921d8c5910b1e)) (q (w 0x18a4315884f1292 0xe641d881df0f72 0x163e1bb84768763 0x1646179817706a5) (w 0x243e28e832d0cc9 0x26c615986210ae1 0x3a44d9c4d51115 0x1854201860e936b))))) (q (q (q (q (w 0x26de13380a88807 0x26e600c80150231 0x26ee1d0851d0905 0x26f6240861f0b05) (w 0x11a24dfc28906c9 0x149c24649c189aa 0xd940c583209387 0x271e291848c938b)) (q (w 0x27261bf889f08d5 0x53a4e5c1151015 0x14a433749cd8316 0x124a4e8c339139f) (w 0x256a4e9c4950a96 0x1f024eac31110c2 0x8aa4ebc62b10ee 0x8aa4ecc3050626))) (q (q (w 0x244423549db8526 0x277e0c5836693bb 0x278603180650585 0x278e2f685ef1175) (w 0x15524f2c61f0b11 0x16dc31e49e78976 0x27ae0e8858493d3 0xd941b3833713b1)) (q (w 0x8ac4ec890893db 0x24264f682930512 0x11aa4f7c28912b5 0x15724f8c4551286) (w 0x157a4f9c4470a4e 0x15624fac44b09e6 0x157a4fbc52309c6 0xc8c43a49f9886a)))) (q (q (q (w 0x20cc28e886a93f7 0xccc19b89da93fb 0x120a4edc36106ce 0xccc11549ff8742) (w 0x280e19c82be9403 0x164a502c4970921 0x147443a4a078bd6 0x282e1d084809413)) (q (w 0x165a461c2611185 0x17dc3354a0d80b2 0x1a0e3418008941f 0x26fa508c5b30b2d) (w 0x79416149bf866e 0xd9419b895a9427 0x17dc0f34a1586ce 0x285e33682bf0bfe))) (q (q (w 0xafa465c33f1195 0x2866336826984d2 0x99616082650585 0x124250dc5610b09) (w 0xc8c15e4a1d8a52 0x288619182be943f 0x2ea511c8cb0581 0x15842c44a2588a2)) (q (w 0x243a514c3a1144f 0xce41604a2b8c7e 0xc1c4df822a945b 0xc1c1154a2f862a) (w 0xe645034a31862a 0x28ce07489c0940f 0xc8610c82230641 0x19ba51ac63f0cc5))))))) (q (q (q (q (q (q (w 0x27bc4ed4a378646 0xdfc42649ef942a 0xdc12181ca942b 0x17602e89b68397) (w 0x180a0e5c19f0395 0xdd41d942438ba2 0xe461b983908767 0xe521c9c3730725)) (q (w 0xdcc1cb439586e6 0x79e0d081e6872f 0x71a2f4c5cf0bd1 0x67c0e641c7833e) (w 0x73e0cf81ce839b 0x230a0e4c19f0391 0x171c2ed4603833e 0x17662e385d88bb7))) (q (q (w 0x7620ebc19903ad 0x66c15241d98332 0x117e1b7845e854b 0xeaa1c4c36b0711) (w 0x65c0d943ab86da 0x17d62e485f48367 0x158a2f9c5c90be5 0x65c0da45638b96)) (q (w 0x6de0cb81b6836b 0x28a2461c76f12b9 0x4344dd495d8b42 0x107628c841c936f) (w 0x278a4ddc4d112ed 0x1a0400449e38b92 0x19e633c80088d03 0x85a004c67f0011)))) (q (q (q (w 0x1ab410b467f8d56 0x85e35882168d57 0xa92356c6c30549 0x1b1c15246b18d8a) (w 0xa9636082a48d87 0xf62360c6e107b1 0x1b9c1ec46c58dc6 0x1b8637483d88d8f)) (q (w 0x117a1ecc6eb07b1 0x1bdc22f46e38df2 0x158e382856288bf 0x1c42350c71f0d41) (w 0x1c7c33f46e78e3e 0xa9638f82a48cff 0x117a360c71f0d81 0x1c8434b445f8e3e))) (q (q (w 0x1ba639087088d2f 0x1aaa33cc7210cf1 0x1c8436246ab8e42 0x1a3638e868c8d8b) (w 0x1a9234cc71d0d31 0x1c7436a46a58e3a 0x1b7638e86dc8dab 0x1a6a356c71d0d59)) (q (w 0x1c5c343469b8e2e 0x1af638b86bc8d0f 0x85a004c7170011 0x1c5c36342178e2e) (w 0x1a2638086888d8f 0x1b5a349c7010d25 0x1c0437946d78e02 0x1bce38086fe8dd7))))) (q (q (q (q (w 0x1b82340c7010d01 0x1b4434f46e18e02 0x1aa636886a88d3f 0x1afa367c6d10d9d) (w 0x201c00e46bf8da2 0xf8e1f1801c8da3 0x721b9c3730039 0x201400e46f78ee6)) (q (w 0xda61b4801c8df3 0x721bac3750039 0xfa400e43dd87ba 0x1bfe3d2801c87d3) (w 0x72380c7fb0039 0x1f5c00e47058fde 0x1c46407801c8e13 0x7238bc8130039))) (q (q (w 0x1ffc00e471d8fe6 0x1c863fb801c8e3f 0x723b9c7bf0039 0x1d3c00e472f8e5e) (w 0x6e00d83ec803b 0xfb23a7c77707d9 0x5c1f640118022 0xfb63c8874e802f)) (q (w 0x1bda368c7910da1 0x1e3c37c46f7832a 0xda63ba83688df3 0x1bfa2b1c19d0ac5) (w 0x1e1c38046ff8ece 0x1c163bd87048e03 0x1c42384c76f0e11 0x1e7438b47118f32)))) (q (q (q (w 0x1c763bf871c8e2f 0x1c8238fc78b0e3d 0x1dac3b947218f06 0x1c96392872e8e9f) (w 0xaca00ec7450039 0x6ac4d8472f8c42 0x1dce0d585748e8b 0x6ac3bbc8c1055d)) (q (w 0xbac17687608f23 0xa8c15088ea8f4b 0xad415881a90f7f 0x5c00d880a8faf) (w 0x18323f7c85d0022 0x5a3f9c5df0896 0xd3a3fbc5250a56 0xbac1a947fb865a))) (q (q (w 0x201617587fa8fff 0x171c11983f91175 0x1f22403c5710ae6 0xe8c33d480f8742) (w 0x204e23f848308ba 0xdec045843f07f9 0x1b82045c5d509ae 0x213a1fec51b0a2a)) (q (w 0x16ac42744d786fe 0x28a62d588189363 0x28e617682f30e91 0x14ac51dc4470aa9) (w 0x28fe2d587c6947b 0x180a520c5ab1099 0x81c10282bf067a 0x1652521c1df0b72)))))) (q (q (q (q (q (w 0x291e2fb8a4583be 0xa445004a498b7e 0xa461b38361050e 0xa1c500c33706c9) (w 0x53a525c2911462 0x1942526c2b90396 0x23a2527c5710c32 0x11ba528c45908ae)) (q (w 0x3840954a5381c2 0xae40d1857294ab 0x11bc23380d30c3e 0x296646a82b094af) (w 0x23ae0e981d511d5 0x1c12468c50311a1 0x3740954a5b81de 0x297e282854294bb))) (q (q (w 0x17ac530c4ff0cd5 0x6640cb81f094c7 0x299e25e846694cb 0x12f4534c5030a85) (w 0x29b625d88cc94d7 0x492537c4bd14bd 0x29ce06c8a71820e 0x1b3253ac52d0fdd)) (q (w 0x1a3a53bc301042e 0x13045344a798012 0x29ee06a868094d3 0x4400b801b0e11) (w 0x29fe04780ba94fb 0x1f4540c37f0795 0x4400b87169507 0xcbc3324a8590ca)))) (q (q (q (w 0x2a260858128950f 0x15c43c24a8b80d6 0x1c5a546c197033a 0x13242a34a8f822e) (w 0x1734329885e9523 0x1b2417e4a938b8e 0x2a5e01c8394952b 0x17343284a99880e)) (q (w 0x2a7632186549537 0x45c4e54a9f85ce 0x94c12b86629397 0xdbc1b584669543) (w 0x94c12b86669547 0x8341098282954b 0x2aa608588e8954f 0x1ac094804d03e5))) (q (q (w 0x2ab6516886a9557 0xa0c2ed86e90d71 0x176a374c23307ea 0x23e2557c6c10e0e) (w 0x171c5574ab186fe 0x1ada559c233155f 0x2ade1418ab58cfe 0x1bb255cc02b0ae9)) (q (w 0x8cc2ed4abb8d82 0x2afe015812a957b 0x24a2560c07d0255 0x15c2561c36d06d6) (w 0x1ab43574ac58b96 0x198a564c2cf158f 0xce43374acb8be6 0x45c08a8710959b))))) (q (q (q (q (w 0xe0c2828aa8959f 0x41424a83991252 0x10f40958129017e 0x1e5c42f841300fa) (w 0x150c31984ff101a 0x2a6a568c16f0a8e 0x65c0f94a9b8b8e 0x8c432c4ad38332)) (q (w 0x23e256bc5d715ab 0x2b4a56cc5d5070a 0xb8454e4adb80fa 0x2b0c28286c495bb) (w 0x1ae432186510baa 0x2b5c54d8283156e 0x19ea56fc5470826 0x7cc083810b035a))) (q (q (w 0x2b86372807d0252 0x1ff42e985f70c25 0xdc440885870ade 0x2b822c3c36d06d6) (w 0x161c2098a9b0a0a 0x19422c3c547086a 0x2b862ea83f112ae 0x2b7c12b82510b0d)) (q (w 0x5bc2a38ae104e2 0x141445d458795b6 0x2b842098a9b1586 0x9cc56d8add0a8e) (w 0x161e0b78ad70b0e 0x3b256bc5690c49 0x110c2c34a7994f2 0x2b440b785470a22)))) (q (q (q (w 0x2b460b785428b0f 0x13c2c445878b0e 0x95c1288a1a95bf 0x1cc072812a95c7) (w 0x2b9e2b0857095cb 0x11a4237838514a1 0x275415c4ae99546 0x107c2c149d591b6)) (q (w 0x1cc55f4aeb8832 0x4a405f8682957f 0x2bb60f781ad0256 0x2bbe188830f0ec1) (w 0x1aea56fc04d15bd 0xfd455e4af18cf6 0x83c3748a8c95e7 0x2a362fb8614841f))) (q (q (w 0x57a57ac5610add 0x1f40f94af7825e 0x2ae257dc1d915f3 0x18cc3f44ab9835a) (w 0x1b924eac9d515fb 0x41c33c4aff886e 0x2c0e319885e9603 0x2752576ca8b15d9)) (q (w 0x4a4095810501a6 0x2ab63198aac93ab 0x2aba582c33906bd 0x15c41058b0787f6) (w 0xfec2ba4807900e 0x35426e4b0987ee 0x1b1c33d86fd01b2 0x31422f4b0b8dca)))))))) (q (q (q (q (q (q (q (w 0x17ca062c4630952 0x2b2420a86250ac2 0x1b9c06286650cc2 0x4ac35b8647017e) (w 0x2c0c1418ab70252 0x2a94153822f03de 0x1c6c3548afa818b 0x186433084150be6)) (q (w 0x3145558ae70ae2 0x151455286e9041e 0x41413289d4818b 0x201a107c0770252) (w 0xc8c46886650c32 0x68c0f981d1058a 0x4a45698105041e 0x151406280770876))) (q (q (w 0x161c2888aa502de 0x15bc18888cc818b 0xdac1b8880d0faa 0x3162c384bb018a) (w 0x2b2a107c3fb1565 0x22ec36283270e26 0x15c457386190b96 0x1ad4387445f9612)) (q (w 0x1982373c5c7157a 0x3b2374c5cd0b92 0x1982403c4bd0982 0xc9c46849d58c32) (w 0x252a559c6e7041e 0x2acc2b88ae70c32 0x1b9c2b84ab38dd2 0x199c33083270c32)))) (q (q (q (w 0x2ace1f98ab3082a 0x2b2e585804f0791 0x4ac56583f70795 0x117c0f781ad0252) (w 0x14dc253850d041e 0x217c13c82730306 0x191c332445f8f2e 0x10544ea4acb864e)) (q (w 0x2b2c37388bb0ade 0x18e44118a6b08ca 0xfcc55981ef0256 0x217c3cb845f0a8a) (w 0x9cc0c185870c66 0x2b2a22fc0c504f2 0xf3c2b786e70a22 0x117c3b8836b06e2))) (q (q (w 0x316062827304f2 0x133c1e7c10b14f1 0x2aa222fc0bf098e 0x2fc253820f1572) (w 0x2ace57782b893ab 0x15ba569caad15f9 0x24845694afb87f6 0x2c362fb867095a7)) (q (w 0x208a569c1ef15a5 0x74457c4b0f8c72 0x2b4c4c581050586 0x2752062c0c502de) (w 0x2756094812b1606 0x2752569c56115bd 0x60c0f785870a1e 0x2c0c1ec49d5818a))))) (q (q (q (q (w 0x2bb4004868f100e 0x2fc0d682a71516 0x60c0f781290256 0xd3c166815e900f) (w 0x2a2c33d86af064a 0x201c1eb841715db 0x9cc2c389d50a8a 0x4ac05f81ad04f2)) (q (w 0x3140c181ef0252 0x6b4094812b08be 0x60c2c382a703de 0x2b9c0ec43d7818a) (w 0x19e438786a3157a 0x7cc09580bf0d06 0x262c5848aab00fa 0x76222fc18304e6))) (q (q (w 0x2af42b087070d42 0x2afc0f985750ae6 0x2aac584845f00e6 0x9cc0c1858707ae) (w 0x18cc3cb40c5818a 0x117e319880c87af 0xf22062c3d7018a 0x105433043d780fa)) (q (w 0x2b12350c50d0a8a 0x8c432948078b8e 0xc9c1a749d58bae 0x2be631c8778958b) (w 0x2c2584c56d0795 0x192c56b4b118886 0x255e4ab865295af 0x2a9c36084370791)))) (q (q (q (w 0x1a1c35e808d1622 0x1a2c347804f0096 0x4ac05f80ed14f2 0x1334153816f0252) (w 0x13445618af9097e 0x6b40f7822f0992 0x4ac05f83ce8097 0x6b402581830252)) (q (w 0x2b0c57c82a703de 0x29e2025c4c909a2 0x105c2a2408d817e 0xf642878aed079f) (w 0xdca343c1830d06 0x193c2ba468b807a 0x133408386868d1f 0x132457c8ac3097e))) (q (q (w 0x1a1e0c18aab100e 0xd3c35183250d55 0x15d42b0864f03b2 0x1cc55f81f30ae6) (w 0x132457c8687100e 0xd3a343c1831556 0x56a35ec2e1064a 0x22ec2878545082e)) (q (w 0x29e406084178d7a 0x1a1c094812500e6 0x2b0c25f84cd054e 0x201c26484d115f2) (w 0x9cc13c81831556 0x1a1e2c380c50096 0x2b0212ac25515ed 0x2a9e57c82a7011a)))))) (q (q (q (q (q (w 0x76414186a50d75 0x15d412885610466 0x1cc55f81f30ae6 0x28c05846bb954e) (w 0x76435186c50876 0x9c55f85730ac2 0x7cc09580bf14f2 0xa9c35d807704ea)) (q (w 0x2aac4c5880715f2 0x110c1e5402782de 0x175c47789d48163 0x12c34380268877) (w 0x133425f84d11586 0x9e2c380c50992 0x1324025c6391031 0x78c16240c5804e))) (q (q (w 0x1a1e319884c8b0f 0x1a1a35dc4630c49 0xe22062c027018a 0x1f421e83c7157e) (w 0x262a477c4950732 0x2aac34149d5820a 0x4ac55f80bf036e 0x1f41e3869f0252)) (q (w 0x125447783990db2 0x1fe43c282a713aa 0x275601481f291df 0x23be13c818311dd) (w 0x2a9e06c80cb08d1 0x1a0434c81b71555 0x1a1a55fc6b30d5e 0xa9c5538abf15ba)))) (q (q (q (w 0x2b943fc8785108e 0x9e4139898b0306 0x151c27f88ef0306 0x213a477c1830a86) (w 0x5c3804aa78a22 0x2a9a55fc0110036 0x2a9e27f87df159a 0x150a56ac23315a9)) (q (w 0x314477816f154e 0x10dc2a24027804e 0x299445d8159018b 0xca41a983510592) (w 0xca420b48ef86a2 0x1cc0358a790182 0xa9c4778129024a 0xd4c178835114ca))) (q (q (w 0x23be31c881c882f 0x133425f84d1082e 0x6b403981f6882f 0x105e5618416835b) (w 0x1a0418080d514e1 0x1b2633f86b30d92 0x69c538c07d03ed 0xb245328a8b0d92)) (q (w 0x1b260d6835306a2 0x1b22553c32906a1 0x105c5818aa71586 0x2c043514417854e) (w 0x11940928aab03b2 0x8e40f8857515ce 0xb245328a77034e 0x2c0c26584c9035a))))) (q (q (q (q (w 0x117c19484c9054e 0x105c264835306a2 0x1340464417804e 0x29940fa81290256) (w 0x13440d68ac300fa 0x18cc58746c9854e 0x2bb60d181f69557 0x1b2601386c91555)) (q (w 0x2bf257bc4ff10e9 0x2bb45594afd8992 0x2bf403e812b01a6 0x132c2648417004e) (w 0xc8c33244178d92 0x105e0b784168d93 0x492345c19f0d15 0x19424a4aed82b2))) (q (q (w 0x1f9453e4afd858a 0x2c060d1857494fb 0x2092581c5050dc9 0xfd447c4b0f8a22) (w 0x4145164b1187e2 0x171c0268a509627 0x4a40fa8aa308ce 0xf2c588843711f2)) (q (w 0x7dc0cb812b01ca 0x17ca58ac07d06fe 0xa743a04b178e2a 0x2aa41a887d49633) (w 0x4ac05f850502b2 0x104c0d68a650252 0x151c5708a9b0a86 0x2aa620b802700fa)))) (q (q (q (w 0x2aaa570c6a503b1 0x172c2b74aa99552 0x191c3314b1b8b8e 0x2c7e28283d8963b) (w 0x14445564b219536 0x13405f86831642 0x4a409581f5020a 0x2aa403e8ac3087a)) (q (w 0x6b42a385430826 0x6b620b802714ca 0x2c52532c5fd0cd5 0x6b60d68417004e) (w 0x6b220bc5eb12a1 0x74416241ad82de 0xc8c09481f5020a 0x9c0c1835100fa))) (q (q (w 0x21e2013c1ad0fbe 0x23a2554c3f107ea 0x2b945378a8b14e6 0x2b0e589898a955b) (w 0x2c56370870d0bb1 0x19445548b218472 0x29ac2648547111a 0x18fc350804b0c7e)) (q (w 0x2b0c42787f9108e 0x2b0e38d85f28097 0x9c0b7804b0d0d 0x174c30b4027835a) (w 0x6b626485428097 0x1952013c5b1004d 0x10f455646878c82 0x2ab62d68a83086e))))))) (q (q (q (q (q (q (w 0x1df455686391029 0x9c414882d0fe2 0x2ab61708ac4804f 0x2b1613982790d65) (w 0x1652591c32b06a1 0x20ca592c5fb03c6 0x232c3374b278c66 0x2cae27f8acc9653)) (q (w 0x5c38e4b2d8a86 0x2cbe417801b0022 0x2082013c16f004d 0x9c598c4c90c72) (w 0x141456e88ba9667 0x202442d8793087a 0x104c013827904e6 0x2a9c45d4b358a8e))) (q (q (w 0x1e4c1a982e105e2 0x104c282880910b6 0x2cd42a3843d0a8e 0x1f9c5998543004e) (w 0x16bc4254b33804e 0x2cde4e58490966b 0x2cce0138b331129 0x119a59cc1d103e5)) (q (w 0xcb43334b3b88ae 0x28b408b8a16967b 0x19ba50bc7950672 0x7a450b4b3f90f6) (w 0x9c59988691062 0xa4c43d866c942f 0x2d061c183c69667 0x150a50bc511142d)))) (q (q (q (w 0x22540138a171662 0xe642474027804e 0x285e191835e912b 0xd3a013c16f004d) (w 0x104c2a14b3185b6 0x2d161a082be9687 0x2a2c5398ae50cf5 0x9e31680269517)) (q (w 0x2d1e28685030dc1 0x2d2628685030dc9 0x2a12533c45714cd 0x15ca542c8650036) (w 0x5640944b4b83d6 0x11062208546969b 0x8aa5a7c4d10a85 0x21925a8c2930512))) (q (q (w 0x12525a9c5d10cd6 0x2d5e0828b558732 0x2d6652b82db12c1 0x2d6e07c80fb0039) (w 0x1cea5aec29d06cd 0x3cc5ad4b5f853a 0x2d8631f866096b7 0x26725b1c5fd122d)) (q (w 0x1e40584b658646 0x2d9e20c85448163 0x4a25b4c69f0365 0x9dc5534b6b80da) (w 0x2a9e178835284ef 0x15ba5b6cae306a1 0x2dc61bd8b6f8baa 0x80a5b9caa30fd9))))) (q (q (q (q (w 0x143c2a24b758346 0x3040974b77886e 0x2dee575854496f3 0x21e62ea838510f1) (w 0xa025a1cb430a8d 0x10442c14ab5956a 0x2dee5bd8b7d882a 0xae25bfc7130be9)) (q (w 0xcfc15f40f981f2 0xca45b64b8183b6 0xdb41b583c296db 0x2e161bf8b589707) (w 0xafa13ec27d06a5 0x26141604b8783b6 0x2e162d58b84930b 0x6ca5c4c52d0919))) (q (q (w 0x16e45234b8b846e 0xe1c072846e948f 0x164c1d88594971b 0xbb432943b18cba) (w 0x163421683b2971f 0x10ac245896e8b1b 0x604485448b80c6 0x2e460be89749217)) (q (w 0x2e4e218805b0151 0x2cca517ca2f13b5 0xe844a34b338bee 0x15e02b8a0c972b) (w 0x26ea506c5d30add 0x179432d4b978a22 0x2e6e1cd86e49733 0x2e76248842b0765)))) (q (q (q (w 0x1eba5cfc39d0b05 0xc5c3a34ba18b4a 0x2e9621780a89747 0x21b25d3c50b0a7d) (w 0xaf40e889e593ca 0x21d44ff8323020a 0x16525d4c3a10b4a 0x151233ec5930cfa)) (q (w 0x9a25d5c1730a16 0x7444ae426984da 0x10d4309426d857e 0x294e1bf8a52975b) (w 0x79a0f1c1e31405 0x121c1604baf80c2 0x2ece19c8bb18cde 0x1a0a5dac237155d))) (q (q (w 0xf644098109021e 0x10742114bb78dca 0x108e34c86e4883b 0xdfc2b94bb98366) (w 0x2ef6144835e9777 0x292a12fc25f03cd 0x13545294a4b831a 0x2f0608b8492977f)) (q (w 0x150a5e1c68508d5 0x2f1e25f8bc58a02 0x2b561788ad506a5 0x2f2625384ad08d1) (w 0x11441e280790e59 0xf161b5836d086a 0xdb4467811d0901 0x27ba5e5c36b06de)))))) (q (q (q (q (q (w 0x13543fa874d0316 0x119c40187750992 0x2f36406836b06de 0xdac1b780e708d5) (w 0x2f3c5e687bc979f 0x2f365e787bd0c66 0xd9c1b082d70c05 0x2f4631f86248c07)) (q (w 0x2a8a52ac17914a9 0x37c0924bd38992 0x19c25ebc17917ab 0x11442ad4bd98bfe) (w 0x2f76227840c97b7 0xae25efc5ad0ae5 0xdb44784be18382 0xdb42404be386de))) (q (q (w 0x14ac3384be586de 0x16c41e34be78bfa 0x2fae1b5836d17d3 0xdc41b581ab17bd) (w 0x2fb618b865a97bf 0x2faa301c6030571 0x11242ae4beb80fa 0x2fc613f835097df)) (q (w 0x4a25f9c18b0ab5 0x18c2484bf582da 0x5cc1a84bf7891a 0x19c14d820297f3) (w 0x2ff6225855e97f7 0x4a21d8c5f70761 0xa6c30a4bff80f2 0x10d422185eb0e5a)))) (q (q (q (w 0xdac1b683c30b06 0x2f3c3de4c0186e2 0x300e31886330fda 0x28461d781e11421) (w 0xd3a5f0c30f17c1 0x14a42aa4c0582da 0x302629184b8980f 0x302e1b5836d078d)) (q (w 0x2f461b8836f17a1 0x2ea606c5c10c79 0x30462278c0f812a 0x1e8a609c1791289) (w 0x2ad260ac5bf17d6 0x151255ac8010ee2 0x68c2bc4c1789fe 0x306e0f485c29833))) (q (q (w 0x15ba60ec3b30919 0x307e1b8836b0b3e 0x15e2610c173069d 0x10d42ad4c238bc2) (w 0x309e12d85f4984b 0xaf2614c1d10b11 0x19c6054c2b8672 0x30be0ef82c2985b)) (q (w 0x19aa402c1671009 0x14ac5324c318a52 0x1ff42d2858894cb 0xdc41b681d103be) (w 0x30d62d285829867 0x77c13885b90405 0xd3c1658ac6986f 0x1c40087711592))))) (q (q (q (q (w 0x2b1e08684808ee3 0x2b261b7836d0fe2 0x1cb42b9829b16e9 0x16ac605806700f2) (w 0x16e40ef86350ff2 0x2fac3d1837106d6 0x307c2e9861296eb 0x1fe460a8c009873)) (q (w 0xa6c2f584351872 0x1e439685831706 0x2dd43fe85a51816 0x125c3fa8beb0f46) (w 0x2b26564837106da 0x1fb45e786370f79 0x4841e34b759592 0x300c4068ad70ee2))) (q (q (w 0x15cc2c1823704b6 0x1fe42cf8a27183e 0x2f3c1b8836d16ea 0xdbc1b5846b16e6) (w 0xd4a3b8cac90fda 0x1e8c0338121186e 0x20343278beb1816 0x15cc2b781a31806)) (q (w 0xdac2358b7306e2 0x1ff456487ed06de 0x1fe23b8c5ab0ee2 0x2f3c3de87710c6e) (w 0x2b1a3b8cac90fda 0x1d32563c36f06da 0xdac2b94ac9861e 0x18e43f64b7386e2)))) (q (q (q (w 0x30b40ff4c01979a 0x30cc5b981a30532 0x1ef45ef87a30b56 0x1f545ba87f91802) (w 0xbb41a747718ee2 0xf6c2238b6296e7 0x4400d870496c7 0x22a25bac81f002e)) (q (w 0x115424048a9850a 0xfec25383d897bf 0x300e2fb85989803 0x160c2c4825b03ad) (w 0x36c0758682982b 0x30ce2648960985b 0x19b2604c4e11811 0x5945ea4c379196))) (q (q (w 0xdc01781fe9873 0xde3df82b0805f 0x11fa3dfc2f70ca9 0x30f622a8c3b821a) (w 0x196261fc5b51141 0x310617b82af046e 0x88e10c8223063d 0xc7e0cb819b134d)) (q (w 0x1da2621c50910ed 0x5cc0d6431f863e 0x2362623c50b188b 0x282a46cc51d065a) (w 0x4346214c4988aa 0x312e56d87649887 0x2e1a626c3a10b11 0x4340914c4f866e))))))))) (q (q (q (q (q (q (q (q (w 0x314e0bb834e98a3 0x2b0262ac2f3069d 0x6646264c5782c6 0x16fc3b24c4d833a) (w 0x1e1262cc59d15b6 0x6740cb8c591776 0x45c45f4c598b3a 0x316662c8af8917f)) (q (w 0x314a62dc1670249 0x5f45a74c5d85e6 0x317e0ee86f6969f 0x18cc3c28bbf0f2d) (w 0x2efe3bc87430c6e 0x2efa630c0f301de 0x318437b863901ea 0x8125dfc2c303ba))) (q (q (w 0x812630c1bf0062 0x318437b8055056e 0xade0668c590576 0x82462d82990ed9) (w 0x6fc07a80310e86 0xadc15f80610dee 0x31645df8105019a 0x43446c42b781a6)) (q (w 0x4940708af891b3 0x1e340ca83090e86 0x46257cc16d021a 0xafc16c81dd019e) (w 0x288c465822b0233 0x65457c82b90372 0x1e6c23c82b70f1a 0x23643cd8b8111b2)))) (q (q (q (w 0x1bdc0df820095f3 0x99415f811504c2 0x99645f8c5903b6 0xc2409280e10e85) (w 0x18e40df87790572 0x41408a86f702da 0x99445f878d032a 0x2e0615b8af90efa)) (q (w 0x1e5c62e83090e85 0x6fc5dfc6330572 0x99415b878d032a 0x1df45c082c10646) (w 0x6e45df4c5995f2 0x1bdc06882d70456 0x2e04160832318b2 0x2be43be88bf04ca))) (q (q (w 0x99615b878d032a 0xb0415f80cf18bd 0x6e4115833305b2 0x6544ad82b9037e) (w 0x9943b682b70f1a 0x656132876d189e 0x1fea132c4ff08fd 0x16c43b242b782da)) (q (w 0x1bde3168793032a 0x312a3c6c8a308fd 0x4aa0cac6f7032a 0x17dc33646f780ee) (w 0x2be61fc83c29147 0x19825c0c6c70dc5 0x222a5dfc63f0a12 0x110c2a34c4b8992))))) (q (q (q (q (w 0x317e0ba812a98b3 0x25ba46bc33911ad 0xc7a630c595085a 0x15c4b7431f832a) (w 0xa642ca82070bf2 0x1e143b281df187e 0x16942d585b10f12 0x31844504c638b3a)) (q (w 0xa64103805718cb 0x1d943c485b903be 0x11e46318adb189a 0x18ac3c9831f0eda) (w 0x5bc4d74c4d8ef2 0x318e0c38362935f 0x1da24d6c3991359 0x3134633c1951302))) (q (q (w 0x31a62648468989b 0xaca635c2db1199 0x6543b481970336 0x163e069858e98db) (w 0x157a637c5ff1461 0xfcc26e4c71884e 0x31d60b7854498e7 0x1de263bc4350a89)) (q (w 0x319e3cb8c670c62 0x16dc1d84c4d989a 0x31e60c183528763 0x195263dc49b0c79) (w 0x39c4984c7d8992 0x1e1449f878098ff 0x1de4314849b0f2e 0x1704315863d0c4e)))) (q (q (q (w 0x31343be81950ed2 0x1e142d78ada8f2f 0x1e163cb87650c52 0x29b23cbc4c91329) (w 0x10a4121493f85b6 0x29b618b88c68853 0x2a5a18fc31f18cd 0x53c23b86350896)) (q (w 0x1de427784970abe 0x31343be818b1302 0x1d0c16d831f0eda 0x66c0cb82af05f2) (w 0x1d0e0ca876918ce 0x53c23b86351531 0x1e4c2d88ada8ef3 0x285c43a477d8f0a))) (q (q (w 0x1df43b282990a22 0xabc16d831f0eda 0x1da43a18781032e 0x34c0cd8c67032a) (w 0x16942c2419598da 0x19b42f585f70f12 0x6543cd819d0332 0x1e6c19c87850f26)) (q (w 0x65618f876d032a 0x158a0cbc1631289 0x167c513419986e2 0x6762cf8a1a8337) (w 0x300218fc59f15a5 0x167c57345638b8e 0x1d9626988788e87 0x2d8a13bc17104ed)))))) (q (q (q (q (q (w 0x16bc541476987ce 0x10ee117843a8edb 0x2223bec17912e9 0x40a043c0870016) (w 0x2b62044c0ff001a 0xfcc58840ff89a6 0x1e062698aa88207 0x1e162d385ad1089)) (q (w 0x1e2625e84c707b1 0x29ea3c9c56111e9 0x2e823cdc19501ba 0x167c3c948798b62) (w 0x23cc49f877291eb 0xaca3b9c5ab0f22 0x1154479493f8362 0x75403581f292eb))) (q (q (w 0x117408484809303 0x12842ac4a178742 0xa0455a8af0944f 0xe842c14a7b832a) (w 0x2afa54bc5611507 0x187c2344a999092 0x2afe02381d69553 0x1ee2569c10908fd)) (q (w 0xe9c4744ad98b5a 0x65443b847d0212 0x134c4a6846691d3 0x2bc611781b695b7) (w 0x15cc2b782370bb5 0x6c3924b118c3e 0x2d8e39d80170022 0x12525d0cc710ab1)))) (q (q (q (w 0x13cc2ad4c018a52 0x12b43714c4d8896 0x319e1788654895b 0x124213ec17f04f9) (w 0x14743c64c6d8a4e 0x145423f4c71821a 0x146445d4c81821a 0xf0a641c1950a26)) (q (w 0xa844404c858b56 0x321e0868bf49103 0x32262a283f30a85 0x278a4a5c1951295) (w 0x6543eb49e3832a 0x23ae0ca88ea8faf 0x2233ac1950ce9 0x65433c4009832a))) (q (q (w 0x29460ca8a508cf3 0x19ea341c1950d05 0x654340467b832a 0x1ace0ca86b28d03) (w 0x1aba35ac1950d69 0x65433f46af832a 0x1aae0ca86aa8cff 0x204a10bc195042d)) (q (w 0x6545744813832a 0x22ee0ca88ba95d3 0x2ada562c1951589 0x65453b4ab7832a) (w 0x2a2e0ca8a8a94ef 0x29e2585c1951615 0x6540464a79832a 0x1b9e0ca86e6811b))))) (q (q (q (q (w 0xda5dbc195176d 0x6546164037832a 0x30b621b88ba832b 0x31cc645c6c70df9) (w 0x14ce259853298e7 0x1aca646c32d1841 0x1a9c0eb4c8f8d02 0x324605f8adf0d02)) (q (w 0x324e05f80c102b9 0x1c5264ac3a50b11 0x106c1d185f30cf6 0x165264bc86d11e2) (w 0x1cfa64cc1df0b6a 0x8ec3084c9b8886 0x1a4412a4c9d848a 0x956340867b0d66))) (q (q (w 0x1a4635786a503ad 0x6c00880170e41 0x1a0c1ec4c9f907a 0x277e4ec89de9943) (w 0xaca651c1150921 0x31bc3364ca58356 0x81c019820098df 0x32a606f8750994f)) (q (w 0x1bec26c4cab81ce 0x5b44b844d98d82 0x32b6085867a92e3 0x32be28385010dc9) (w 0x2652658c2570be5 0x19ca659c4d501d2 0xbac4d24cb59196 0x32de1bc8ca0934b)))) (q (q (q (w 0x212265cc51d1875 0x11ac1bf8cbb8c52 0x19f265ec45501ce 0x20ba65fc5d10b6e) (w 0x32fc41e849b197a 0x32fe315881e997b 0x27a431687cd197a 0x241e3108906997b)) (q (w 0xa643d94cc18566 0x33160d589129987 0x330a663c5ad1985 0x15e44244cc98b62) (w 0x33362d985949997 0x7d40d581d11092 0x7da667c5d103ee 0x1ec6674cd18356))) (q (q (w 0xa643d9829d16c6 0xf9c1f082711992 0x333e65e885d07d6 0x333c669c6390f99) (w 0x1654032859299ab 0x27842cd4cd78ba2 0xf0a66cc5d103ca 0x12ec264883d184a)) (q (w 0x2a64430837f170a 0x25bc24286370c66 0x16741f583e707c2 0x27e41e144858732) (w 0x2e1425d84c9107a 0x2a641bf863310c2 0xf9c1f083eb0c6e 0x12142cd4c258732))))))) (q (q (q (q (q (q (w 0x1eca242c5d10b2a 0x7440ef8cdb929e 0x1232242c48519bb 0x13fc28e8b2f184a) (w 0xce4432848510ea 0x18cc54c8861198e 0xf841388cd90c6e 0xd6419183eb07ce)) (q (w 0x333c3e68cbd10ba 0x2182242ccd5103e 0x169c6614c258c62 0x2cbc24b883c998f) (w 0x218443a8a090a22 0xfac1f383e10c62 0x33560b5812a999f 0xfac14e8b6300fa))) (q (q (w 0x2a6266cc3e107ce 0x196c31784bb198a 0x173c1f583e707c2 0x207c0738cd899bf) (w 0x1ecc19c8865199e 0x2d7a667c3230532 0x15dc2e14b5f80ee 0x1ecc66c80d30572)) (q (w 0x333c3e684850c76 0x327a2bbc29906aa 0x13fc305855d0a22 0xfac1ac832310ea) (w 0x21942bb83e107ce 0x337c66145778672 0x18cc40f87cd01ce 0x15dc4308ccf8c62)))) (q (q (q (w 0xd54667457786aa 0x7d42c083c886ab 0x2d8c3d9843500ee 0x198c14e82990c1a) (w 0x9c419c88650c7e 0xfac19185cf0ba2 0x121442983e107ce 0x331c1aa88610aee)) (q (w 0x1f321aac48510a6 0x1dc316857799a2 0x145c4f14ccf8f66 0x2d8a66cc66310ea) (w 0x9c414e8299199e 0x21741f083e707d6 0x168c6614ccf86aa 0x32ec2428853199e))) (q (q (w 0x4a21aac35510ba 0xaf4082848582d6 0x9c403d81f503a2 0xa745b187b306aa) (w 0x2d8e1f083eb07ce 0x32ee314885d198e 0x14fa661c0e7024d 0x74415f4cc78a22)) (q (w 0x32ee65d8848999f 0x7d266fc5d10cd9 0x1eca667c5a3199e 0xd541388ccf16be) (w 0xb021aaccbb0f66 0x262a5afc2bf175e 0x5ac5764baf82de 0xd5614c83549977))))) (q (q (q (q (w 0x214a667c18d0abd 0x20f2670c3550b6e 0x335c33e896f18f6 0xf9c2e88ce10b26) (w 0x1cea66bc35510a6 0xf243d98079052e 0x335c42e8cc907ae 0xd542c988529993)) (q (w 0x24f466443558ba2 0x24f61cc85d10b9e 0xd52664ccdd0b29 0x17446644355927a) (w 0x332631f8650927b 0x25f2561c6b51585 0x2d8a4bec2c50732 0xd5614c83550b3a))) (q (q (w 0x18325b1c63310c1 0x19f441e8cd788a2 0x207a66ec5cf0ba2 0x338e22a8ce18c72) (w 0x335e2e885cf19ad 0x173c1bb837f1995 0x9c42d8893c9997 0xa7c66e885d0f66)) (q (w 0x24f61128355043e 0x15da66ec32317f1 0x15de4248271004e 0x2194672c16d11c9) (w 0xd543f282710a52 0x15740b188e499cf 0x15dc41e8ce716a6 0x16743d9827100fa)))) (q (q (q (w 0x24f42d987e50c16 0x207a305c47906aa 0x15da4a4c4971292 0x182c4a4883d00fa) (w 0x21242ce87b30732 0x15de23c893d0b66 0x15dc2cd81d1129d 0x16743d982710ba2)) (q (w 0x1f46434577927a 0x15dc41787b30c17 0x30922bbc3550fca 0x104c650493d85da) (w 0xf0c05f83f3094e 0x11ac233847d0902 0x200c2e2845506fe 0x3096277855a9293))) (q (q (w 0x339e0c2829b0e75 0x25ba674c5d11489 0x16e46744ceb8936 0x28841a645778aee) (w 0x33a61aa87e504e2 0x33a4176862f10c1 0x11ba674c3550fca 0x12ec32d4ced855a)) (q (w 0x173c2b982ad08de 0x15dc42985610b3e 0x207c176886105b6 0x33be1aa87e5127a) (w 0x287a678c4f50cb5 0xdfc6774cf3820a 0xd543f2893d103e 0x19ca674cce91092)))))) (q (q (q (q (q (w 0x219267ac5d10a52 0x5cc41e8cf5065a 0x33a41a683530646 0x33a61aa87e504e2) (w 0x33de1aa832d0fc9 0xc8c67b866d10c9 0x33c44304cf98ba2 0xbac67dc2ed0eba)) (q (w 0x173c67c834d05b6 0x33e61aa87e504e2 0x1f941388ce706a1 0x339e67c883d06aa) (w 0x33dc43285310ce5 0x33a467c8ce70646 0x14c61f583e70ba2 0xd42368c1bf0da1))) (q (q (w 0x4145054ce782da 0x15dc42982c319c6 0x338e29887cd105e 0x33a611a82390ae1) (w 0x45445f86d10409 0x338c29887cd0586 0xb0c0828bf48a63 0xd543f2853100ce)) (q (w 0x1b462e88c308a63 0x1f3419182ed0699 0x9c42e8862d0cda 0x189c43083550fca) (w 0x25c2298c53110ba 0x8945a24ce381ce 0x189c4304b458452 0xd542988b4499ef)))) (q (q (q (w 0xa8415188ea8a63 0x33e62648902968b 0x212267ec45510d9 0x28d267fc81f0eda) (w 0x2fdc60e4d01865a 0x341617888ba9a07 0x4a2683c37f0f25 0x60c03e835119e6)) (q (w 0x1f9429887b304e2 0x9c466e4d0986aa 0x279266ec3550fca 0x342441e49e58742) (w 0x87c298829f19ae 0x33da298c355044a 0x337466f4cd78992 0x1904261865099bb))) (q (q (w 0x33de2df853099bf 0x20bc1aa860b0fc9 0xc8c3364d098da2 0x34243d94d0b8ba2) (w 0x33de66e883d19ee 0x170a684c4ff1879 0x1d72686c63b0aee 0x24f417987cd01f2)) (q (w 0x18c4430834d05b6 0xd543f28d0b04e2 0xf1c038894881f3 0x25741bf8a0b009a) (w 0x115414d873b0742 0x34340fe80f9103e 0x1b4441785310b3a 0x15dc4298cdd107a))))) (q (q (q (q (w 0x207a038ccf71092 0x20bc1d0862b1136 0x1c442e866b09fe 0x174466e883d0da2) (w 0x339a038c57710a6 0xcb41aa87e504e2 0x1c443283550fca 0x3e604780b280e3)) (q (w 0x7f60f380651781 0x33d424b82bb1439 0x24f4669453180e2 0x14c441e818306a6) (w 0x14c61aa87e504e2 0x162430f8a6108f9 0x169403881d10ba2 0x20bc2bb88530742))) (q (q (w 0x186448745318a62 0x1c40e883a10b12 0xd543f2853110ca 0x226e2bb88530b4a) (w 0x18c424688fd10c1 0x1f941f381dd0766 0x1c424b81fd06aa 0x14c443282250aee)) (q (w 0x24ea0fec89b105e 0xf842e881fb0536 0x7f403885cf07ce 0x214c13885a519b6) (w 0x7f603881d10aee 0x1c6a298c64f14ed 0xeca44dc5f50d6a 0x169442948fd80ca)))) (q (q (q (w 0xb6c67d490f8aee 0x9c42e783530ffe 0x20ba49dc3550fca 0x261415c493d8742) (w 0x24ec16d83230f9a 0x7e4138835306a2 0x1c414d873b02fe 0x336a49dc3550fca)) (q (w 0x24ec487827103a2 0x336a487c83d00e2 0x1c40e8827103f6 0x24ee2bb88530b4a) (w 0x187466581a3055d 0x132417686551866 0x18dc31787cd10c2 0x243c0fe881f1276))) (q (q (w 0x212249dc3550fca 0xdfc63c893b19de 0x243c0fe881f04e2 0x24ec42483550fca) (w 0x1f940b9890e9293 0x13245b1498586aa 0x207c15c80d31262 0x243c49d884903fa)) (q (w 0x1c40fc89490f9a 0xb6c4c2835283f3 0xd543f2827103f2 0xd540c187e483f3) (w 0x17d432f85429293 0xb2435a871b0f12 0x25241a9835104ba 0x7e43d981f1034e)))))))) (q (q (q (q (q (q (q (w 0x207c13888030b8a 0x66c50d841b03fa 0xd543f2890f0b3e 0x15dc429893b1092) (w 0x21720fcc07103a2 0xd4a0fec1f90c5a 0x2574429465f855a 0x212403881d10aee)) (q (w 0x243e0fc885d0c52 0x189c66b890310c1 0x18ac24d881f107a 0x217431e890f105e) (w 0x1f9403881fb03f2 0x7ee0fe87cd06aa 0x21220fec0e708d1 0x214c2ce85bd1a0e))) (q (q (w 0x1ecc0fc885d0aee 0x332c237490f83f6 0x1834228883d19ae 0x7e442e85cf0ba2) (w 0xa9c0e38355053e 0x1c411281e70016 0x243c10f81fb0aee 0x18b43e6407181ce)) (q (w 0x32fc0fc885d00e2 0x194a038c1f910ba 0x174430741e78c7e 0x32320fcc0710b9e) (w 0x1a0435341fb85da 0x1d7214fcc15044b 0x1e4c3d94355861e 0x7e42ce85c106fe)))) (q (q (q (w 0x87c4e2835e8aef 0x214a10fc0710452 0x18b43e68cbd0aee 0xd9a114c62b103e) (w 0x1c40b1817906aa 0x21b430f8a8286ab 0x8a42de88488aef 0x39c52c41f983f2)) (q (w 0x18360d582ae8453 0x196c318818709f9 0x173c1f583e106ce 0xdfc23543eb80e2) (w 0x61c1878366921f 0xd542a384d10eba 0xf9c1f0883d08a6 0x25ea1aac43500e2))) (q (q (w 0x24f41e4493b8ba2 0x1cec22980790da2 0x1b4621a83e707c2 0x334a1aac35516c5) (w 0xe642cd81d11246 0x1f43b683d7103e 0x16cc2dc88490f66 0x184c21a860f0b3a)) (q (w 0x24f603885cf0ba2 0xc5c3ae817911ed 0xd921f5c83d07d6 0x23743ae818716ca) (w 0xd543e683eb10c2 0x219441e8453086a 0x174430983e71276 0x1f941f080710b9e))))) (q (q (q (q (w 0xdfc31b884886ab 0x16741e58639103e 0x1cec03c84350c1e 0x173c2e8861308a2) (w 0xc8c57b43e180e2 0x125c430821f091a 0x21241bf881f0c62 0x173c2e8860f0b7e)) (q (w 0x39c66a421f80e2 0x87c2e18635103e 0xf2c1cc83a1105e 0x1e41f087cd0792) (w 0x214c1aa84510e76 0x184c2ce8435127a 0x1c42e785d10c1e 0x7e43f2893b10ca))) (q (q (w 0xd562648b84843f 0x6721f0c5091751 0x32c31243e783a2 0x19ec06b82a3024e) (w 0x15ba065c3cb0706 0x32821f5c5731716 0xa84157475d81ae 0x14342f686608fcb)) (q (w 0x23de015808c905f 0x1e4094831f0195 0x1abc35586b90502 0x171455683531542) (w 0x194c2eb85611006 0x18fc0fc885d05da 0x39c1bf8a588197 0x24f617682b69277)))) (q (q (q (w 0x25261e5837f19c1 0x2ee24c2c43b191d 0x15bc2b9839d0bae 0xdfc5ac84c30786) (w 0x252403a8639103e 0x2dc40f488030b8a 0x6ca3e6c7cd0ac2 0x130c59d49498d3a)) (q (w 0x11f257bc37f138b 0x2d661d0845b0a26 0xcac01480bf191d 0x4a409582f100a2) (w 0x253c1a881f7155a 0x1cec13f817f06a6 0x171421a845107ae 0x7e442e85b11006))) (q (q (w 0x19fc383494f80fa 0x69c13c81f696c7 0x2aee55d844496cb 0x2e2e0ea83a90335) (w 0x5fc41e84510e75 0x342c1a84ba98306 0x253c39d886504fe 0x17443098ba908a2)) (q (w 0x1b924a7c0710b9e 0x151425f84cd0832 0x19ec4a7883d0a8e 0x4ac02780bf0056) (w 0xf5c03e83cb0252 0x183c2ce88030b8a 0x17443098ba9086a 0x1f324a7c0710b9e)))))) (q (q (q (q (q (w 0x114436888650196 0x214c2ce8ba9086a 0x1ecc2df88490b72 0x1c43078613129e) (w 0x334a368c5cf0ba2 0x151c264881f0196 0x20f42a284ff16a6 0x16fc42988490da2)) (q (w 0x2ea44a787b30b72 0x183c309859d086a 0x87c03885cf0ba2 0xf2c1fb85468197) (w 0xb6c15b46d1887a 0x18bc3188cfe8f9b 0x17443d98613086a 0x32c43080710b9e))) (q (q (w 0xe0c01485728f67 0x4ac18f80bf0cf6 0x7e442e88030252 0x36423541f98ac2) (w 0x200c2e28a5106fe 0x207e318881e90bb 0x1d4036867b10ba 0x200c2e28b4903f2)) (q (w 0xdec57d854690bb 0x29ac40f494f887a 0x1b41dd8c149693 0x1b8437286a703f2) (w 0x253c42e85451692 0x200c2e2856116f6 0x1ae20fcc18310c2 0xa0403a806d0cf2)))) (q (q (q (w 0xf2c1bf881e8b8b 0x10d4228873b00f2 0x151453088648e77 0x212439d883d03f2) (w 0x16fc21a8ba910a6 0x183c309859d0b72 0x32c43087b303d2 0x1c42e785d1043e)) (q (w 0x32e03e83ca80e3 0x7e645d82e709b1 0x87e32084a70ca1 0x426084810f0d05) (w 0x194a2e7c1a903e5 0x25ba2e8c64305ca 0x60c5b9473b80c6 0x200e1d1867a8f67))) (q (q (w 0x1aca40fc4c70a8d 0x2b6a41ec32b064e 0xc8c504484988aa 0x21762eb88ba90a7) (w 0x2662430c4f517d9 0xe40a7486581ee 0x298622886129333 0x161256dc1630359)) (q (w 0x105445d4b498c32 0x1106266844096a7 0x2ea612c825d0b09 0x33025dcc1d51929) (w 0x73a646c1ab06fe 0x94445d4c958b7e 0x227e1bf889e997b 0x23fa0c2c18517e1))))) (q (q (q (q (w 0x19ea47fc9a50c46 0x1440fa4cbf81d6 0x21dc20c84809983 0xb2411a86b29997) (w 0x7d40fb868104b2 0x474087835106a6 0xea42404cd38236 0x2f7a66bc1090d06)) (q (w 0x7541d481f5008a 0xb3c165834c99b7 0x158c2b74cdd8d86 0x12bc372838508ce) (w 0x334c43b84810832 0x173406c80e508aa 0x1a0433d8cdd0c4a 0x364072845519ae))) (q (q (w 0x14c266dc56119b6 0x74c1a883530592 0x307c0cd811b16ca 0x20045518be51796) (w 0x14c60708cdb06da 0x2bee1c28afb08cd 0x173410a86b10c49 0x66c20d85f4842b)) (q (w 0x2af43a181eb1436 0x2f2e571870f0e36 0x12ec2e9831b0cb5 0x2a8c60f874d101a) (w 0xf642898aca983f 0x286c2e485ed0d66 0x2f2c55e874303d6 0x9e466b86810e1e)))) (q (q (q (w 0x38460f8b8b04e6 0x158457d80d901ca 0x107c50d4abd88aa 0x15cc37288e903d6) (w 0x1acc56e84650986 0x1584139827908aa 0x364072867b0d02 0x39422a8009042a)) (q (w 0x66a0f5c56101b2 0x7ac1b6836b1696 0x15845c58afb157a 0x332a474c2a708aa) (w 0xb3c372834f0236 0x2b7417086250986 0x1a0433d86b30c86 0x286e06c80e508aa))) (q (q (w 0x11f455ec41b16c1 0x1bf426d4afb8a32 0xf5426d46fd8d8e 0xa9c298897087ab) (w 0x2d2e03e8b948a63 0x14c64b888e90a61 0x1a0c240806b1981 0xc041a548e98212)) (q (w 0x7d40ec821104b2 0x84608d811d16ca 0x21da180c7710aad 0x1a8c26184a70422) (w 0x19ec33c83d90d96 0x2c6c49483a30736 0x1db41bf88f30206 0xa9c22a8ac711d2))))))) (q (q (q (q (q (q (w 0x84606c80e501c2 0x321a10ac5cb0429 0xb84329434b80d6 0x1abc0f986190ad2) (w 0x1a8c10a81d91436 0x43c33d86790012 0x3640728455023a 0x1a1a3b8c27304f2)) (q (w 0x1bd422246878986 0x24a41d1839b0d06 0x3943b6837f0206 0x1bd6108827f01b2) (w 0xf140c484ff0601 0x1d34396847d0976 0x1bd41b68aa30fea 0x38422a821104fe))) (q (q (w 0x2c6c2538b0a8423 0xdfc47983a30206 0x106407284550eda 0x2410a8cd28603) (w 0x39422a810f0ee2 0x8421e2c0ff01b2 0x1b92108c9710a62 0x32242a18411097a)) (q (w 0x14c622a854508fa 0x32bc3c481030a8d 0x2410a85310a0e 0x115408781090cf6) (w 0x14c60c1898b0306 0x8442988bd308bd 0x25c406c80e5054e 0x117e57b83d88423)))) (q (q (q (w 0x117a298c8d90f71 0x175c329445f8d06 0x117c0248c868deb 0x106431987b701fe) (w 0x115408688770902 0x1ec43d180d901ca 0x117a108c21112e2 0xdfc18081031636)) (q (w 0x36407284190eda 0x1d8c516874a88bf 0x1dc616786c28e5b 0x7cc0fb825103b1) (w 0x138c2798a7c83b3 0x2b1e56688429437 0x141c09281090f11 0x2e2e22a84690a72))) (q (q (w 0x7ca5cac455121d 0x43c035848100a2 0x1a8c08e81d89797 0x2f2c22f86790902) (w 0x117e06c80e508aa 0x189416582a51529 0x119c2b6856b0cae 0x194a152c4a7095e)) (q (w 0x2c743b882c915ae 0x18fc55086b30be6 0xe8c24042cb834e 0x3941ec81090d06) (w 0x69c15280ff0fc6 0x2e5407080d908be 0x1fa428d8455054e 0x30f45a582110c66))))) (q (q (q (q (w 0x1c4c16584da8caf 0x1b1437088e90df6 0x144c28c83d90d82 0x38422a84651636) (w 0xb2e22f80d901ca 0xb2c233856d1991 0xb2e07f845f08aa 0x1cb43b189b91651)) (q (w 0x1c415c830f061a 0x136e0d184ff08f2 0x136a37dcacd10c5 0x34c0d18ab30596) (w 0xa9c5ca80e108be 0x194432182fc8597 0xf642b686cf0cb2 0x132428384670df6))) (q (q (w 0x3fc15282cb0a12 0x68c0d386571566 0x34c07080d908be 0x30f427f8b4b172a) (w 0x69e10882a708aa 0x3840d18ac90571 0x1f54235857301a6 0x11540d3836b06e2)) (q (w 0x180c0a341a78422 0xc3c15c81cb0316 0x2682152c0710aca 0x1d1c15287ab159a) (w 0x13fc5ca80d301c2 0x8443d08479187a 0x13d451341a7834e 0x142c3d542118316)))) (q (q (q (w 0xb2e3218652854b 0xbf6086807d024d 0x1e2423383f10a8d 0x1a0c5788bca88bf) (w 0x2f2a26dc69f11d2 0x85434d8009036e 0xfcc065420d841a 0x2f9426d820d07b2)) (q (w 0x115415380e501b2 0x120420c84a708ca 0x69c17e810d187a 0xde41ec420d88aa) (w 0xa9c5f284db0fc6 0x182c22a8c8108ce 0x36407281a7041a 0x434240841905fa))) (q (q (w 0x20ea106cc3d08aa 0xce41b042158aae 0x20dc427830f0316 0x38428e86370eae) (w 0x30f417e820d0a16 0xee4093420d834e 0x9409546038902 0x11ac2348b8b0a72)) (q (w 0x180c235453988aa 0x190e086860388aa 0x8340d386370f59 0x83622f83d8834f) (w 0x1f8a22fc64f0569 0x195e2e385cd171e 0x6ac34dc2eb0569 0xbfc10b86cc8d9f)))))) (q (q (q (q (q (w 0x58c10a83d8842f 0x128409584350826 0x11ec084807d07ae 0x180c1b584ff08f2) (w 0xfdc25d8bc908c2 0x18ec22a846908d6 0xd2c3414215987a 0xc04240434b87b2)) (q (w 0x39c3de8455021a 0xf140f58cd28603 0x3fc06c80e7021e 0x2f2c34086c283d7) (w 0x2b742b3856d0c4a 0x129c257821f08ce 0x120420c834b08aa 0x115418080ff03d6))) (q (q (w 0x39c3e587bd01b2 0xc0622a8c8083d7 0xc041ec83a30d05 0x3fc08684810832) (w 0x7ac3dd82110fa2 0x115423c84610c76 0x1ef406c892b09fe 0x7ae07387c50f96)) (q (w 0x1eea180cc670bb1 0x8540d380e70c16 0x134c1bc84668697 0x1f4428d8c8107b2) (w 0x11e427f892b0422 0x3640f584db08c2 0x30f43de87cb08aa 0x39c3e2834b0c76)))) (q (q (q (w 0x49a0f5c1a7042a 0x3940398ae502aa 0x151a0f5cc3d03d6 0x142c61e42158306) (w 0x6bc15a41eb83d6 0x39c321434b85d2 0x69c0f5879f078b 0x11ee17886f4834f)) (q (w 0xb2a257c57d0c49 0xe6c65042cb85c2 0x2b8435744db8702 0x180e0f285968acf) (w 0xccc19b81a10455 0x190e03882c10586 0x7da361c02113a9 0xf2a366c0210052))) (q (q (w 0x172c31246f59576 0x1a8c0ec46fb8b9a 0x9d613a86ae8e5b 0x1dc62e38cc910bd) (w 0x7da3c4c647150d 0xdfc3b948e98466 0x191c16486648ee7 0x16cc2fb85929343)) (q (w 0x666370819893ab 0x19b461b83390edd 0x1dbc4654a8780e2 0x1b92559c0710672) (w 0xb12564c4d30986 0x9ec13a4ae19566 0x9ee17287e484eb 0x1f9619283290d5d))))) (q (q (q (q (w 0xd4a1eac3cd07a9 0x2102578c27905de 0x1f425a5c7c50c66 0x18cc3e94b8b8c5e) (w 0xe8c26d4bc990d6 0x44c0ca44db86f2 0xde426d83d90902 0x146c28a80db08aa)) (q (w 0x307e56687de89b7 0xafa633c1130901 0xbd415a4caf8342 0x1141e44ccb834a) (w 0x336e1fc85d899a7 0x17dc6664cdd8cb2 0x319e1d18c66999b 0x33863e98acd0f75))) (q (q (w 0x8aa43dc07110f5 0x1c44a0422b80e2 0xc2e038830a9283 0x256a184c0710611) (w 0x1c44ec495b80e2 0x245e038891693b3 0x27ba4f6c07113d9 0x1c446549ef80e2)) (q (w 0x276e03889da9197 0x288a518c0711461 0x1c45214a2380e2 0x4603880109487) (w 0x5a148c0710521 0x1c400d401780e2 0x1fde03887f68037 0x2d4259fc071167d)))) (q (q (q (w 0x1c45994b5180e2 0x28be0388a2e9667 0x2ca2484c0711211 0x1c45254b2980e2) (w 0x30de0388c369497 0x277a454c0711151 0x1c465a49df80e2 0x1c60388c6e996b)) (q (w 0x1e2a637ca9b10bd 0x6843c3879d199a 0x33d611c85d899df 0x1f7267bc0110e9d) (w 0x96451a4ac7958e 0x19fc54a4cfb84b6 0x33fe1348cb4952b 0x1aca685c61d0ca5))) (q (q (w 0x7a40f54d0d84a6 0x6c00b871e83d7 0x62c4554d0f8022 0x7f43e948ab861e) (w 0x106420983c29a23 0xd9c189887a9a27 0xd9268ac29906ca 0x2f843aa4d178672)) (q (w 0x2f8606980e1106e 0x22ac07086370ead 0x142c4ba81a717c2 0x33da455c45508d2) (w 0x346600d8be1802e 0x11544558b2b1a21 0x16fc0de8c229157 0x18dc26d87ba9a23)))))))))) (q (q (q (q (w 0x1f7c22a84670faa 0x115423488ab12ea 0x4400d86fe89b7 0xd8419988a89157) (w 0x22a45004d1b86ce 0xc1e68d83071462 0x156c32d86050cd5 0x288c08c822a9403)) (q (w 0x347656f8c148233 0x120268fc2ed0cb1 0xaba690c6830092 0x34846434d238c3a) (w 0x348622a80d9021a 0x349616e82e90d65 0x1d1a693cd2107b1 0x39c3e24d2985e6))) (q (q (w 0x120408e83c89a57 0x2a8c69384190826 0x222c22a84670056 0x1154233837909b6) (w 0x348c32a44db8a2a 0x66a445c56d0a2b 0x15e2551c899184e 0x15842b94c278bba)) (q (w 0x13d4185865a9a4f 0x5b42f281251256 0x1f143b588cb021a 0x250c2334d2d867e) (w 0x13a464f4d2f88aa 0xc2c2f288c70cb6 0x1e0c3aa88cb0bfa 0x5940924d31867e)))) (q (q (q (w 0x34d613586729a67 0x34864b880e51a41 0x134c28d83d9158e 0x1fd426d84a709fe) (w 0x34c4b84ac78a16 0x142c5638b4a9a6f 0x232c67f8118958f 0x2e1a08cc2b90372)) (q (w 0xc644618cff9196 0xa3c0ff4d398ede 0x1545598d3b8372 0x1c240ee82c3057e) (w 0x34e4439811901de 0xc22559c4790ede 0x46608c831919fe 0x33fe0d089b90585))) (q (q (w 0x136c26a8ab3034d 0x2ace563818b09fe 0x15415f8d3b1195 0x34c4b88ab280ab) (w 0x33fc27f81a70232 0x34843a54ab388f2 0x289a69cc74d07b2 0x146c5668d391566)) (w 0x2b1c25384d509a6 0x18ec27f84db0976 0x559c46108f2 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(19,1026920227353051177),(23,792726454290980997),(27,2150098844208105591415719610859524),(37,127557308907629),(42,77075699482986900108796039),(43,127558852092039),(46,13825794191),(56,9408978994413220372642),(67,11275468937),(68,116560313417877),(69,563005483926134801),(70,207993875794555024665588318212),(88,57181114761233),(98,53332622827552),(101,57179973910569),(124,62870046285209169761992837),(127,563007134804648013),(129,468429892288651341),(132,1842020080779714564),(140,631416523314554260117597167764),(153,999920078253432979),(194,436884902143926289),(202,15089819494550180372486),(203,88519209656412),(204,262474119626695511910847709250),(205,544992186539229222),(206,544996034964398118),(211,756671264831758421),(214,563003286044188704),(217,10773132750418941878276),(218,10773348923201055662084),(219,10773348927599370608644),(227,810742502202318980),(228,1026919682631073957),(229,125355601207437),(230,1026919682362613892),(231,1026919682631049348),(235,1324083581899038726),(236,88859885123832280323784710),(241,140203236270255),(243,69827377856572),(245,544992735355641897),(252,1393940870584360860621218334683927534438301740),(253,572025878662881333),(254,50583239802933),(262,8275485590897981956027835883208736),(263,37480722217145821701881905),(264,626472621581253276056335949981),(266,53332488618049),(267,307041168638452088749129302044),(271,68726725271643),(273,1135012671898681519),(274,1328598175166021636),(276,46733808074805),(277,102266259734690),(287,130857454665901),(289,1144045712428351662),(298,9683496604854182252543147880195922846789358632964),(303,1035925232349929606),(306,122601385639958),(308,1958063),(310,104460517679191),(314,14610298719827592028177),(315,4362461201),(317,68723436593188),(318,35738154803217),(328,869298093048463505),(335,2109625644049131934415444317880324),(338,1008898681883779112),(347,8523358268),(357,68726725025851),(382,5838807060),(384,901258132033116298614542008385),(387,1139516819939541152),(388,851279847053607069),(389,1139514621251829917),(399,544992186538844167),(400,1135011022027219100),(421,454899300049461268),(426,6678284371163511267413),(436,80273342496835),(441,887298196832829572),(442,896305396087570564),(452,11953940565911115702276),(456,125358554316997),(457,116561924366468),(458,125358017388676),(459,125358554259588),(469,12027736550504854511622),(472,17114800359),(473,126457663250566),(482,5839167541),(487,436900846203305999),(490,12839492374438441771036),(491,57179973926953),(492,15053020595190753755202),(494,923326993851793540),(496,4686036011203013910615),(497,932334193106534532),(499,752167665607172197),(500,986377388634980484),(501,722988418740655753939327975428),(502,119860593524899),(510,14942340133497879494722),(513,130857454641328),(523,131404458352762),(526,38387453479846891496267846),(528,106115624304809),(529,10810269458237556883522),(532,1144045712428376238),(541,563007134804353069),(544,563003284902903825),(559,4612176961917619044372),(573,563017030409134125),(578,1476534280),(581,14966907031),(598,14757823148216879308818),(599,4501505510174121058354),(619,1144039658134085701),(620,2150173130585465956269840052797468),(621,311997463817137342027762688085),(650,563000534983155748),(664,1144006670167842856),(665,1144037465621504206),(668,32040113316027771843526676),(689,15053034108739421585474),(691,32040297616812779986280454),(699,495453140528382039),(707,127006345126038),(710,131407277514886),(711,990910679572062229),(712,68723839205405),(738,163422896224259110650398244873),(743,3837161480654375944197),(744,68726724976693),(748,1639370194458083372),(749,1639378441399271468),(756,1135037413527748780),(761,1648378493358686254),(762,1648386740299874350),(769,127558852591751),(773,5839003689),(774,454896551270432809),(801,12953419926),(811,105561505751093),(815,2398315446753254703125),(826,1751936540138848260),(827,46732801212424),(828,1769950938648330244),(829,1787965337157812228),(830,1121527164670107745),(831,1751958533056086060),(832,1823994134176776196),(833,1842008532686258180),(834,486445941139333188),(835,68725584339004),(836,3318031),(837,108312969494662),(838,3252501),(839,37782769240639187515318308),(840,32038674249289998237229062),(841,3318043),(843,3219749),(844,3252517),(845,292763115253374996),(847,3350821),(848,572024229395554336),(850,3252519),(852,3350823),(853,1769972931565568044),(854,1787960941393371154),(855,1783483730447679532),(856,1801471740275482642),(857,1819512527466643500),(858,1842030525603495980),(861,4501446957881608257557),(862,68723839295520),(863,3350833),(864,14352044320389790793794),(865,468396903785209861),(866,14499618272979467206722),(867,14794766178158820032578),(868,105011884277854),(870,468400752277233669),(871,3726535066004918345748),(872,468427692728123400),(874,3252549),(875,3318085),(878,3252551),(880,14942340130748496445506),(881,14757800630218742456338),(882,14610298737421724516418),(883,37480722140567033904218156),(884,8523702366),(885,3318097),(889,3318109),(890,17614380552460606341468262458105921544),(891,22542136016913),(892,80273342496875),(893,7181320242),(894,2515281263158786803703400460992540),(895,756685010740740136),(896,1026900988382969956),(898,954843394345042004),(900,864771401797632064),(904,1134987379439861884),(907,1143994578694602878),(910,963850593599782998),(911,1035908187637710950),(912,1008886589873487968),(914,657604719426961424),(918,118478567704390695104086022),(919,54429382639636),(925,117661570228375),(929,544994935452770340),(930,3984965149811403989012),(935,810728206269186100),(942,2150158270771006118239077111218180),(946,68726255427661),(948,9408974512256620175567),(950,55531042111529),(952,138546988802140),(953,76469022657601430123618345),(955,3837377668281373466660),(956,66498890031614532596768916),(958,53332622876701),(960,68725181653069),(962,1035953266741813289),(964,8523595835),(966,572017632124526614),(968,3837377668281373466665),(969,3837386693623106936873),(971,4612122914324513988628),(973,1823994134915096582),(978,1134992872366907445),(985,563003284097843253),(991,563017029805056045),(998,12684615745),(1003,2150098844208105591415721020260358),(1010,1783483730917580844),(1015,1117012568181407864),(1017,1071984270032773325),(1019,1148541615004549255),(1021,69823350931488),(1023,292763116058705949),(1025,14647106646730057334788),(1026,69823350874141),(1027,58830852235300),(1029,1116972980930379896),(1031,1035926876180766772),(1033,14647138180723541983236),(1039,436895898468458528),(1047,572024229798355023),(1054,14905541226988472623148),(1060,563017029469773901),(1065,105011884302423),(1070,20771398479259925572409339057071931438),(1072,1139540463197888669),(1074,8449599696438547423365),(1078,56631157776466),(1079,46732801212438),(1080,99517413433477),(1081,846776247090651269),(1082,69827377741886),(1083,51682885672982),(1084,126455112474729),(1085,1148524020670759074),(1086,69825297276990),(1087,6510272582),(1088,46733271195701),(1089,1148536666665377990),(1090,563003286044123168),(1091,66498963579883003948712076),(1092,51682885394454),(1093,37782953708079374922121269),(1094,69827377725500),(1095,32988906012701),(1096,1067452076055625780),(1097,1067469668241670228),(1098,999917878961684551),(1099,12147720312),(1100,495453140528439366),(1101,38085258972469627871150124),(1102,13540387581146570522690),(1103,468429892288667684),(1104,127558852591785),(1105,17114652862),(1106,846776247359185044),(1107,8412724170455587283040),(1108,869296994543542434),(1109,8043708269822064246824),(1110,136901278269492),(1111,16711122996),(1112,139103590645948),(1113,139104864895060),(1114,16979525716),(1115,139100301197364),(1116,16979230772),(1117,262470492037476332793191841836),(1118,16979525684),(1119,14429790343),(1120,468429891147554852),(1121,7084401004151520624668),(1122,139102986543292),(1123,139101979771037),(1124,104465350074518),(1125,140200551743650),(1126,139102986403949),(1127,47834460618772),(1128,69825498669118),(1129,9335065933273479381197),(1130,46733808001044),(1131,140200685936800),(1132,8523538497),(1133,1335446),(1134,572025878662783005),(1135,45633759518740),(1136,69825498677313),(1137,274854729019115366590001463342),(1138,69823350833184),(1139,69825498456112),(1140,4021858607171692167176),(1141,2150190453584585897409895756611588),(1142,69827377741889),(1143,12147581012),(1144,572010484829143110),(1145,55531511914578),(1146,4464575992129231691817),(1147,207994783005536658841307095046),(1148,3984965149814021595204),(1149,3837377660034230853670),(1150,126457663250599),(1151,436895897461628957),(1152,90713266470932),(1153,563000536660975669),(1154,572025878327337013),(1155,454900949316952105),(1156,106113745027229),(1157,6510329873),(1158,69825498185745),(1159,55531042127892),(1160,1026926273861558336),(1161,414377898519330836),(1162,562985691106377760),(1163,9298230997419579539660),(1164,136904768749782),(1165,1071984268556165296),(1166,5838733320),(1167,1067421839351357493),(1168,10133700616),(1169,454892702174330888),(1170,55528894308390),(1171,7822176147521222909990),(1172,55530035380265),(1173,98966516178965),(1174,114905475416096),(1175,6509723656),(1176,55531511914516),(1177,106115489833105),(1178,8412580039323250327572),(1179,106115489980583),(1180,6509895700),(1181,55531041947701),(1182,69827377504309),(1183,454892702778163205),(1184,9298230997419579277484),(1185,1026919676791791668),(1186,69825498677280),(1187,468429892288561160),(1188,14905203422929881440260),(1189,314473646127153998484904353836),(1190,563017029805252677),(1191,3837377684776531107872),(1192,105011884277870),(1193,58035080926042198874169384),(1194,563009333223923732),(1195,4612172464368527114300),(1196,57179302821929),(1197,869298644079460514),(1198,56631627538470),(1199,68725651431484),(1200,563000536661000252),(1201,9194176532),(1202,382843355278901268),(1203,46732801359908),(1204,71333560125763489279221905),(1205,11275468809),(1206,69825297104947),(1207,117661570228358),(1208,5839003668),(1209,13355458647),(1210,55531511930965),(1211,53332622934045),(1212,6510272532),(1213,17114710209),(1214,896320790592208983),(1215,1228863),(1216,468430988847120391),(1217,122602056810528),(1218,170158797841034064484128716721079984373764),(1219,10805239828),(1220,2147647493),(1221,2751725590),(1222,29139205685253),(1223,117661570228391),(1224,62870636653085369849487502),(1225,68725651243059),(1226,563000534983155732),(1227,29139205799955),(1228,66498188942734347585355909),(1229,454896551270359060),(1230,69827377766462),(1231,69827377766465),(1232,69825297096763),(1233,1040437078246555688),(1234,382841706011574301),(1235,562985691106394148),(1236,53332488675393),(1237,9298023808193998979227),(1238,109411541114962),(1239,6510313559),(1240,1144039658134380649),(1241,562997787881611284),(1242,562997787881807901),(1243,8523669591),(1244,14362632343),(1245,68725987065885),(1246,4058752127208035762198),(1247,12953444512),(1248,562996688168656916),(1249,1013428677844263110),(1250,68725584339012),(1251,1013430327178879174),(1252,468429892288282644),(1253,1117010915222388856),(1254,68010194790013415992754316),(1255,140202833797310),(1256,140202833797313),(1257,1013428126947221654),(1258,140203236565190),(1259,9187289248323168796694),(1260,869298643609600157),(1261,106115489874080),(1262,8412580035474758303764),(1263,8301904124666082246813),(1264,1630343),(1265,314470321470415540720478142508),(1266,468430992404308006),(1267,1013431976446263389),(1268,16711999704),(1269,752161617890566242),(1270,869291495978696861),(1271,106115020112032),(1272,8412525993378942713876),(1273,1013428677844263072),(1274,1013428677172789405),(1275,8302021240249377882269),(1276,1013430876934242385),(1277,105011884302430),(1278,1144052858179518559),(1279,56631157776406),(1280,77078356066365883635171488),(1281,17114341542),(1282,1013431976379195542),(1283,127558851878983),(1284,69827377684542),(1285,56630687973398),(1286,1067410293070250052),(1287,17114652894),(1288,1040457422433755271),(1289,15503376519),(1290,1135032458745126981),(1291,6912925715),(1292,17114316975),(1293,8302030241949530955840),(1294,1148541614534877334),(1295,11141300287),(1296,1359935),(1297,140199276593302),(1298,8301827554674377588872),(1299,74961702850860256048349344),(1300,1026937271394050132),(1301,69827377684545),(1302,17114341526),(1303,139101174251680),(1304,1139516821281816738),(1305,562996688168853533),(1306,69827377872958),(1307,17114579007),(1308,810733703222796349),(1309,1013431976714764495),(1310,1148541614803321039),(1311,1026919679208005684),(1312,1135032458745421929),(1313,140203236073608),(1314,130857454854313),(1315,17114652841),(1316,140203236565161),(1317,1139534413736198289),(1318,564567155771003225575670390932),(1319,4612172464368527310884),(1320,262468981064678267941168398340),(1321,55531511914525),(1322,53332018438152),(1323,56826191711672146827321412),(1324,382843355748802580),(1325,64079746868077093224218708),(1326,17594132267013),(1327,53332488708128),(1328,1071986468787191953),(1329,17113669727),(1330,17114603727),(1331,53332421550148),(1332,572010485097168925),(1333,572010485097603104),(1334,139101979811997),(1335,53332421550112),(1336,57177826205732),(1337,5704515603),(1338,77078171589914098054824056),(1339,307041168527758110209454997532),(1340,207993875794555023565875363844),(1341,1176501089039917271056484411686916),(1342,981897982156210240),(1343,62870636594536924620849285),(1344,468429892288643080),(1345,495453140528414807),(1346,1144034165945630846),(1347,140203705860160),(1348,2147549191),(1349,1787975785739788320),(1350,1148545463832150192),(1351,9371914346387263750270),(1352,563003285440167968),(1353,16912310332),(1354,262462633392378466706752110620),(1355,495453140528439383),(1356,1026940575633997924),(1357,8389484636),(1358,68725651243067),(1359,68725651234845),(1360,69827176046639),(1361,906210194384796718875747663942),(1362,69825296998447),(1363,562985690770808864),(1364,54432000286740),(1365,12147720276),(1366,572025876515348512),(1367,37480722203628425615786028),(1368,486445941139406933),(1369,347118090598654998098115588213973709398068),(1370,20251647521559262446026768),(1371,32038895664264827462058000),(1372,3984965149810598518789),(1373,262472305868950137102397882384),(1374,572025878461669447),(1375,1324083581899038729),(1376,2751725588),(1377,33551602663459632861003820),(1378,14905446628855839596585),(1380,119688268305299409180672066),(1381,69825297129531),(1382,17114579137),(1383,1135025313731870844),(1384,6510329948),(1385,51682885648403),(1386,563000535318634528),(1387,37782953708079925550268453),(1388,9371702663459204046949),(1389,725148265993715797),(1390,68725651284027),(1391,468430992672219143),(1392,1148512474120765504),(1393,468430992873758767),(1394,46731995906053),(1395,486445941273698340),(1396,262473817100029646078455365636),(1397,468430992672809039),(1398,52231030439956),(1399,869298644079050780),(1400,292758717542432797),(1401,1639378441399312433),(1402,486445941273698372),(1403,68726255476821),(1404,490949539357368390),(1405,572025877991931983),(1406,999917327528149127),(1407,119687567288490562035482690),(1408,743153319124181060),(1409,119687567288493310613225538),(1410,140200686092464),(1411,37480722217145821701881900),(1412,4021858637960634998792),(1413,20605184100368234123130393486312914948),(1414,140203236507838),(1415,1144030860094988372),(1416,110016824845891427021455428),(1417,17114341399),(1418,269902968788186869195566759980),(1419,1783486482179801134),(1420,1144020420103487504),(1421,58830852235332),(1422,69826370846779),(1423,123314344747337198137344066),(1424,269902968788186869195566759997),(1425,571992890025566240),(1426,15571148975),(1427,117659891892310),(1428,140202632118434),(1429,17114341471),(1430,1148524014361870368),(1431,981902380337037398),(1432,103908211408928),(1433,1148544911525945506),(1434,1117018059967373353),(1435,9150584978438899138680),(1436,752158315127275528),(1437,50583642480708),(1438,69826371108929),(1439,1148539963723579554),(1440,468429891281420293),(1441,53332488609824),(1442,2150190453584401461496005454520324),(1443,122408425186410819356295234),(1444,554003234286264358),(1445,123153624596532),(1446,52231030439944),(1447,563003286044024861),(1448,106115355779234),(1449,2251609936497483573855380341899308),(1450,122060220317767),(1451,122060219670551),(1452,69825901322327),(1453,959366236432547868),(1454,106115489857681),(1455,126456589303976),(1456,69827377872990),(1457,1643872141999194156),(1458,3837377666631099293704),(1459,436893149622231072),(1460,15089670863666976956420),(1461,2147663879),(1462,3837386693622905561120),(1463,4612154448320548937796),(1464,563007134804754509),(1465,562985691710398496),(1466,981901280825409620),(1467,6510207008),(1468,10404369013426366930965),(1469,3837386691975785865248),(1470,468430992672694351),(1471,1765480330611507246),(1472,2150158273189152981948456065581074),(1473,6979977283),(1474,6678284371163511226453),(1475,12752117929),(1476,1148538315999994054),(1477,125906161991732),(1478,55531511914501),(1479,563017030878896181),(1480,436900846606229533),(1481,122607224676495),(1482,55531176370196),(1483,69827377766429),(1484,139102986404013),(1485,119687567256963715040862274),(1486,8486475169636761649286),(1487,495453140528414799),(1488,1013430876934627488),(1489,9334921799940239065116),(1490,109413085077638),(1491,53332488675408),(1492,468430992672546863),(1493,53332153073729),(1494,130857722839121),(1495,6509895702),(1496,140202296926398),(1497,140202296926401),(1498,37480722203628425615786021),(1499,262471701406067351385574752260),(1500,468430992672366599),(1501,468429893161099300),(1502,106115624304815),(1503,572025879535558743),(1504,118761685827719),(1505,3984965149813551693844),(1506,436899747497435168),(1507,563003285842878496),(1508,139646433460276),(1509,3837314625581896466439),(1510,12952707139),(1511,5704802357),(1512,69827377520690),(1513,68725986992195),(1514,29139205857302),(1515,53329870954518),(1516,140202632265903),(1517,1013431976714305681),(1518,8707854107422026244236),(1519,47834460635158),(1520,8043708269822869651508),(1521,69825498636355),(1522,5839020054),(1523,140202833731774),(1524,544974042382540808),(1525,8120721449),(1526,1139540462862344349),(1527,8302034751047723122833),(1528,292768063391268881),(1529,8302034753246813757597),(1530,4362256392),(1531,122060287959175),(1532,53330676531248),(1533,8560050449808729710601),(1534,1013430876934611104),(1535,2147663889),(1536,1148541614467629206),(1537,1148545463832068262),(1538,4362584124),(1539,9408852908468806017232),(1540,1139534415481462938),(1541,6979870728),(1542,16711876777),(1543,62871706577752443885592712),(1544,7563957791726800871560),(1545,69825498677277),(1546,88859885128367218314510342),(1547,122602056712224),(1548,1062977070777794597),(1549,1117020816129425449),(1550,8486502191785355886726),(1551,1148543264204030016),(1552,53330676531260),(1553,1044961020786090148),(1554,8302034749398522790045),(1555,1139538264443093156),(1556,752158319288533062),(1557,140200685912214),(1558,2150175605558518084890695901233196),(1559,15503532182),(1560,140203706294487),(1561,563003285440069692),(1562,544996034964373574),(1563,140203705860258),(1564,3557007382),(1565,6308946002),(1566,6308946005),(1567,127008962560169),(1568,563000534513369133),(1569,69825498636373),(1570,563003286044188737),(1571,563003285574426689),(1572,56630687997974),(1573,563003285574426644),(1574,1013431975707672733),(1575,12953444521),(1576,47830903455752),(1577,35738289143837),(1578,562985691710226461),(1579,10804862996),(1580,53332488224785),(1581,35736074240020),(1582,68723839320093),(1583,15944260919304),(1584,8560329699376254730374),(1585,7121298999746992775313),(1586,8560329699374241464454),(1587,5839142919),(1588,563003285440184340),(1589,139102985756733),(1590,1013428677844263062),(1591,16912310364),(1592,8523726935),(1593,20605184100368234344513846969725632540),(1594,6510329936),(1595,114905475432480),(1596,53330676514864),(1597,136904768757975),(1598,563017030140862524),(1599,55531511914549),(1600,6107619410),(1601,2576128491667288936085707345477676),(1602,544991085618315332),(1603,5839003656),(1604,53332622811168),(1605,12876304794493026664514),(1606,454910295165706260),(1607,262463237744553761983627837444),(1608,17282053276049279143041953820531924996),(1609,423372451980943379),(1610,8596993480850920480900),(1611,21103746020740325405992512624756146180),(1612,130857387729065),(1613,1134986279256858705),(1614,1071984268623061157),(1615,1008926177124515936),(1616,262470492037476332790507159556),(1617,122060287959187),(1618,454892702778335252),(1619,1044931881915957381),(1620,954848888547090453),(1621,116558701961237),(1622,1787965337493454852),(1623,1556643),(1624,1648378493358686257),(1625,562996686692458525),(1626,1148548761762758818),(1627,2150158272886700103058918511525892),(1628,8523538514),(1629,52231030341649),(1630,2150158270771006118241827769647143),(1631,119989023840511190087385094),(1632,3837242549296160636935),(1633,46732801130504),(1634,3726656680787848798228),(1635,69825498677328),(1636,69827377856604),(1637,238715522013962260),(1638,140203236565158),(1639,8302025743848535761041),(1640,3837377660034230853640),(1641,468418346409451527),(1642,1342316552),(1643,123616465476733269268643844),(1644,2576175541549621358745259415650348),(1645,1639370194458026028),(1646,110016861721360227189096492),(1647,68726725238869),(1648,999898081778991156),(1649,47834460594229),(1650,8523358256),(1651,4362584112),(1652,468429893160902701),(1653,9187491977934352736390),(1654,3394583752918373408805),(1655,89618654216292),(1656,1139540463197847709),(1657,11140587543),(1658,1639370194458083389),(1659,65894058146388948185825332),(1660,563003285440045109),(1661,69827377356839),(1662,56631157776469),(1663,1753251),(1664,69827377872961),(1665,1035949974583173326),(1666,20771337592410081520240230993746149422),(1667,3837386693624247787561),(1668,14965989461),(1669,68726724984883),(1670,14905446627756327968812),(1671,1035947774888738918),(1672,125907236135081),(1673,57180980633668),(1674,9408708765239559323805),(1675,140200685994144),(1676,981897982156111924),(1677,869298093518241952),(1678,88859885128367218314510359),(1679,563009333223759925),(1680,1842020082055135297),(1681,67623992074276),(1682,14905446628856040955950),(1683,468430992873914404),(1684,6198808639032118452264),(1685,1008905279020638229),(1686,5172640904323903507384125253754932),(1687,8412525996127856271412),(1688,77078356129417375983075356),(1689,1946337300),(1690,1148548761762783375),(1691,9999933505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755665,get4 s2755665 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755665 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcfc46583091149 0x25c40698118914b 0x18cc67f8acd0fd2 0x18cc3b0411988f2) (w 0x2b344b887e8958f 0x46456380e10c66 0x46627f8ab3034e 0x4a20d3c30b1401)) (q (w 0x364341806980d2 0x4344b883d901ca 0x62c39487bb0a36 0x28063de81630312) (w 0x136c2538d2107b1 0x11845008a269567 0x12ec27f863b08f2 0x134c28587c5094e))) (q (q (w 0x46426d84d50e92 0x3384696866e9403 0x4642858a010fa2 0xc9445d411989fe) (w 0x289e0868c389403 0x3452563c3291175 0xf1408c4ce18316 0x34560868d328233)) (q (w 0x210c0c5879d13dd 0x136c26a87630992 0x3052690c1190fa6 0x146c5594d2d8ac2) (w 0x134c4088d210fd6 0xf161e2811909b6 0x136e0c583171a35 0x210c26d8d150ec5)))) (q (q (q (w 0x1fac5e480e70a72 0x1e7440881eb0f72 0x136e08c83c510d6 0x4641e2863310d5) (w 0xf1467187d2878b 0x21da08cc11909b6 0x1a8c69643c5820a 0x14e6216866a89b7)) (q (w 0x3382559c4e914f9 0x2f263e287bb0ed6 0x7fa258c6410961 0x46461e4ce184e2) (w 0x348656484668233 0x8aa455c0171155 0x132c3b14d2d8666 0x46628e81189a67))) (q (q (w 0x3224084841107b1 0x46c072854514d6 0x1e62535c36d0a12 0x46461e4d398c66) (w 0x34b619b8d2c8233 0x32560ff8c95040d 0x32da69dc5bf0c1d 0x3943414cb78702)) (q (w 0x9742f94d3d81b2 0x35061f983ca9a7f 0xd326a1c237055d 0x156a6a2c6631962) (w 0x278c3334d47888e 0x352e1f983c29a93 0x7440ef858510a1 0x15ba6a6c5cb0b92))))) (q (q (q (q (w 0x30fc4238d4f86fe 0x17242e38a8310a2 0x7ac08c87b10b96 0x354e0c589089aa3) (w 0x35346a889ad0585 0x4640f587b108aa 0x27b414289d88233 0x18b43ca41eb9a36)) (q (w 0x282c3e449ad8ed6 0x318663085969a9b 0x3843af4d518b76 0x8ac06782d89aab) (w 0xae443981b91016 0xafc0ed81dd0612 0x229643488a50582 0x22626abc1190c5a))) (q (q (w 0x165a6acc7c9101e 0x35642dd8d5113c2 0x1f1c15d85eb08f2 0x1f3c314866f0cd6) (w 0x30bc6a64d598232 0x1f4c6ac8d5b821a 0x115408c89ad1aae 0x7fc11e88ca9ab3)) (q (w 0x4646aa4d5d857e 0x28ac4334d5f8c5a 0x1d526b0c1190c66 0x18b46b04d6381c2) (w 0x35964fd82c09ac3 0x35843e78a2b1159 0x29ac23e4d618232 0x357a535c45510ee)))) (q (q (q (w 0x2afa6abc0d31aae 0x16ec4504225844a 0x1154082848b1a9a 0x11546ad81190f9e) (w 0x22ba6a6c0d31ab2 0x355c6a64d59835a 0x24ac08c89ad1ac2 0x4644d68d611aae)) (q (w 0x6e41e286429a9b 0x1f9c6aa830f0572 0xf16316851d01a6 0x2a526abc18b03d5) (w 0x357e12e8d5b8472 0x14746ab8a6b0f89 0x26b41e2892b0f76 0x34c4528d54878b))) (q (q (w 0x3586627895a94d7 0x3562535c62d14d5 0x2f240f581630a16 0x1f3c49587bb0fa6) (w 0x26b46a683c514d6 0xfdc37e41eb8232 0x26b628e8c3c878b 0x202c0ee80550585)) (q (w 0x1e5445280ef01ea 0x15608c89ad10d2 0x1d7c08c89b3112d 0x18b40f580550232) (w 0x214e42982be80ab 0x27c244bcc470f89 0x1543e781eb0c52 0x105c30740558232)))))) (q (q (q (q (q (w 0x138c3f741eb86be 0x354400581ce882f 0x73e10282070476 0x81627184f30035) (w 0x105a452c18917b5 0x14ac3f7441789e6 0x17fc4a049b38a4a 0x2f824a0c9d90626)) (q (w 0x1ca2102c4e3040a 0x13c468c49f180f2 0xe6423e4a6b89c2 0x2f862f585989793) (w 0x296261ec1df1aa1 0x27841ba4c47805a 0x354661788569a9b 0x356626984c31175))) (q (q (w 0x7f22b5c56b08d5 0x2d8c2ec41fd8992 0x359e33d87e496c7 0x1f9c6b4cce300a9) (w 0x26b44344d6b8232 0x1e40914d6d8232 0x235c0b1818d0e7a 0x39c08c8d6d021a)) (q (w 0x48c634883e8247 0x154073811908aa 0x48e6b5811910ce 0x39c22a8a2b13b9) (w 0xbb41144c6980aa 0x18a463487eb09ae 0x1f82634c12300aa 0xec46b4810d1892)))) (q (q (q (w 0x1fa2634c12318d2 0x31a602a8c6919c6 0x77c61e8057039d 0x2e5202bc6290b76) (w 0x90a0e7c05501ce 0x183c30b8269088e 0x355c519875684d3 0x18a441b878708aa)) (q (w 0x1540e7812318d2 0x73c22a81fc839f 0x18a450a41cf80aa 0x48c22a81fd88d6) (w 0x48e02a80e7039e 0x73e1d483a71941 0x6d2519c39917c1 0x2e5615882b305d2))) (q (q (w 0xf1623583c508d1 0xad25f0c5e50455 0x261c1834c698046 0x39c3ca8123130f) (w 0x4646b487e700aa 0x35a6696835e9943 0x196c6b5c2990bca 0x35be22183c89adb)) (q (w 0x48e65086270245 0x25e227dc4fb1565 0x60437b497981ce 0x32861b58cb69567) (w 0x2d7a65bc0e11a29 0x1d1249bc2bf126e 0x25b2635c2b518d6 0x17944654a219442))))) (q (q (q (q (w 0x18bc3c34d719146 0x2b6656c884e9ae7 0x341a6bac62f0f59 0x34b415f4d078b52) (w 0x21a46848acc9aef 0x28fa4d6c627135a 0x18bc4224d098c5e 0x58c0928105185e)) (q (w 0x35d46b985a5060e 0x39c08c85ab0b62 0x18cc4d681191a12 0x16ac31787de935b) (w 0x26b431387e70232 0x34262f18616935b 0x1f826b9c5ab0231 0x25c44d64d758b4a))) (q (q (w 0x12e609a84b89af3 0xc2c18e85ff186d 0x2b9e2d18ae6863b 0x248a6bdc2a30565) (w 0x23342b74d7d83a2 0x18a43d64d7f8976 0x1dc0bf812a9b03 0x361603581289b07)) (q (w 0x4fa6c3c1d303e9 0x1bc0fa4d89896e 0x362e296849480df 0x29423c9c5a30f25) (w 0x8cc3734a5186de 0x320622d8c808dcf 0x69a0e7c36d039d 0x1ba44a541a789ea)))) (q (q (q (w 0x2a5e2d08a969297 0x2502659c2f91965 0x1e40954941862e 0x1cea6c7c17f1b1b) (w 0x326461f8c2f085a 0x30fe0d482b28e77 0x1d1a6c8ca070ccd 0x6c67b4d9381c2)) (q (w 0x1fde29585250fee 0x1f3a67bc0e71af1 0x189c67b8d798c66 0x1eb42cf87ae99ef) (w 0x16ac3d647858f0a 0x16c43dc4d958b62 0x13fc5e485929b2f 0x14746c8847c9793))) (q (q (w 0x26c408c4d91865a 0x17dc5e48a0e9b33 0x4642ce84551b32 0x167c42c4bc999ee) (w 0x229c41c4d99909e 0x35ce6b98cf6914f 0x35cc6cdc5a51089 0x2f2467b81191ae7)) (q (w 0x23c41cc85969793 0x167422a8d9091e3 0x33dc4d68bc90232 0x279e27f89e6935b) (w 0x35ca5e4c105185d 0x18bc67b8119135a 0x35ce2d28858935b 0x1c026c8c5a50f91))))))) (q (q (q (q (q (q (w 0x16ac6cd4d9d8b56 0x1e742fb85949b37 0x16ac3c34d9f8342 0x1e7c2d787c69b43) (w 0x369603e879e9b47 0xda635c1ab18d5 0x369e1a582b50362 0x18526d4c18713d9)) (q (w 0xec23b45fb8bf6 0x36b616e8ac49b57 0x7626d7c5ad0e89 0x25c43ec4db18352) (w 0x23c07b814e9b67 0x13842788b749b6b 0x26b417e87a69b6f 0x18c45042fd8c62))) (q (q (w 0x8aa2ddc5bb187a 0x25c43f3426184c2 0x30f60ef8c649143 0x5dc62d8cf3069d) (w 0x33ce25d89ae98cb 0x31926dcc6e70ae1 0x25f42cc4c6585d6 0x21f433083230bd6)) (q (w 0x23c628488f10c36 0x25f627684f50ea1 0x36ce4d686311b65 0xb7e16f82ef0d65) (w 0xbbe17182f50d65 0x6c449f83831181 0xffe1ff839485eb 0x11e46d98cff130d)))) (q (q (q (w 0xa8415842fd85fa 0xe642f5859a9183 0x1d3a4c3c4830f1a 0x8bc1a94db381e2) (w 0x7da6ddc2e9056a 0x6c1b94dbd84fe 0xe3c1c583ed002e 0x18c446c87d89b7f)) (q (w 0x77c4784dc1935a 0x261e08689869b87 0x11f26e2c11d17c9 0x2c5a6e3c36d06de) (w 0x120c3c688130836 0x1cb633c872c962f 0x2e826e4c1630251 0x12dc2058b750942))) (q (q (w 0x2184108814b029e 0x1d4418b897d0316 0x25f60ef89868423 0x1984332825d192d) (w 0x16b42b886190c3e 0x19242e988930356 0x224e28489ad0fda 0x1e9c4498cf317d9)) (q (w 0x84440b850912fa 0x26b423c86310ea2 0x35c07180df01a6 0x26b445a8dc105fa) (w 0x48609083ca8423 0xf1a449c6d30711 0x43c6c2497d87e2 0x2dae0878b6a930f))))) (q (q (q (q (w 0x21f25d0c8d90f75 0x2c5c3c6847f04ba 0x26b410888b88f1b 0x197e32f81f68423) (w 0x2ffa108c6270421 0xc74463487d82fe 0x29942928b75162f 0x20943a88817141e)) (q (w 0x8444d686310ef6 0x95264bc2fd01be 0xd4409482cd0086 0x320411687d9069e) (w 0x4340b7815d02c2 0xc8c27f88cb0672 0x1dec41288a3141e 0x325c31887ed103a))) (q (q (w 0x38c06f8211135a 0x22da021c2fd01ae 0x2ca0aec043135a 0x2ce1ca8039006a) (w 0x44e33d81131025 0x32242a28a6915fd 0x9560d585708423 0x6ac3c8858f0569)) (q (w 0xbf669682c0859b 0x2b82038c33900e1 0x10ac4b7458f9372 0x2b8630f847c916f) (w 0x1cf257fc4430e71 0x94455b4c9780f2 0x36162928a0e99e7 0x15526e0c17517fd)))) (q (q (q (w 0x5940954dcb8896 0x184a6e7c0df1b9b 0x5940944dd18486 0x10f426785469ba7) (w 0x37561398350899f 0x2dea03dc07b1b79 0xcac6ea4dbd8ac2 0xa2e145822a9baf)) (q (w 0x44a6ecc1050581 0x1372088c8130222 0x1cc08441139916 0x204e0398a5c89bb) (w 0x218a52ec0731319 0x34fc3304c8b8dd2 0x32c665886669a7f 0x21426edc3310ccd))) (q (q (w 0x2dfa6eec5c9152e 0x2a5c4ae86c504b6 0x941c44b7f9bba 0x1a0a6eec3c90786) (w 0x120a6efc0e301ae 0x1f8a6f0c5450776 0x4344ff4de3959a 0x1f7a6f3c50b1bcb)) (q (w 0x1f7a6f4c7e10b3e 0x37c6324deb8b56 0x31a6634812a98cb 0x1b624acc3a112b1) (w 0x1e6c16f4ded8212 0x37be21780b885bf 0xb126f8c2eb18a5 0x1d45a049b99372)))))) (q (q (q (q (q (w 0x2b4e22e8ad29683 0xa7e1d08a17053d 0xea608783a91379 0x1d41b7861f053d) (w 0x4346438a0b00da 0x19e43cd89889be7 0x374a6fac6a30d4e 0x263c2ca4dd3821a)) (q (w 0x2624340498f8b26 0x19fc35b479b8f36 0xce445146b78502 0x37de31b87ca9313) (w 0x171c317885f171e 0x16c43d84df98b9a 0xdfc4774a499492 0x18dc42348ef9636))) (q (q (w 0x14a450788509bf7 0x256c1af4dfd90c6 0x1e3c19c8b3303c6 0x20720f1c86310a2) (w 0x1b43404dff8c62 0x2004092812901ae 0x357415c4e0182da 0x9a6aec1df037e)) (q (w 0x1ec46fe883b1bf2 0x21445168c2f0fc6 0x211a701c82d10c6 0x171c3f18df904aa) (w 0x6ac40342558b96 0x262412a4807908e 0x218a12ac86310a2 0x291c3d84df98762)))) (q (q (q (w 0x37ec3e5825584aa 0x37e442d88471492 0x218a524c86310a2 0x216a12ac85104aa) (w 0x29244288df90b56 0x9c6ae87b09bf3 0x4a4069883b00ce 0x1be40b681251bfa)) (q (w 0x1f8c0828115022e 0x9543e581e31c06 0x1e3c52485651bf2 0x78e4288863105a) (w 0x172424683991869 0x89212ac5290b96 0x49409480e500fa 0x5b45398495020a))) (q (q (w 0x160c2c28399074a 0x20042e585c90426 0x27443f142258b4a 0x95424b881d044a) (w 0x121c6f142258a52 0x1a9c03e8abe84ab 0x5bc09482131c02 0xd440e28ce08427)) (q (w 0x9c19188cb0f62 0x84c3e58637057e 0x17243c7858503a2 0x45c37c801f0b96) (w 0x4140948067022a 0x954112883b02de 0x1694416886303c6 0x27ac15e41c583c6))))) (q (q (q (q (w 0x2e3c3f183390b4a 0x17242e685c710be 0x18dc3e5862f0b96 0xb0a12ac8630427) (w 0x71412a884707ce 0x124a0e2c1e30b92 0x167c44c82558732 0x84c42343e78b92)) (q (w 0x31ba109c86307ce 0x207443286310976 0x49461c80e70eb6 0x1be40828df702de) (w 0x22621f3c115022e 0x167c0948b1b0772 0x4140b783e7108e 0x89441d81c50426))) (q (q (w 0x78c431882d0b92 0x18a44988846838b 0x217a0f1c0e70992 0x18ac40e81e30c4e) (w 0x12345fb858c83c7 0x126c294863d0cd6 0x78c31687ca8427 0x71442d82131076)) (q (w 0x12320f1c863105a 0x39c6ff4225892e 0x160e2fc859287cf 0x15622c6c4250919) (w 0xbb43e546a78316 0x1a9c3f18a930c5a 0x2a6c25d84d50eb6 0x18ac40e885f0936)))) (q (q (q (w 0x62c4cc84768d4f 0x1f2c17c875b01ee 0x2932400c2db0c72 0x62c3e588730c6e) (w 0x4943ad80d301ce 0x1f8c400881d09aa 0x45c37c8157065a 0x124425d82db020a)) (q (w 0x194c3b88b610cc6 0x217c2e485cd0b8e 0x55c57648019946 0x23ba4ccc0e710cb) (w 0x18dc43988471b2a 0x25fc08a81170df2 0x13543ad89990f96 0x194c3b88b6105b6))) (q (q (w 0x17242e685c7146a 0x207442f81e3105a 0x1a9c42d8801092e 0x322a353c82d03c6) (w 0x1f2c1f3866310ca 0x19742e485cd0c66 0x2dca1f3c6a703c6 0x13fc37445cd865a)) (q (w 0x322a1f3c1e307ce 0x1a9e41d865d0a22 0x172e2e585c91869 0x78e0f183e70d4d) (w 0x11a21f3c0e7125d 0x142436446a791be 0x58c09246c98c7e 0x2df42098ae08dd3)))))))) (q (q (q (q (q (q (q (w 0x12244f0896e8eb7 0x16542cb82c30bf2 0xb540a281388913 0x89c09c42d5819e) (w 0x20065fb83b28ee3 0x21ce07482eb14b1 0x1ccc3e180790ced 0x2c940d0822a91bf)) (q (w 0x12345fb83b30b2a 0x196c2f286070c0a 0xf946048135028a 0x51627085550ab2) (w 0x18cc0a289ad11bd 0x11442ac8163031e 0xd7a302c4e10aaa 0x4e432d83330c12))) (q (q (w 0x302424880cf05aa 0x13842ac818b0aaa 0x1e42d58a808c0f 0x181430387331052) (w 0x155421a862f08a2 0x63a302c9ad09c2 0x15542ac84510c0e 0x20c20a2c14509c2)) (q (w 0x18144d681450c4e 0x20540868bfe8c0b 0x1f62303c6310e62 0x114430346098c62) (w 0x13842ac81630aaa 0xf220a2c1450c0a 0x1a0a302c12916ae 0x181e1ec81070216)))) (q (q (q (w 0x10e421f8129131a 0x207425080790c0a 0x129431d816b0fda 0x1cc431987c1028a) (w 0x28a221fc4e1114a 0x10fe318843f0c5e 0x1f1a46fca270ea1 0x1caa477c9431786)) (q (w 0x2322497c16d02d6 0xb561ab8a3105aa 0x1e7c394818d060d 0x594095807d00f2) (w 0x35b2464c76b0e92 0x643b842d585aa 0x25fe03282c48ee3 0xfc1f4811715f9))) (q (q (w 0x27431783910392 0xf7c09c821d05ae 0x161c115409d8ee2 0xc545cc41399a5a) (w 0x12541d98139062b 0x27400980cf026e 0x1dc416a8087810e 0xf940c6818b0112)) (q (w 0x125c60484e10c66 0x21a04ec523028a 0x2f6c319808907ca 0x13840a284971812) (w 0xd8a043c3070a46 0x4d45a885e51a5a 0x3024043831710c2 0x53c452809a810f))))) (q (q (q (q (w 0x3c0808771062e 0xf7c043821b0032 0x125c60484e10c66 0x21e04e8523028a) (w 0x26e3e089ad0f85 0x2764188cf71169 0x26b431888df0135 0x4de2928acc826b)) (q (w 0x1d4c39980df1b19 0x58c04386330f86 0x1e43984139831a 0x18cc09a813885ab) (w 0x1dfc5174139810e 0x18cc09a8139010e 0x36bc3d44135810e 0x1dfc414830701ce))) (q (q (w 0x18cc04d85d3135a 0x18c43178627013a 0x21c09a88610316 0x1e9c06987448273) (w 0x574183814b0f0a 0x20543bd8819096e 0x18bc04e8139087e 0x62c31885d30136)) (q (w 0x4d4313831710c2 0x21e2708633010e 0x1dea04ec6270f29 0x2ce416141358c62) (w 0x6ac39880770b5a 0x1d4209cc8190f4e 0x4140b58d5317aa 0x22d445c87310272)))) (q (q (q (w 0x351a09cca4b0c62 0x9440fb43918a4e 0x10fe0d5807d1246 0x4aa09ac1350271) (w 0x4e60b1818b1952 0x4aa09ac62f0269 0xb5409c458782c6 0x1f043bd8a4b060e)) (q (w 0x1d1608a86428273 0x4d431886330271 0x344199813c826b 0x35b209cc1150582) (w 0x23f429384910aa2 0xb0c1ab830713a6 0x4f61838c2f0582 0xb661af82d91151))) (q (q (w 0xdd40dd802f0499 0x196c2a48551091a 0x34b41ac82bb1ad6 0x4e409d830705b2) (w 0x4f408b80871aae 0x4e61bf8af4805f 0xbc1ab8b871461 0x355c18386330112)) (q (w 0x49a017c13508c2 0x6840cf81ff00ce 0x236c07381050532 0x19240178d390ed6) (w 0x58c6c6402f826a 0x3845258733060e 0x26b43bf8d570ea6 0x1f0a017c02f026a)))))) (q (q (q (q (q (w 0x26b407380898c66 0xbc56087a88277 0x4ee09a89ad0276 0x4ec525816b0e65) (w 0x4ee09a89ad0efe 0x1d7a09ecd550255 0x39c03b84f518be 0x22f442580e718d6)) (q (w 0x189c39e81350c5e 0x1ed431387951496 0x2cd216cc627005e 0xbc3da82d90c5e) (w 0x3846e642d98c4e 0x24ac23743078eae 0xd5c662894286af 0x1f418343579256))) (q (q (w 0x294c3d6430786ae 0x4d431983070e8e 0xc1e27a84bb005e 0x18cc4958c6b1191) (w 0xb6409a8d95060e 0x1f46e64357805e 0x24ac1ab87570a93 0x1a121abc1350c66)) (q (w 0xb6c32d846b0ba6 0x1eb41bf85518452 0xd5c342cd950f3e 0x18cc16c81351256) (w 0x2a621abc02f060e 0x62c0438391118e 0x4ec1838357062e 0x1dc463588ee8ee3)))) (q (q (q (w 0xb646ca81350d0a 0x174c01783070c66 0x3462017c35710c2 0x53c205839101ce) (w 0x21840c5802f01a6 0xc1c3198357062e 0xbe09d8135010e 0x58c043c96b0255)) (q (w 0x18bc0174135831a 0xb6603b8484805f 0xc1e59789ad16e9 0xd5e21280170765) (w 0x2fba1c8c44b1a31 0x148c0a246858a4e 0x18041d685928ee3 0x45c08a83728c03))) (q (q (w 0x275445b86708f0b 0x2d84519847c90c3 0x4a401081249153 0x22de13c8aa68043) (w 0x22f656a8add0d5d 0x3332464c18d0171 0x2942032c9d500ca 0x11bc2348045004a)) (q (w 0x162246fc1250256 0xc7c09480470092 0x248e2dc861691df 0x120a4c6c1190fb5) (w 0x20642d089bd14c6 0x18b43e049998742 0x2666086899893a7 0xd860c589d906c1))))) (q (q (q (q (w 0x206a4f0c62d00ad 0x9b24ccc9990762 0x206431388230d92 0xafa136c999104a) (w 0x18b43e086c91afa 0x1e9c03e86271046 0x206c23c862d00ae 0x266440c826d104a)) (q (w 0x37c17c82b480af 0x274c364c1ab04db 0x4ec41188190ea2 0x354c23c8057102e) (w 0x15e02b88170ef6 0x1f402b8c870fb1 0x26644db882480af 0x266623c89e08277))) (q (q (w 0x1e9c4cc813b1035 0x126c606405780ae 0x187448f85788277 0xbb415a82b10346) (w 0x26b43188816923f 0x1e7c6d180ca9333 0x34624e9c7c11286 0x26a4f5c52f0a5a)) (q (w 0x138c1f6409b8c62 0x292662689f30ab2 0x3182525c1a10b35 0x11f2531c1a1002a) (w 0x352a540c45b094e 0xfec26c4aa787ee 0x2df41ce83c2957f 0x2bb60158b4495c3)))) (q (q (q (w 0x22ea57ec0a9016d 0x36c65f4b1b8832 0x2ce622c8468966b 0xecc11240db81b6) (w 0x2dce21283b296af 0x1daa4afc95f08d1 0x143c29f4b878c66 0x2f560738c8c9787)) (q (w 0xac25c3c0e7170d 0x2812326c61d0c9a 0x137c2ac4bef8a52 0x148c5ab4c358a46) (w 0xc8c6024b5787ca 0x31be08288da98c3 0x328e06c80e50d01 0x11f2654c07d1985))) (q (q (w 0x4aa65fc45b043e 0x333a47bc12911ee 0x1845014cc588a2 0x35c33c4061945a) (w 0x33864c9860c999f 0x33de2b085a316f5 0x119a69cc4c910d5 0x2db445d489f913e)) (q (w 0x1d4036829e9a97 0x10f42668546853f 0x160e1d685829abb 0x36aa6b5c62b10d1) (w 0xa1c4ec4d6d807a 0x35f62838482850f 0x20926b5cd6b1049 0x1e743c24da38c6a))))))) (q (q (q (q (q (q (w 0x2d565aa83c69b57 0x9c414d8a710f71 0x19ec0368a889b5f 0x4a26e6c6e51513) (w 0x210a6f1c06d009a 0x1f43024df782de 0x2a3e08a8a8e9bf3 0x37ee27b84e70021)) (q (w 0x37f60828baf0f71 0x424e1c3ad1385 0x37fe6b684eb09be 0x37fc700c6390399) (w 0x37f442184971386 0x10b42e18c9c9c07 0x18e424681c9084a 0x125c5478dff0a4e))) (q (q (w 0x9a64ece030c76 0x37f44214e0388f2 0x9c0e64c9d993a 0x37f66938858839b) (w 0x368c3dc84790399 0x1d8c17c8514839b 0x12cc2158a8509ee 0x18c4249849110d6)) (q (w 0x10ae0d18d6d0976 0x1d8a5eecbdd1509 0x13fc25b814d1376 0x10c421380b4829b) (w 0x242c3a0814d17ba 0x2e9405a414d89fe 0xf5c21a84430e82 0x21ac0a684950732)))) (q (q (q (w 0x31620a6c4710c62 0x53421544318302 0x86411d82450482 0xec70187d30392) (w 0x7340058033007a 0x327456c81cb0f72 0x5364128d6b1b46 0x380424b8c6d1bfd)) (q (w 0x35ac64e814d1086 0x12420a6cda3104a 0x366469341c98a46 0x30bc6fe41cb90b2) (w 0x213c0d189b11b56 0x368c0a6803d06ee 0x72c427403d9ad6 0x73645f87168397))) (q (q (w 0xad417c876301e2 0x3cc0e640f181a6 0x68c01d80f10fa6 0x2b4201dc825029a) (w 0x96c44d40f189fe 0x21642b085891132 0x103c4318399075a 0x3cc078848c81e7)) (q (w 0x13dc2738843150a 0xbe4172876309de 0x293c3e985d70a2a 0xec23b84bb0c72) (w 0x213c01e89b10346 0xee4128d6b1b46 0x21aa01ec4eb17f9 0x209401d80f38c62))))) (q (q (q (q (w 0xabc17680f28077 0x6ec6bb41cd8fd6 0x77c3ce8a8f0477 0x12fc2ed4241985e) (w 0x1b9438684ff0a82 0xe74340867b092a 0x162405e8399076a 0x190c0e88717045a)) (q (w 0x218c47782c3117e 0xdec3a185611022 0x213c0d1816f0706 0x6ec32142459362) (w 0xee46144245848a 0x34b40b78129057e 0x9140828a8f0376 0x90442c81cb0ac2))) (q (q (w 0x125c42181a30f3a 0x158a120c9b1109e 0x151c2a28c150d52 0x9165bd83bf0772) (w 0x1b941da85050a89 0x2fc648867b0b12 0xe0c122812b0252 0x1d0c5bd88ef06f6)) (q (w 0x21640e5856116da 0x60c427881110c6 0xed460b86048397 0x36bc49142458772) (w 0xf2421a84430e82 0x2f240e543b59086 0x26c43f581a303d2 0x35ac6d1814d0482)))) (q (q (q (w 0x209401d84971086 0xa8468683528857 0xbb43d985d70d02 0x1f4c43580d7039a) (w 0x10ac09286390c62 0x218c2e983b500da 0x68c0f481cb1022 0x1fac0c182450706)) (q (w 0x125c421884f0482 0x368c0a689b10076 0x30ba122c8251ad6 0x15ca1dac1bf151e) (w 0x7343108571048a 0x1fac0e583b50fa6 0x210c0f481a30482 0x26c4427803b092e))) (q (q (w 0x20946b58da3029a 0x8e411983528077 0x72e61e87b8829b 0x33606680cf028d) (w 0x33e0a784b5027d 0x106428a85630ca5 0x2224071848119ae 0xad430e86230546)) (q (w 0x378409441cd855e 0x906086850b02de 0x20d43ce8d531086 0x21ac3e9826d0ec6) (w 0x209431c81a30c62 0x18e43e942458076 0x43c034828084db 0x1acc35586810d72)))))) (q (q (q (q (q (w 0x5b41a9834f04a6 0xa8c15082b501c6 0x2044431826d05da 0x20d4318886b0346) (w 0x5b409540698fd6 0x91430587ea876b 0x175c034803b106a 0xec412863110d6)) (q (w 0x30c4b84069848a 0xb3c12c86b30d02 0x7dc0f8807319ce 0x68c40888631796) (w 0xb3c60240c38c46 0x1764383867f05c2 0x2094318886b10c6 0x7c603482450fd6))) (q (q (w 0x7c41fc83f50195 0xec41a80c304e6 0x35ac2d882450fd6 0x7c613c8a708187) (w 0x1fac0d185b10186 0x2222061cd6b048a 0x1acc340810f07fa 0x5341a9834f04a6)) (q (w 0x145407183fb02da 0xbb415182a1056a 0x30c3dc81c10fa6 0x20444318069109e) (w 0x2094318886b0346 0x9143f5803b106a 0xec5c7826c8077 0x2094318886b0c3a)))) (q (q (q (w 0x9b201dc2450fd6 0x18c443581a3134e 0x209412287eb0076 0x1a60b683528077) (w 0x53a061c5b114e1 0xe220e0c1491356 0x8bc15a424587e2 0x5c45f8426d8462)) (q (w 0x19041808650859f 0x10f421b86e515ee 0xd42180c70b0992 0xc042a343fd8fca) (w 0xc060c18a8b0992 0x10ae26487810a8d 0x11c66eb8b470d65 0x2a5c240c6350f8d))) (q (q (w 0x16fc30b44b58bd6 0x22643e344b78bbe 0x12d43e444e7901e 0x167408c87c10bee) (w 0x17ac2de84e6896b 0x17dc3e486170b3a 0x1f3a273c44b0c26 0x184c30b84e7096a)) (q (w 0x100468c44b58896 0x3462213c4b3084e 0x112468c44e789be 0x9bc0544449889a) (w 0x1d0e03e8a5484df 0x294a44dc40313d5 0x34f46c748bf8996 0x26ae2278d089247))))) (q (q (q (q (w 0x1ca21c8c4470721 0x148c2244a4f82d6 0x3462224c5590abe 0x138c3428a5589e6) (w 0x1562224c1890892 0x8164f98c4d040a 0x15642af85230721 0x2a5c2918a54952f)) (q (w 0x29560c589f3040a 0x1e7c3a4892b0a91 0x1f0424d813b14aa 0x354c3a44a558c56) (w 0x22b43b5897509aa 0x18ac31487c70f82 0x2a0a4baca550f86 0x26dc3e44a558bd6))) (q (q (w 0x2e962f58b6095b3 0x2a5c4f9803d09cd 0x2ea451a44e7892e 0xfe438389e30cfe) (w 0xbec30f845719b6 0x2704328846f153e 0x1d2449584d512be 0x2a5e31f87cb0f7a)) (q (w 0xd8c54a82711b0d 0x194416d82c90472 0x2a7e19183430caa 0x32c39484651975) (w 0x12ec2ad843508a2 0x28d45b084ff153e 0x1f42d3863f0f96 0x54c0934a9f8f3e)))) (q (q (q (w 0x2f2e3cf807d1582 0x34f45eec3a5078d 0x55443a4bfd88ca 0x2b040938bcb180b) (w 0x130c26983d917fa 0x1f42d387cb0f7a 0xb1c5a84bcb8f3e 0x174c11c860f152a)) (q (w 0x17b45e586550ca2 0x62c54f85eb0bde 0x1f2c3b58a970282 0x1e7c2d3863f0686) (w 0x1f2431a87c10aca 0x2a565c589750f9e 0x50426c832f1ab1 0x226412783210832))) (q (q (w 0x90c2528a3516c2 0x183c22383910bd6 0x174c2ea85d70c2e 0x1ef416d86550ca6) (w 0x18fc29a865d0f96 0x1bda121c7c90fa2 0x6340c587291256 0x174c09c424f82c6)) (q (w 0xc8c51a85eb0c1e 0x93e2d3824f06c6 0xe442a68bf716ad 0x279c5b0454d892e) (w 0x18542e985eb0ca2 0x125c273854d0c2e 0x1f1c121824f0f82 0x1f0c01787d10c7e))))))))) (q (q (q (q (q (q (q (q (w 0x1e7c2d38a9515b2 0x90e4ba87cf0f92 0x93e1ac835b126d 0xa4c3b58d2d16bd) (w 0x23e2121c2430512 0xd662d086170ba6 0x36a41af832116bd 0xd6e19c83b1053a)) (q (w 0x58c0b489090e91 0x15363b58511035a 0x286237bc3af1781 0x275c3e749e78676) (w 0x277a4ebc7c3021a 0x19bc3e2833516a2 0x279c4eb84ff0a16 0xd8a4ebc76b0f86))) (q (q (w 0x16dc44d49df93b2 0x1dac2fb8a0f1666 0x19b42ff8b5e9137 0x275c44d81e90672) (w 0x2504582489b8f9e 0x1e7c14c86290b82 0x226e3e7876b1136 0x13443148a530f8d)) (q (w 0x226c3a482130f8a 0x1f3c456862b0f82 0x13543148d2e93af 0x226c3a487cf115a) (w 0x18ac4eb87c30f82 0x24ac234489b8f9e 0x1f024ebc7c108aa 0x1f3c456862b0a9a)))) (q (q (q (w 0x1f3a2a6c89b0fa6 0x25d43e2489b8c56 0xa422a6c7cf0a9a 0x11f2143c9ed050e) (w 0xa4628e8b61140e 0x15024bac3991b15 0x5645b0454196fa 0x18d451f4a07946a)) (q (w 0x2a5e55288ba952b 0x1e12400c8011711 0xf1c1cc848f0ed6 0x123e03e8377152a) (w 0x19ea137c43304dd 0x331a219c07500da 0x2a7e3e284bb086a 0x5bc3e284bb1259))) (q (q (w 0x1944b7492d8f8a 0x1e46284b7d93aa 0x138c3a4892b02ea 0x24b422887290722) (w 0x37020bac7c10f86 0x8142488749020a 0x154c228872902ea 0x5d6213892d0a9e)) (q (w 0x5d2496c4df0721 0x1e41e44175952a 0x1f0c2468b8b8732 0x1ca426f87c10232) (w 0x10d42a784510722 0x1eea5e0c175084e 0x5bc2a34215842a 0x2a7e5e08a9e9797))))) (q (q (q (q (w 0x109c54f8a0f0fa5 0x12ec21a8bca953f 0x2f2e1bc846e9783 0x11641d2839d1941) (w 0x1e4234846f0792 0x1ca425287c11256 0x11441c884e7040a 0x2f043e2854f0aa6)) (q (w 0x109c25d84350f96 0x81654f87c902ea 0x10d44968ba70f89 0x1f0c08c87c10976) (w 0x275a0bac175040a 0xe44102c4df09c6 0x28e432a45538976 0x22b431f84bb09c6))) (q (q (w 0x24b42c68d18925b 0x100421385530f86 0x5d42a687bb0f9e 0x12ec10245538a9e) (w 0x8163e283910f8a 0x2dca212c4251105 0x34645fb8b890762 0x1f4c10287c3084a)) (q (w 0x109c3e2854f0aa6 0x8160ba87cf0802 0x1f04212c1831521 0x22b410284350c56) (w 0x5d42a687bb0f9e 0x24ac0bb88de82eb 0x283a102c7490f96 0x144459e442793d6)))) (q (q (q (w 0x154e28887c48a9f 0x2f822c6c51118e9 0x3464274865b0972 0xc2e3b5830b118e) (w 0x318a441c103198d 0x14bc33548df853a 0x16cc2c1492d8bfa 0x275e69f86648b07)) (q (w 0x10dc330841b0785 0xe442aa4a918a1a 0x13c29e8128953f 0xf2c02483aa8a7b) (w 0x198429b8b3d8786 0x1b1436e87130be6 0x14fa2f9ca910dca 0x2e262868b73886e))) (q (q (w 0xb243288d5f16c1 0x2e9e31f8875111a 0x27a53fc08114fd 0x5d42ac409f848e) (w 0x29442334bc18aba 0x23dc0584be181ca 0x2ff603c80410f7a 0x16e02f805b0929)) (q (w 0x28fc2d88a110f3d 0x19ec1084a119b22 0x2a5a614c511182f 0x3084118878911a2) (w 0x14440b7832d06a2 0xefc585812a952f 0x174c448856f0706 0x199c30c85eb0c26)))))) (q (q (q (q (q (w 0x1f2c3de88750cca 0x12bc1d54891886a 0x31cc1e3863f16c2 0x1ac434180dd0056) (w 0x4a469e80bf0dc6 0x1b7436383d90256 0x77464a40dd8dca 0x374033807d0f3e)) (q (w 0x224419888bb045a 0x10400587cb0f7a 0x22e43e846b18f12 0x1ac425f84bd0d8f) (w 0x1eec14e851102de 0x1ef43e58437152e 0x5bc64485431422 0x1634288890b0e52))) (q (q (w 0x45416146b188f2 0x20411d81fe8dc7 0x7fe3b586e30e9e 0x8ee26584d10d8d) (w 0xf1a363c29d14c1 0x11dc1bb84930732 0x284628288ba9123 0x1d22530c0f71b65)) (q (w 0x13de25d84f712ee 0x34624bbc4bb01e1 0x25dc3e2852709d6 0x77c6d244b38966) (w 0x124c162889111fa 0xe3443a83230f0a 0x1dac29185271a32 0x1f4423b84ff152a)))) (q (q (q (w 0x18ac3e784b30c62 0x25de14d879e9123 0x194c628c2350ae9 0x1a8425f88bb0bae) (w 0x5bc1978543110a 0x1f1443a8b6104ba 0x1f443e3863f1122 0x11dc318863506ee)) (q (w 0x1f2c3de84ff0966 0x12ce31587cf152a 0x22ec2eb8af50be5 0xcbc3508543097e) (w 0x18fc43a88850662 0x18d41bb87d10f8e 0x1f2c3de84770c62 0x18ac3e78a9508f2))) (q (q (w 0x1f422f9c16f0a22 0x14445b048858c62 0xa6c2df86110bd6 0x221466485d30f8a) (w 0x123c058879f0e52 0x18ac3e78a95071e 0x1f140ba84bb06ee 0x60c2388542871f)) (q (w 0x8ac3dd879f058e 0x98c14a829d0536 0xe40cb80b30176 0x2c41ca8729006a) (w 0xddc3b587cb0f7a 0x223466482390baa 0x304c3a440b38f8e 0xe3c05987d109f2))))) (q (q (q (q (w 0x1f1454a84bb02ea 0x17cc31587cf0966 0x5e45d340b38f8a 0x98e2888ad0832f) (w 0x1f1405984770976 0xb1e5d486628167 0x15842ea89e31176 0x1f2c3de86350f8e)) (q (w 0x2a5431887d10c7e 0x93a1c7c62b0f9e 0x17ac27386130532 0x174c1c7851716c2) (w 0xb9c17d87bb1992 0x18c43e8888d1472 0x270c3e4840f0e92 0x5d427784df1a32))) (q (q (w 0x1fea127c0b30976 0x6240b187bb1472 0x10d43948557031a 0xe641e383c300f2) (w 0x93c23b848d06ee 0x2a5405986310fa2 0x2ce259862b0f9e 0x1dac23b838d0f09)) (q (w 0x93e05984b30922 0x13ac3e2851109ed 0x65a059c0b3049e 0x35920cbc5430306) (w 0x18c43e8849109fe 0xb9e0c5803c849f 0xf21c7c2f30ff5 0x93c08280d30dd2)))) (q (q (q (w 0x13440cb44718166 0x1f140b78124891f 0x34c127810508e2 0x1ac4530424f8166) (w 0x11c631587cf0166 0x34c09281050921 0x11c43a481790166 0x41c03a8c168923)) (q (w 0x4ac022849109fe 0x11c43a48179024a 0x2cc06987cb0f7a 0x148c2938d1888e3) (w 0x4940828a048923 0x124405980d302ca 0x12ce12784710f8a 0x12cc3a48bf714c1))) (q (q (w 0x93c23887c50922 0x16343e240b38166 0x37ba127c0b3092e 0x1d240ef88fd030e) (w 0x19ec108849503fe 0x41c0338075052e 0x1eec3cf8105008a 0x2a5c56081250256)) (q (w 0x1ca4288816f0d62 0x10d421e8443086e 0x1f143e587bd049e 0x2cc24c87cf092e) (w 0x1d240c38a7e83ff 0xa6c08a874f0476 0x2a5c394879f0f76 0x242c4c58435086e))))))) (q (q (q (q (q (q (w 0x1ac42c682631912 0x1f2c3de851102de 0x8c41a8423b820a 0xa5e0c08bfe849f) (w 0x1f3c24b823b0f89 0x3e211dc0b30932 0x56c3a784350142 0x19c28886b10b1a)) (q (w 0x29e406080bd0e92 0x4a403684610f7a 0xa5c394816f0042 0x12643e784970f8a) (w 0x324a050c1ff0166 0x61c3dd8511065a 0x1ef43a48a790142 0x4a4036802108c2))) (q (q (w 0x7fc14b872902de 0x28605984970f8a 0x1b405080d51851 0x1ef40b780210252) (w 0x125c3e281ff0f96 0x125c2a940a18166 0x123c44240f98166 0x2cc24b87c50f96)) (q (w 0x23dc5aa40f981f2 0x47408d80f90216 0x1ef40ff823b0142 0x12643e78a9508c2) (w 0x42c06e40a18166 0x23c3a740dd8252 0x19c21980bb017a 0x1d2437280dd030e)))) (q (q (q (w 0x18c43e8848f097e 0xa7421a82630f12 0x163421b8a970f76 0x1ca43de87cb1912) (w 0x11e4358816f1216 0x1f3c54a80a109fe 0x2cc24c84970f8a 0x139c0b787c48143)) (q (w 0x134444240b382c6 0x2e2a07cc74901bb 0x15540c68729086a 0x125c29482251782) (w 0x153454a80a10fa6 0x28456687d283ff 0x21400688868477 0x2dc05d805314c2))) (q (q (w 0x61c04a829d11ae 0x151448584350e52 0x13fc0ff87c50166 0x2843e9852d13d6) (w 0x7fc3e280f90476 0xca468240b38976 0x60c35e8bf906a6 0x2b14523879e81f3)) (q (w 0x151421b86e101f2 0x12fc3de83ef09fe 0x60c4f586bd0f96 0x2843e985290f8a) (w 0x352a0ffc0b30f76 0x177c206423b8876 0x1f2411d87c71b7e 0x1ca404a80f903fe))))) (q (q (q (q (w 0x15144858435086e 0x18ac3e78a950d7a 0x1ef426884bf0e92 0x14b429784ff0f96) (w 0x2cc3dd818307de 0x1f4c4f585290f8a 0x7fe44284bb0142 0x7fc25d8497153d)) (q (w 0x24a44bb80b488e3 0x1661cc805900be 0x16402fc1170929 0x1f3c54a80b10e52) (w 0xeca02cc1ff0c56 0x2843e98495141e 0x32d2247c1ff07b6 0x2d4054826f0432))) (q (q (w 0x1e7c03380950536 0xa5c4c581290e52 0x2843e9848f020a 0x60c3b581ff07b6) (w 0x1eec1ef84710f8a 0x27c4302448f8166 0x60c2478435089e 0x1eec1ef84710f8a)) (q (w 0x18ac3e78a950166 0x6242ab448f83fe 0x134423887c48967 0xf7e44283df0e92) (w 0x1e7c14d805b0169 0x16447b806700fa 0x2ff43948095089e 0x2fdc24b87c50306)))) (q (q (q (w 0xf7c0a0848f0082 0x11843de86350f8e 0x18ac3e78a950f76 0x3e202cc0b303fe) (w 0x15845bd86bd0476 0x1f2c3de83af0f92 0x2a5405987bb0306 0x12fc266862b0f9e)) (q (w 0x2ca202dc1ff00be 0x1d3c047803f0376 0x19c0368a79017a 0x8409487290f3e) (w 0x41409282971316 0x60c0a0876b0f7a 0x288a02fc7bb0f8a 0x1d3c047803f0376))) (q (q (w 0x19c0368a79017a 0x262c09487290f3e 0x11843de8125052e 0x60c0a080a10fa6) (w 0xfe3b580b30f76 0x19ec07ccb770dc9 0xfc0ddc1070216 0x1eec0c187cb0f7a)) (q (w 0x12541cc8b410166 0x118423a847300be 0x2a5405980a10fa6 0x13340ff862b0f9e) (w 0xfe3e2805b097e 0x10bc054826f1a69 0x1e7c21a829b016a 0x1ca41cc89290786)))))) (q (q (q (q (q (w 0xe5401c80b1006a 0xfc23b848d06ee 0x2843e9805b14c2 0x1f3c54a87c500b2) (w 0x159425d81ff0c56 0xfe31887d10902 0x11c45fb842716ad 0x2843e9803f092e)) (q (w 0x1f1201fc1ff00b2 0x16601f874901ba 0x5143e88a3718a9 0x1eec01f874902ee) (w 0x7fc02c84970166 0x1b9201fc0a10fa6 0xfc238405b8866 0x1ef4656403f80b2))) (q (q (w 0x2b8c4778c8e80b3 0x101c1c9405f8ac2 0x38c66740398072 0x516208875a81bb) (w 0x7fe169823d04c1 0x77c2cc848b0589 0x25ac093423b8b72 0xb4e06f875284c3)) (q (w 0x33240f38cbf03f1 0xf7e2bd8b7e83f3 0x109e083810b1acd 0xd3c1a9812904f2) (w 0x41c656442f82da 0x203431887ec88e3 0x122e46c87e88903 0x180a247c07d17d1)))) (q (q (q (w 0xbcc4af44e7875e 0x26b43d444f789aa 0x26b441844f98f4e 0x130c25845539042) (w 0x129c47144b188ae 0x19943318257083e 0xfec3248a93069a 0xbb4446863f171e)) (q (w 0x137c27588aa8be7 0x94c1fa88ba89bf 0x2b741a9834f0cb2 0xb246ad460395aa) (w 0x19660c686848c23 0x19ea342c0df18bd 0x2272358c813130e 0x22343298d4507f6))) (q (q (w 0x18fc32a84a70c7e 0x1ba651a8875083e 0xe641bf89290ecd 0x17dc5258cef0b72) (w 0x18e43b5475b9b3e 0x224244ec7b31123 0x12ec2a8489185da 0x1e1c6d0837f08de)) (q (w 0x2e1c319862f0ed6 0x33ba47bc6310ef6 0x1e2a4bbc5ab0b4a 0xf2a3adc65d0eb6) (w 0x11642648433088a 0x34f46c7890f08de 0x1bbc3898aa3074a 0x2b8437283d90d8a))))) (q (q (q (q (w 0xdfc07f8af70ac2 0x27c631b876a93d7 0x240c4f84a4781ce 0x292e29488a493e3) (w 0x27c425d84c90f06 0x363c27b8725003a 0x540078019148e 0x25dc3ad89eb0f0e)) (q (w 0x1e6432e87750f1e 0x292400e44f791ee 0x58c0bb84970a52 0x224444e834f0f06) (w 0x6419184f70ef6 0x23dc3cc8015001e 0x1dec4488c6089ef 0x25dc27b877f0232))) (q (q (w 0x19743b788f70f32 0x151425f8c2c89ef 0x243a3adcc890a86 0x1a7433a8ca308b2) (w 0x1dd603680750d2a 0x11ba3c3cbf50f75 0x75c2c5478f97c2 0xd34119865283af)) (q (w 0xe0c1e1434d85e2 0x172437084150bb2 0x33241fa8af8913b 0x334c33d49eb954e) (w 0x117445d889d082a 0x2d84241847d08b6 0x1ad43578c830e1e 0x9745b0489d8d66)))) (q (q (q (w 0x36da523c87513e3 0x13d445244ed89da 0x72624b81c89493 0x25624a3c5ab128d) (w 0x171c30845a98b52 0x25662e48ac28c23 0x227a530c39b1af9 0x35c6bd489f86fe)) (q (w 0x4466e3811094f3 0x218253fc3f318e5 0x1f414f406580ca 0x218654d88bc853f) (w 0x23ba217c07d085d 0x39c2a848bd8b3e 0x180e54d86028aa3 0x215a02fc59f00bd))) (q (q (w 0x39c3e848ef8b4a 0x14542e98c189527 0xbb41bb84651a3e 0x441ba89d48a2b) (w 0x2a16542801b002e 0x2fca54bc5a710ad 0xbc413e4a9b89c6 0xce427b88ca84fb)) (q (w 0x2b0e5998a8c953f 0x112c54285ab1531 0x17dc6c2823f088e 0x8fe10d865d0b3a) (w 0x112c1c980350411 0x178468881bd0c2e 0x8fc43c8d9b051e 0x18dc6c840358b3a)))))))) (q (q (q (q (q (q (q (w 0x1ce40b8835305da 0x9c414c829b0fc2 0x215c687844b096e 0x3652104c8791b36) (w 0x1962fb823b00ca 0x149403285a50411 0x11e45948a9f0a56 0xd432e8977135a)) (q (w 0x1d6201ac4610232 0x66431240658b4a 0x11e439d41998df6 0x8ee28e88a88413) (w 0x1e7a11fc5b10f6d 0xa4225bc5b10c6e 0x11544d6823f0b3a 0x8246cb82090232))) (q (q (w 0x8ea104c0350232 0x365452089b103c2 0x167422a89ad0412 0x32820f0c0350232) (w 0x130c5ef81990192 0x11544678469076e 0x66608c85ab1092 0x1c6c1ec851313ad)) (q (w 0x82469e81988413 0x2bec2d588470ff2 0x290431f884908aa 0x15ec08c89b1135a) (w 0x2f245ef4209806a 0x4646ca82090746 0x8ee22a8c668413 0x662148cc3d0f61)))) (q (q (q (w 0x2bec31f88cf06d6 0x30f425b419988aa 0x11e4148819901ce 0x4642d8857b0b3a) (w 0x72c11d820903c2 0x4642ce84790b62 0x8fa0ccc1e1006a 0x4642ce8479187a)) (q (w 0x6664d6819903c2 0x1e2c6a98a2b0fc1 0x18dc6c88cb30eb2 0x35cc4d688ef1b36) (w 0x66408c85a5006a 0x20dc3c98838806b 0x190425386548333 0x7864d688188397))) (q (q (w 0x10f440f42099052 0x2642f3840c8477 0x8fe11785708133 0x4e00680130109) (w 0x1f9c3ec80350fb5 0xede19c84208523 0x2fda206c2f9111d 0x5ec5f845138a52)) (q (w 0x1906318881a82f7 0xadc42c46fb935a 0x2924463852905b6 0x1f8239dc9ad1056) (w 0x292239dc73b14da 0x20ac39d8d0f0a4e 0x148c524473b935a 0x19044d6882b0e76))))) (q (q (q (q (w 0x1cee0b887fa8c83 0x28ea37dc6fb1055 0x1cec3f0478b8a4e 0x216446382db062e) (w 0x1bec32087390a52 0x343a39dc4f51b96 0x13d43b8873b0f16 0x39c6c7473b8df6)) (q (w 0x206c31987c9103f 0x1ce439d86fb092e 0xbc3f046418c82 0x106455e46418c82) (w 0x116c1be86e08e77 0x275c23f878d0e32 0x104c5b0436b86d6 0x18bc6cd437d882a))) (q (q (w 0x1d443188760882b 0x1edc31887a69093 0x96412e858a911f 0xf2412283c684b3) (w 0x1564200855c848b 0x29442198bdc9153 0x115c22c8ae10dca 0x312409d883292ef)) (q (w 0x26c63db862b1046 0x26c442b813b0b75 0x4ec3db49b18f6e 0x217c2d081229477) (w 0x18ac4118629109a 0x354451d88330f6e 0x20ca091c7b71362 0x1edc091813b021a)))) (q (q (q (w 0x26c62d78cd08247 0x7f251dc10d1891 0x7f622a88af01ce 0x21340918bd5115d) (w 0x48c31588228247 0x77c24441238c52 0x48c01a8866915f 0x233c1e0812a94db)) (q (w 0x2c2a1e0c8670232 0x150c0278411097a 0x11f4644854510ee 0x210422a880d10be) (w 0x2f7a23ec0e514da 0x4640848129077a 0x11f42838501041a 0x203442f83c101ca))) (q (q (w 0x219c536884108aa 0x7f4536884102de 0x83628786e083fb 0x11a422b84591941) (w 0x143c37243bd88de 0x11f6498884c8783 0x2942280c59f15e9 0xdfc237890f07f6)) (q (w 0x29b6557856e919f 0x12845ea862d0f85 0x134c55d4a8588c2 0x12ec44f4a998986) (w 0x159415c8a4d0346 0x9c413818b061e 0x34c2d7856503d2 0x3843a980e70f86)))))) (q (q (q (q (q (w 0x13c69e4a4d8fb6 0x2aec0bf8d830252 0x2bdc3b6841107b2 0xdfc2d7848f01fe) (w 0x1fc4316883100fa 0x2f543e18027105a 0x2f543e18b270aca 0x20cc5ea8088957b)) (q (w 0x62c4fc876c8113 0x11bc25d84d50ea6 0x9c413808906fe 0x2a145ea87c30aca) (w 0x2932044cabd0fb6 0x2c0a044c089157a 0x104c3de87cb00b2 0x1f43688343042a))) (q (q (w 0x12541cc848f0056 0x150c27f8ac1017e 0x1f04082803f152a 0x1f0431581830f9e) (w 0x49426e812a80b3 0x92c20585e8842b 0x175c67481e68497 0x1f4c0788acc8817)) (q (w 0xf22059c0b30142 0x1c54362843312fa 0x2f02078c5f50e26 0xff226ec03d0fee) (w 0x2a2c3f243fd9516 0x132401f87c08e2b 0x25f60b58a8a8fef 0x37224fcc6e51576)))) (q (q (q (w 0x287426e8a4d820a 0x137605084970fa6 0x11da50ec10d0905 0x16843e4438d871a) (w 0x15431487c713c2 0x11e43e5862b0f82 0xa2e14a828a80ab 0x18ec2a68c870f75)) (q (w 0x15602a879f00fa 0x1f0a48ec1631239 0x28e209dc0550276 0xb3c1a787290892) (w 0x1543e1849b115a 0x18ec2a687bb02da 0x18ec2a687bb065a 0x4ec3cf82130fa6))) (q (q (w 0x22ea02ac0550f86 0x1fdc456413b8a1e 0x1f12224c0550f8a 0x15343dd805511c2) (w 0x1fde3e984490c76 0x375c4f0ca8b0d5d 0x226c18087c09473 0x1ef43e58c0d0f3e)) (q (w 0x1eec45680550f8a 0x2efa44dc63b0a9a 0x1f4c2db867d0bd6 0x1f1445687c30762) (w 0x19f61d887f700aa 0xfaa180c3010f3d 0x16842b085a91682 0x2d0c5b783d90d3e))))) (q (q (q (q (w 0x16842b087bd0f96 0x1eec4568183178a 0x1543e2863b0a9a 0x2a1628385428fef) (w 0x285c55ec4330251 0x2a141ec86e50212 0x2f143fb837b0706 0x1f140c187bd0f96)) (q (w 0x18ec2a687bb00aa 0x285c5b586828213 0x18ec2a687bb0306 0x1ef43e584cd07b2) (w 0x1543e28109097e 0x29842d08b41115a 0x1543e2880f021a 0xd62084c67d0f92))) (q (q (w 0x1ca418085c10536 0x250c21284350886 0x1f0c24c84490f82 0x226c3de87cb0212) (w 0x15343dd80550f8a 0x1f243e388ad0c76 0x337a02ac6290cfa 0x42638783d90bb2)) (q (w 0xc06370871913ad 0x18fc66486110ca9 0xdee2d883d686b3 0x5743e8873b1439) (w 0x77c42944498a32 0x238a24cc15d0fa2 0x291c1b583591a82 0x32045048c711ba6)))) (q (q (q (w 0x1ef43e5810d0a3a 0xd0c2d8807d0c7e 0x5743e8879f0af6 0x12645d080550f9e) (w 0x29120aec7d30892 0x45c617436b8b72 0xa643718ca70e9e 0x2332224c5b903be)) (q (w 0x1f1430c856f14d6 0x198c51f894305b6 0x28d43e882b70a9e 0x1543e78565065a) (w 0x1f041b585eb0bf2 0xdae22487bb0142 0x17ac3178d010fa1 0x1eec1b587c71932))) (q (q (w 0x1f4c0ae87c30892 0x384564835886d7 0x55c43283311516 0x1f2c5b0832d0a3e) (w 0x1e7c05087c10f7a 0x112631787c686b3 0x11243e883591469 0x1f4c0ae87c30bd6)) (q (w 0xdf4084435986d6 0x18bc0db87d10d3e 0xf1c11783790702 0xe640f981f506f6) (w 0x16cc2ca859303a2 0x1f1c1ac84b700fa 0x2843e087bd0f96 0x1f3c3e9815d0f86))))))) (q (q (q (q (w 0x6de02a836b0f3e 0x7d429d80af0889 0xeac02780510252 0x1c6436e86ed13ae) (w 0x104437086e50d82 0x1f43b68af71252 0x16b43b2863f06fe 0x1f042bd87bd0f96)) (q (w 0x1543e787c30142 0xeac29e88f2815f 0x1b9438686dd1622 0x40c2088a670dc2) (w 0x1914253894a86b3 0x1bf441e817a8893 0x5ee22486e11576 0x5ec5588b3b155d))) (q (q (w 0x1f1401787bb16ca 0x24a4208810306b2 0x1f444a189d300fa 0x6dc2b285ad015e) (w 0x2843e0836b0f3e 0x1ef43e5815d0f86 0x1543e787d30af6 0x2d842f587f2815f)) (q (w 0x5ee228855682bb 0x1e1a0dbc37d1575 0x290c08280671406 0xd660578c2f03be) (w 0x1d43ba861f07d5 0x2ba1b5c12b121e 0x1644c544499146 0x1f1405987bb0306)))) (w 0x1e7c03e846109ba 0xb3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,1805979735667294212),(8,119860593524869),(9,11275493513),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,2147663877),(19,1026920227353051177),(23,16980385985),(26,123703179010133),(27,2150098844208105591415719610859524),(28,14228693133),(29,139649050722388),(30,1013428677710028960),(31,968391029953372212),(33,139103723774005),(37,127557308907629),(42,16711581748),(43,1121521665768611924),(44,968391029953986612),(45,32039854985043497655091209),(46,13825794191),(47,164714279950016639465063052577125869699076),(48,17114341511),(50,1035913684323213340),(52,4362567728),(55,468400752277372935),(56,1148557006153949346),(61,468410098126192657),(67,92368640671764),(68,963825851366547497),(69,563005483926134801),(70,207993875794555024665588318212),(76,8117504253867792375965),(77,139102583685172),(78,16979878008),(79,918838238302544004),(80,968391029953650740),(87,139653480349748),(88,57181114761233),(89,7933059324530689581108),(97,66523675041828),(98,53332622827552),(101,57179973910569),(102,6936696433976968110220),(103,465521675725580317569332691084),(109,50583239565331),(110,1769950940997263366),(120,20937592543553154054227870507455594514),(121,139652271947900),(124,119687567288490561699856416),(127,563007134804648013),(129,468429892288651341),(132,8275532635339926829490472726577196),(136,218259367059460),(137,2515281262251981731506388558430236),(140,66527433515093),(144,468418346275315733),(145,138555177050236),(153,999920078253432979),(154,1013416030306050068),(155,140202833830081),(156,486445941273698389),(157,2150175607070007400802309141545004),(158,9150287688078209581064),(162,468430991934496847),(166,59927746158624),(174,70126147159856875731656798),(186,121510062096436),(189,8302034753247350358161),(194,436884902143926289),(202,15089819494550180372486),(203,38388006936217796809031732),(204,69521647351997886754103337),(205,544992186539229222),(206,544996034964398118),(211,631425892895669293448812560541),(214,563003286044188704),(217,10773132750418941878276),(218,10773348923201055662084),(219,2576175536713659888928352843087888),(221,262472608100382516161531797508),(224,5111711971772587458231506138464396),(226,69277353599062),(227,810742502202318980),(228,1013430327111753878),(229,68725852823612),(230,309516142871230884815804071958),(231,262474421489161483201370275844),(235,727941992397229680522189668358),(236,88859885123832280323784710),(240,1139536064278200407),(241,876630),(243,69827377856572),(245,71335183515811416527331450),(248,468410098394669092),(252,11602063189908546805304409601287606006724616896556),(253,572025878662881333),(254,138546787311701),(255,105016045478050),(258,445705565644285627918436540468),(260,1139536064413335652),(262,122407650382626227061620802),(263,37480722217145821701881905),(264,980486898419940586668159139869),(265,140204444491991),(266,15089828501748629897236),(267,307041168638452088749129302044),(271,68726725271643),(273,1135012671898681519),(274,1013431976379195590),(276,46733808074805),(277,102266259734690),(285,53332018831392),(287,3984965149814423953453),(288,794711),(289,574473699764948415595441807412),(290,97926828761958441661038596),(293,138554371768461),(295,292768064733552672),(298,118761685434439),(300,468430990793498671),(303,1035925232349929606),(304,92368640589844),(305,8523620444),(306,122601385639958),(308,9372008966515297362096),(310,29140346839060),(311,16040190086),(314,14610298719827592028177),(315,4362461201),(317,68723436593188),(318,68723839180817),(323,869283799263060113),(325,102266460979345),(328,9150598488138068787264),(331,6509740049),(335,3837386691975114670089),(338,1008898681883779112),(347,8523358268),(355,38387896273771601955930159),(357,68726725025851),(358,544758907138607916221928480809),(359,35738288988177),(361,963856087936049173),(362,116557896908809),(364,2751643665),(367,262463238002875734110222065670),(371,8302007727800557510813),(375,14905446626656480772125),(378,468429890140667909),(382,106114416132246),(384,2576168109073645555594934409068610),(387,9335034403677772824780),(388,851279847053607069),(389,76472749372834513304133684),(394,139102986444973),(398,1148557005885292701),(399,544992186538844167),(400,1135011022027219100),(421,454899300049461268),(422,563017027993190445),(426,6678284371163511267413),(427,1035947775090065607),(428,127005673988148),(429,631425591549527504239321170065),(432,8301904132362663641245),(436,80273342496835),(437,2109620688359892092177103611756564),(441,887298196832829572),(442,896305396087570564),(445,66525822763049),(446,69827377635407),(452,11953940565911115702276),(454,8117540287063461625989),(455,572025876515127325),(456,1013429776953016372),(457,116561924366468),(458,125358017388676),(459,125358554259588),(468,495453140528324615),(469,12027736550504854511622),(472,17114800359),(473,126457663250566),(474,4362240008),(475,140200686092457),(478,3911124121526621863942),(480,119687567288493311418531906),(482,20605184107795874617124120365495451668),(487,436900846203305999),(490,12839492374438441771036),(491,57179973926953),(492,15053020595190753755202),(494,923326993851793540),(495,311992023466418580665611681858),(496,4686036011203013910615),(497,932334193106534532),(499,53332018634760),(500,986377388634980484),(501,722988418740655753939327975428),(502,119860593524899),(510,262468980437430407245248929824),(511,125358352932996),(513,130857454641328),(517,4686036001857030864941),(518,68723033915421),(522,139103656943721),(523,9150598491985956544632),(526,38387453479846891496267846),(528,106115624304809),(529,10810269458237556883522),(530,563003285440168001),(531,32038969482774016138862596),(532,1144045712428376238),(533,563003285440143392),(535,3911007016939986165764),(536,6510313489),(537,218257487446025),(541,563007134804353069),(543,468429890140889129),(544,563003284902903825),(548,127006345166900),(559,4612176961917619044372),(568,218257487486980),(573,563017030409134125),(574,9298185902040550121492),(576,8322187331),(578,1476534280),(580,127558852747430),(581,1135012667737473111),(583,66525151658025),(584,8302039254097393516596),(598,14757823148216879308818),(599,4501505510174121058354),(600,563001636575420442),(601,68010268698602297355378833),(602,631420754960859373380628570164),(603,1031416681765609524),(604,999920078253678749),(615,53331481591837),(619,1144039658134085701),(620,2150173130585465956269840052797468),(621,118478567708927282362253318),(623,8302030245798761267240),(627,127558852731015),(630,1139534415615606868),(635,1148523470914871417),(636,1139528367697362984),(637,9335047910077265846336),(640,544994935452770372),(649,1148541614534877319),(650,574473393843658247406673633301),(664,1144006670167842856),(665,1144037465621504206),(668,140202632405191),(672,257522661627212913174414745632),(676,2751701012),(679,69826371133505),(680,76472675126447619791421493),(681,1139547059529613432),(689,15053034108739421585474),(691,32040297616812779986280454),(693,3726688205987186515988),(699,495453140528382039),(705,127008962699471),(707,10804690952),(710,8523620432),(711,9408803342481270005824),(712,68723839205405),(724,56630687858729),(733,1121523315170943127),(738,163422896224259110650398244873),(741,66527634972742),(742,572025876515299360),(743,3837161480654375944197),(744,68726724976693),(748,1639370194458083372),(749,1639378441399271468),(756,1135037413527748780),(761,38388006918186353922916405),(762,1648386740299874350),(765,1044962121103048879),(768,1148545463832207567),(769,2535529008627506978150144409042976),(770,8191322699826899189768),(771,32039854985043497655132164),(772,139101106503744),(773,5839003689),(774,454896551270432809),(800,1139537164662710374),(801,12953419926),(806,563017579627978772),(811,105561505751093),(812,8302007728900203356305),(815,257511175171498902040569094152),(826,1751936540138848260),(827,46732801212424),(828,1769950938648330244),(829,1787965337157812228),(831,1751958533056086060),(832,1823994134176776196),(833,1842008532686258180),(834,29139004432392),(835,68725584339004),(836,3318031),(837,108312969494662),(838,3252501),(839,37782769240639187515318308),(840,32038674249289998237229062),(841,3318043),(843,3219749),(844,3252517),(845,292763115253374996),(847,3350821),(848,572024229395554336),(850,3252519),(851,414377898989232148),(852,3350823),(853,1769972931565568044),(854,1787960941393371154),(855,1783483730447679532),(856,119989097627480888594112530),(857,1819512527466643500),(858,1842030525603495980),(859,32038674262801896899411984),(861,4501446957881608257557),(862,68723839295520),(863,3350833),(864,14352044320389790793794),(865,468396903785209861),(866,14499618272979467206722),(867,1071986468787331217),(868,563005482315620381),(870,468400752277233669),(871,3726535066004918345748),(872,468427692728123400),(874,3252549),(875,3318085),(878,3252551),(880,14942340130748496445506),(881,14429765779),(882,14610298737421724516418),(883,4575283464424686755886),(884,314474552821518694062750154812),(885,3318097),(889,3318109),(890,17614380552460606341468262458105921544),(891,127008090284167),(892,80273342496875),(893,139103657705574),(895,756685010740740136),(896,1026900988382969956),(898,954843394345042004),(900,864771401797632064),(904,1134987379439861884),(906,262468980437430415491586138144),(907,1143994578694602878),(910,963850593599782998),(911,1035908187637710950),(912,1008886589873487968),(914,657604719426961424),(918,2109623158496576760461501847879684),(919,54429382639636),(925,69827377619015),(929,53332018536477),(930,118210453405843),(941,2535563673064706714421764238442528),(942,2150158270771006118239077111218180),(946,68726255427661),(948,9408974512256620175567),(950,55531042111529),(952,1139534415481471191),(953,76469022657601430123618345),(954,1319610221861552137),(955,3837377668281373466660),(956,66498890031614532596768916),(958,53332622876701),(960,68725181653069),(962,968382232652865668),(964,8523595835),(965,1013430876934693071),(966,38387158331941711203450884),(967,32039928803546090068017158),(968,3837377668281373466665),(969,463926291520200745),(971,4612122914324513988628),(973,14942159954874275610630),(978,1134992872366907445),(985,563003284097843253),(991,563017029805056045),(998,12684615745),(1003,2150098844208105591415721020260358),(1010,1783483730917580844),(1015,1117012568181407864),(1021,69823350931488),(1023,292763116058705949),(1024,77077507502626044578029774),(1025,14647106646730057334788),(1026,69823350874141),(1027,1026879545892315177),(1029,1116972980930379896),(1031,1035926876180766772),(1033,22542136090629),(1039,46733606690833),(1047,572024229798355023),(1060,85770229153820),(1070,20771398479259925572409339057071931438),(1072,14610384306913283522592),(1074,6375858196),(1078,56631157776466),(1079,46732801212438),(1080,99517413433477),(1081,382843356084346909),(1082,69827377741886),(1083,51682885672982),(1084,126455112474729),(1085,1148524020670759074),(1086,4362256401),(1087,6510272582),(1088,46733271195701),(1089,38387232150448702736736333),(1090,117110068969524),(1091,66498963579883003948712076),(1092,51682885394454),(1093,37782953708079374922121269),(1094,69827377725500),(1095,92367298920488),(1096,959356339216719933),(1097,14315123807345938309124),(1098,999917878961684551),(1099,67706487289283557104033844),(1100,495453140528439366),(1102,1416267479403036674224540755152299273803382828),(1103,468429892758446116),(1104,1116998268757925908),(1105,17114652862),(1106,1013431976714281105),(1107,8486529217774857560160),(1108,1013431976446238880),(1109,981897982156013608),(1111,127558852747433),(1112,139103590645948),(1113,139104864895060),(1114,16979525716),(1115,562985690569449504),(1116,16979230772),(1117,262470492037476332793191841836),(1118,4464575992131244785671),(1119,55531847458845),(1120,32989308690452),(1121,7084401004151520624668),(1122,139102986543292),(1123,139101979771037),(1124,68009752068149049088393352),(1125,140200551743650),(1127,269902968825057839341090422788),(1128,69825498669118),(1129,9335065933273479381197),(1130,46733808001044),(1131,140200685936800),(1132,8523538497),(1133,1335446),(1134,572025878662783005),(1135,869299194304897169),(1136,69825498677313),(1137,274854729019115366590001463342),(1138,69823350833184),(1139,69825498456112),(1140,4021858607171692167176),(1141,2150190453584585897409895756611588),(1142,69827377741889),(1143,1135033558257049705),(1144,8560329672983143260247),(1145,55531511914578),(1146,4464575992129231691817),(1147,16979878009),(1148,3984965149814021595204),(1149,3837377660034230853670),(1150,126457663250599),(1151,436895897461628957),(1152,90713266470932),(1153,563000536660975669),(1154,572025878327337013),(1155,454900949316952105),(1156,106113745027229),(1157,6510329873),(1158,69825498185745),(1159,55531042127892),(1160,1026926273861558336),(1161,414377898519330836),(1162,562985691106377760),(1163,9298230997419579539660),(1164,136904768749782),(1165,1071984268556165296),(1166,10805239816),(1167,70126147029208501911461908),(1168,10133700616),(1169,15089819494550985646086),(1170,55528894308390),(1171,7822176147521222909990),(1173,98966516178965),(1174,17114521807),(1175,12886081569),(1176,55531511914516),(1177,106115489833105),(1178,8412580039323250327572),(1179,1035934029919518888),(1180,6509895700),(1181,55531041947701),(1182,69827377504309),(1183,454892702778163205),(1184,631419546145666184945985667229),(1185,1026919676791791668),(1186,69825498677280),(1187,544991085953859592),(1188,14905203422929881440260),(1190,563017029805252677),(1191,3837377684776531107872),(1192,105011884277870),(1193,58035080926042198874169384),(1194,563009333223923732),(1195,4612172464368527114300),(1196,4095636594410358423596),(1197,869298644079460514),(1198,56631627538470),(1199,563000536660934676),(1200,563000536661000252),(1201,9194176532),(1202,382843355278901268),(1203,46732801359908),(1204,71333560125763489279221905),(1205,11275468809),(1206,69825297104947),(1207,117661570228358),(1208,5839003668),(1209,13355458647),(1210,1148538315932352583),(1211,17614380569794185001388762192549527556),(1212,53332153114677),(1213,17114710209),(1214,1787975785739788305),(1215,109414158876807),(1216,468430988847120391),(1217,122602056810528),(1218,170158797841034064484128716721079984373764),(1219,47831507533831),(1220,17114652865),(1221,2751725590),(1222,7896071221203576725568),(1223,1071984270166900942),(1224,62870636653085369849487502),(1225,68725651243059),(1226,563000534983155732),(1227,29139205799955),(1228,139103254085719),(1229,454896551270359060),(1230,69827377766462),(1231,69827377766465),(1232,69825297096763),(1233,1040437078246555688),(1234,382841706011574301),(1235,562985691106394148),(1236,53332488675393),(1237,1139538262832316561),(1238,16979255381),(1239,6510313559),(1240,454892702644117512),(1241,9408956494009484279928),(1242,562997787881807901),(1243,8523669591),(1244,117660496216227),(1245,68725987065885),(1246,4058752127208035762198),(1247,12953444512),(1248,562996688168656916),(1249,1040455223477985487),(1250,68725584339012),(1251,1013430327178879174),(1252,468429892288282644),(1253,1117010915222388856),(1254,68010194790013415992754316),(1255,140202833797310),(1256,140202833797313),(1258,140203236565190),(1260,869298643609600157),(1261,106115489874080),(1262,8412580035474758303764),(1263,58337681351883070110957725),(1264,262468980437398880948345708576),(1265,314470321470415540720478142508),(1266,468430992404308006),(1267,17114341551),(1268,16711999704),(1269,572025879132741702),(1270,869291495978696861),(1271,106115020112032),(1272,572025878461538351),(1273,1013428677844263072),(1274,1013428677172789405),(1275,8302021240249377882269),(1276,2150173129678587110607332194140201),(1277,105011884302430),(1278,1144052858179518559),(1279,56631157776406),(1280,2150158270771006118245676999884844),(1281,17114341542),(1282,1013431976379195542),(1283,69827377872919),(1284,69827377684542),(1285,56630687973398),(1286,1067410293070250052),(1287,17114652894),(1288,2150175607069564678944540112306220),(1289,15503376519),(1290,1135032458745126981),(1291,6912925715),(1292,17114316975),(1293,8302030241949530955840),(1294,6308945990),(1295,11141300287),(1296,91267988701235),(1297,140199276593302),(1298,8301827554674377588872),(1299,5838905373),(1300,1026937271394050132),(1301,69827377684545),(1302,17114341526),(1303,139101174251680),(1304,1139516821281816738),(1305,1044962118283944007),(1306,69827377872958),(1307,17114579007),(1308,2576128488644199574254043720392736),(1309,6912925781),(1310,1148541614803321039),(1312,1135032458745421929),(1315,69827377741871),(1316,1139534415682314385),(1317,9408852908468738433169),(1318,10805764104),(1319,98965710602273),(1320,32039670540121858879045636),(1321,55531511914525),(1322,1076417492459208791),(1323,56826191711672146827321412),(1324,382843355748802580),(1325,64079746868077093224218708),(1326,29139809861637),(1327,53332488708128),(1328,53332153065494),(1329,127558852722851),(1330,17114603727),(1331,53332421550148),(1332,572010485097168925),(1333,9335065932723052249140),(1334,20605143555358485742725729717542469676),(1335,53332421550112),(1336,57177826205732),(1337,5704515603),(1338,77078171589914098054824056),(1339,307041168527758110209454997532),(1340,3557064723),(1341,1176501089039917271056484411686916),(1342,981897982156210240),(1343,2515281262251981731508037960089628),(1344,51133398310982),(1345,495453140528414807),(1347,140203705860160),(1348,1787965338097434628),(1349,1787975785739788320),(1350,1148545463832150192),(1351,1144032512986611838),(1352,4686022491057880162372),(1353,1135006070466060309),(1354,959365684797448244),(1355,9298194909241751183401),(1356,2535563672762438451610998977085456),(1357,8302034752697057943709),(1358,68725651243067),(1359,140200551743609),(1360,69827176046639),(1361,906210194384796718875747663942),(1362,69825296998447),(1363,57180846399558),(1364,54432000286740),(1365,12147720276),(1366,572025876515348512),(1367,37480722203628425615786028),(1368,486445941139406933),(1369,53329065574417),(1370,20251647521559262446026768),(1371,32038895664264827462058000),(1372,3984965149810598518789),(1373,262472305868950137102397882384),(1374,1787965338097467410),(1375,2211045119104011747347490360803356),(1376,2751725588),(1377,9408884439712974512290),(1378,14905446628855839596585),(1379,2150158270771006118245676999983148),(1380,119688268305299409180672066),(1381,69825297129531),(1382,17114579137),(1383,1135025313731870844),(1385,6308945939),(1386,563000535318634528),(1387,37782953708079925550268453),(1388,1035926878865252404),(1389,725148265993715797),(1390,68725651284027),(1391,468430992672219143),(1392,468430992672677956),(1393,468430992873758767),(1394,46731995906053),(1395,486445391383175204),(1396,262473817100029646078455365636),(1397,468430992672809039),(1398,17614360203194986091019809019274780693),(1399,869298644079050780),(1400,292758717542432797),(1401,1639378441399312433),(1402,486445941273698372),(1403,68726255476821),(1406,515045322516465976012119834758),(1407,1035907085978312785),(1408,743153319124181060),(1410,140200686092464),(1411,37480722217145821701881900),(1412,4021858637960634998792),(1414,140203236507838),(1415,1144030860094988372),(1417,17114341399),(1418,269902968788186869195566759980),(1419,1148557006959034525),(1420,1144020420103487504),(1421,2150170653798176453410861072367660),(1422,69826370846779),(1423,123314344747337198137344066),(1424,269902968788186869195566759997),(1425,571992890025566240),(1426,15571148975),(1428,140202632118434),(1429,17114341471),(1430,1148524014361870368),(1431,981902380337037398),(1432,103908211408928),(1433,1148544911525945506),(1434,14647097636781151133702),(1435,9150584978438899138680),(1436,50583239294995),(1438,98531291680774055686422596),(1439,1148539963723579554),(1440,57181383213061),(1441,53332488609824),(1442,2150190453584401461496005454520324),(1443,122408425186410819356295234),(1444,554003234286264358),(1445,123153624596532),(1446,52231030439944),(1447,563003286044024861),(1448,106115355779234),(1449,2251609936497483573855380341899308),(1452,69825901322327),(1453,959366236432547868),(1454,106115489857681),(1455,126456589303976),(1456,69827377872990),(1457,32947139744644019507281964),(1458,3837377666631099293704),(1459,436893149622231072),(1460,15089670863666976956420),(1461,5838733319),(1462,3837386693622905561120),(1464,563007134804754509),(1465,53332622934095),(1466,981901280825409620),(1467,6510207008),(1468,10404369013426366930965),(1470,1148544913942167758),(1472,2150158273189152981948456065581074),(1473,6979977283),(1474,6678284371163511226453),(1475,139099160354837),(1476,69825498677327),(1478,55531511914501),(1479,563017030878896181),(1480,436900846606229533),(1481,122607224676495),(1482,722987208486467894123423760388),(1483,69827377766429),(1484,139102986404013),(1485,119687567256963715040862274),(1486,8486475169636761649286),(1487,495453140528414799),(1489,9334921799940239065116),(1490,131400163369054),(1491,314474552821482679559315161116),(1492,468430992672546863),(1493,53332153073729),(1494,130857722839121),(1495,6509895702),(1496,140202296926398),(1497,140202296926401),(1498,37480722203628425615786021),(1499,262471701406067351385574752260),(1500,468430992672366599),(1501,468429893161099300),(1502,106115624304815),(1503,572025879535558743),(1505,53332488618063),(1506,436899747497435168),(1507,563003285842878496),(1509,50583239761940),(1510,12952707139),(1511,5704802357),(1512,69827377520690),(1513,68725986992195),(1514,55531041890345),(1515,53329870954518),(1516,140202632265903),(1517,1013431976714305681),(1519,47834460635158),(1521,69825498636355),(1522,5839020054),(1523,140202833731774),(1525,8120721449),(1526,1139540462862344349),(1527,1148541614467752086),(1529,8302034753246813757597),(1532,53330676531248),(1533,8560050449808729710601),(1536,1148541614467629206),(1537,1148545463832068262),(1538,572025876313808919),(1539,9408852908468806017232),(1540,1139534415481462938),(1541,6979870728),(1542,16711876777),(1543,62871706577752443885592712),(1544,7563957791726800871560),(1545,69825498677277),(1546,88859885128367218314510342),(1548,1062977070777794597),(1549,1117020816129425449),(1550,8486502191785355886726),(1551,1148543264204030016),(1552,53330676531260),(1553,1044961020786090148),(1554,8302034749398522790045),(1555,1139538264443093156),(1557,140200685912214),(1559,15503532182),(1560,140203706294487),(1561,563003285440069692),(1562,8302021240249378316448),(1563,140203705860258),(1564,3557007382),(1565,6308946002),(1567,238718270792957957),(1568,563000534513369133),(1569,69825498636373),(1570,563003286044188737),(1571,3136216737647807332357),(1573,563003285574426644),(1574,1013431975707672733),(1575,12953444521),(1576,3984965149812410785837),(1577,35738289143837),(1579,10804862996),(1581,35736074240020),(1582,68723839320093),(1583,15944260919304),(1584,12818325564),(1586,91263827615773),(1588,270245116848013317),(1589,76472675126447617643716628),(1591,1335319),(1592,8523726935),(1594,6510329936),(1595,114905475432480),(1596,53330676514864),(1597,136904768757975),(1598,563017030140862524),(1599,55531511914549),(1600,745559),(1602,544991085618315332),(1603,5839003656),(1604,53332622811168),(1605,17046528094),(1606,454910295165706260),(1607,262463237744553761983627837444),(1611,136349106503689),(1613,1134986279256858705),(1615,1008926177124515936),(1616,32039855016569794759639046),(1617,1824004582758588422),(1618,454892702778335252),(1620,46732801286166),(1621,116558701961237),(1623,1556643),(1624,110621398427152135985020977),(1625,68725181423645),(1627,5839167517),(1628,8523538514),(1629,52231030341649),(1630,2150158270771006118241827769647143),(1632,3837242549296160636935),(1633,46732801130504),(1634,1013430876934512785),(1636,69827377856604),(1637,238715522013962260),(1638,140203236565158),(1642,1342316552),(1643,123616465476733269268643844),(1644,2576175541549621358745259415650348),(1646,110016861721360227189096492),(1648,4612140932571314167849),(1649,47834460594229),(1650,8523358256),(1651,4362584112),(1653,9187491977934352736390),(1654,3394583752918373408805),(1656,1139540463197847709),(1657,32038895664264827327799312),(1658,1639370194458083389),(1659,3800484196078147936288),(1660,563003285440045109),(1661,69827377356839),(1662,56631157776469),(1663,1753251),(1665,1035949974583173326),(1667,463926292661051433),(1669,68726724984883),(1672,125907236135081),(1673,57180980633668),(1674,5838708756),(1675,140200685994144),(1676,981897982156111924),(1677,869298093518241952),(1678,88859885128367218314510359),(1679,563009333223759925),(1680,980486293956976729561779175490),(1681,67623992074276),(1682,14905446628856040955950),(1683,468430992873914404),(1684,6198808639032118452264),(1685,1008905279020638229),(1686,106115691282594),(1688,77078356129417375983075356),(1689,9371648620262064889941),(1691,9999933505),(1692,9372080965826292457557),(1693,1071986469055627433),(1694,1842018981268070406),(1697,490925348289396781),(1699,1013431976714690720),(1700,2576121063724932449364843182899244),(1702,109412279795844),(1703,486445941139456085),(1705,123708011462813),(1706,1116978477548609557),(1707,1013416030373167261),(1708,2535563671855448907461402672087084),(1710,68725986926624),(1712,869298644079419554),(1713,1008892084881104917),(1714,82471895933022),(1716,869298093988085922),(1719,468427692258238472),(1720,1148557009107083426),(1722,1035933475532513344),(1723,106114416165026),(1724,139104864895028),(1727,76471494534826903252738116),(1728,136900472766504),(1729,35736879530001),(1730,140203236532443),(1732,122608030015634),(1733,1148538315932745878),(1734,2147647505),(1735,4362240017),(1736,1035926878462746676),(1737,756690505009790997),(1738,125355600846953),(1740,9371981942711529709673),(1741,126459139006569),(1742,8412372896833290051689),(1743,127558852305022),(1744,125355265302633),(1747,2150185501824687082370019671310342),(1750,122105418783588687511167017),(1752,727940178934488086356751859717),(1754,66498779238544706290983045),(1756,2515276312909971341079932716826660),(1757,292763115857379348),(1758,3837386693625053306912),(1761,8560329674632410701911),(1762,47833252274185),(1764,10804707336),(1766,262470492037476332791446781956),(1767,3557007368),(1768,76775497444674020832575662),(1769,5838708744),(1770,292768063793995808),(1771,571992889958408224),(1772,1556503),(1773,69826371108911),(1774,97926828761958442332684358),(1775,1842008535035191302),(1777,2617507847),(1778,6912983127),(1779,6913007703),(1780,8486529200182671515712),(1781,1026926276277772352),(1782,1463717712080592900),(1784,35738289086493),(1785,468430991934365736),(1786,10883876258658174255110),(1787,139653010145313),(1788,8191322699826899263520),(1789,995412629462950021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755665 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12d414a82cf0e51 0x283c2958d190bce 0x1d6a24cc7c31b0a 0x142c1a882730d7a) (w 0x1f4424c87c502e6 0x1f0402c87c30136 0x1e7c11687bd0f96 0x10ac09d8c4480b3)) (q (w 0x4ee0b98a6f0d7a 0x179432d81750c25 0xb6c2fb813b0fa2 0xd441a7827104e6) (w 0x5cc11687bd0f96 0xce43dd80590f3e 0xd642248323153e 0x4ee02a87cf015e))) (q (q (w 0x1f0c0bac529141d 0xce43dd8059006a 0xc8c02a87cf153e 0x1f1405783590892) (w 0xb6c62940598276 0x29ac191865b0e92 0x24b44e785e50616 0x1402057c2190fa2)) (q (w 0x17c5c683870c9e 0x6f401c824c8277 0x1aba185c5e11a22 0xc2c3cf8a8b04e6) (w 0x9c416d813b0f8e 0x29cc51b8351069e 0x1ef43e5816d0d7a 0x1f3c23080590f92)))) (q (q (q (w 0x1dac594822d00aa 0x2be3b58b29015e 0x103c4958bcb0409 0x81625d8a6b09ea) (w 0x1f1c2e989430a01 0x1f3c10288b10cb6 0x174c69d420580aa 0x1f1c5458cc90f3e)) (q (w 0x17b409d86af1ab2 0x28d435e8aa10bd6 0x8c410287d10c7e 0x9c415b8a7305b6) (w 0x1f4c196816d11ca 0x1f243de87cb015e 0x2be02a87cf00b2 0x199c118864513c5))) (q (q (w 0x239415b86650f12 0xfbc19687bd02da 0x13fc29484910fa6 0x2be02c87c9015e) (w 0x4ac094810b1a79 0x29cc1ec86e50866 0x29bc3de87cb0277 0x1f140b98b770476)) (q (w 0x2d2432840af815e 0xd442ec825104ae 0x2b5445d832916da 0x816370870d0d7a) (w 0x26c01a889703f9 0x1543e780af0f86 0x8ec5bb813a815f 0x28ac3e1430b94de))))) (q (q (q (q (w 0x1f04050809b0fa2 0x180c2a34359815e 0x126626882f30893 0x150c01f8de70f85) (w 0x14141028884896b 0xfc2a3843d086e 0x16943de87cb0f86 0x1543e78183096a)) (q (w 0x1f2405787c10f8a 0x1f243e28de700b2 0x1ac46f944b580b2 0x285c25384d90dca) (w 0x14d43de87cb0a36 0x1f0c1d08aa7096a 0x169405787c1007e 0x1643e480550f9e))) (q (q (w 0x8943e144dd82da 0x162a29ec399101e 0x2a8a2a6c25104ae 0x155e2d2856115d6) (w 0x377410f84130409 0x1c6c2ab870f0bb2 0x1b5456e8ad50d6a 0x26f210fc5a510c2)) (q (w 0xf442fa8521021a 0x1c0c38d821f079a 0x14d43de87cb0d6a 0x1f3c2d28ad515ba) (w 0x15341a8421f80aa 0x169410f852184b2 0x1f440b680550f9e 0x14f426e87c91172)))) (q (q (q (w 0x1f041ac84b509fe 0x56a10fc059015e 0x10cc20780a50182 0x1a241d9887d00da) (w 0x148456a88610d66 0x1f4409281290d7a 0x41445c839902da 0x125c2948513091a)) (q (w 0x1f2c54a803f17de 0x1f0402c87c90f7a 0x12d41ac87d3015e 0xfe02a87cf043e) (w 0x87c02c8de50f91 0x73a01fc03f0f86 0x2be24180a58042 0x133429f83f50ca1))) (q (q (w 0x30ac1f087d28183 0x27fc4f2810503a2 0x1f4402c87c91b22 0x1543e784790136) (w 0x29204dc03f0f76 0x5bc43f810d15a6 0x142c04d40a58a16 0x56e0b7830a8137)) (q (w 0x2cc3e087bd0f96 0xfc3dd809b0f86 0x1f3c02c8d908137 0x22740fc40b380aa) (w 0x282420585ed065e 0x1584541825b16e2 0x280c3e941cf92ba 0x1f1c4ae81d1039e)))))) (q (q (q (q (q (w 0x1ef43e585bf101e 0xbc3e880590f92 0x1543e780350166 0xfc3dd809b0f8a) (w 0x2cfc30d8264839f 0x4342e982490ca6 0x2c141c882db0c2e 0x73c56c87d3026e)) (q (w 0x1f4402c876b0532 0x1f1401f87bb005e 0xb6455d41cf8136 0x5141f8810d1902) (w 0x1f2c407837b091e 0x2cc02c87c90f7a 0x1e7c02a87cf0136 0x1ad408441cf839e))) (q (q (w 0x19545d38a5305f6 0x7e631f87bd0f96 0x170c39485df0d8d 0x1d2409d8d5702d6) (w 0xfbc0fc84d50986 0x1f043de87cb0ed6 0x1e240e787c30142 0x17b42f588750662)) (q (w 0x1f1401787d116c2 0x15401f87bb0136 0x293a0fcc0590f92 0x130c2ad813b08a2) (w 0x1ef43e584bb09a6 0x346c36380868277 0xb6c2e980e102ca 0x4ec32a8651174e)))) (q (q (q (w 0x17ac2f681f90922 0x18fc3e5876b16c2 0xbc3e880590f92 0x1f0401f87bb0f8a) (w 0x26c0e787c30142 0x1e041bc80ca83f3 0x1e7c2e18565162a 0x194416d82391a36)) (q (w 0x147c28b813b0caa 0x1f2c3b581f909fe 0x2cc02c863f0f7a 0x1eec3e2802f0fa2) (w 0x2843e08055007e 0x15604d81cf0f86 0x6344958d8d0e51 0x1eec02a81630316))) (q (q (w 0x1f0404d87c5007e 0x1560e787c30142 0x194416d85d303d5 0x355c3a484d50caa) (w 0x1643b582430532 0x1f1401787d10c7e 0x1f0401f87bb0136 0x1540e787c30142)) (q (w 0x1544e887d280ab 0x26c3e281cf0f86 0x19fa01fc03f0f76 0xb40fb40558a42) (w 0x5f424c4025804a 0x26e0bb836a80b3 0x1212050c0750795 0x13bc25940b380f2))))) (q (q (q (q (w 0x73e528846a8277 0x32242a2823116a5 0x153c55288d10f12 0xcb40b983510ff6) (w 0x7e62958d4683d7 0xfa10fc95b007d 0xfdc4a642438622 0x14942958b2e84cb)) (q (w 0x226044881485f7 0x208a185c4971869 0x18c40f043118996 0xd6604780b483c3) (w 0xe321c8c52f14e9 0x7f441143e189d6 0x39c3cb43f79066 0x12661728a9c8923))) (q (q (w 0x12ce0c584ef0ab1 0x103417c84d11325 0x13762948b28896b 0x209229ec0e71225) (w 0x30622a7c835006a 0x1d422abc5d306ee 0x2dd22c5c753006a 0xfa301cb2f006a)) (q (w 0x179c6e8461193de 0xccc696833716a2 0xd440d433387b6 0xa7446443379056) (w 0x184c2ef85c28cfb 0xbe44af45c38c2a 0x33e06781468d13 0xad2358c639007d)))) (q (q (q (w 0xbdc0f386ed846e 0x18e631c83f68dfb 0x1c0e26484d10ea1 0x97a394c4d512bd) (w 0x32bc1af84211666 0x2664413425f9406 0x1d3e0f088288e93 0x22023aec0e30eb9)) (q (w 0x60c33b476b85ba 0x18745c7478180fa 0x1e5e09188408f0f 0x1e7e1768787055d) (w 0x1ad2226c44d0abd 0x1e1c15847bb85e2 0x1f7c5ea87d88f0f 0xb3425d8ce08f7b))) (q (q (w 0x10cc53086e4859b 0x1d5a3e0c0d7023a 0x2f5442647c397aa 0x9e013803e8f8b) (w 0xb323e3c0df0ec1 0x2f5440b42cd8b5e 0x1f2e41b862b0f93 0x22bc4f447cf8c52)) (q (w 0x16dc3e787ab0fa3 0x1f4e316803e8f9f 0x111c48b47cf8f9e 0x18a42c98ceb07b6) (w 0x20523f9c9e90b6e 0x2f54414405780ae 0xec43e887b88fef 0x2f5442747fb8b6e))))))) (q (q (q (q (q (q (w 0x213c5ea8824901f 0x18a43fd83b1107b 0x1fee316803f0c56 0x1e82407c80f0f71) (w 0x34543e148538f7a 0x32dc3a3486181ce 0x28ac4298d5310c2 0x1ea2430c49b00ae)) (q (w 0x298c02b88610fee 0x27a4091849b0b76 0x1fec316803f0c4e 0x1f3c2db862b0c52) (w 0x18fc4a882c08b77 0x15c1d88c2f101e 0xfc31589e90936 0x17ac09186290c5a))) (q (q (w 0x189c2dd8a130fe6 0x16dc3e845bb8f9e 0x4ac499896a8f9f 0x1f460738bd50e8e) (w 0x58c3e88ac10f59 0x124465982db13b6 0x2414429449181ce 0x1246264880f0922)) (q (w 0x68424889271031 0x18a431e848903a2 0x16dc316803f0b76 0xec61d8862b0f9e) (w 0x21343db8bd51045 0x18a431586270762 0xec63e7862d007e 0x1662244cde30e59)))) (q (q (q (w 0x2562248c5f9075a 0x166612e841b8836 0x296a2dbccf9004d 0x18322ddc75101ea) (w 0x7f22fcc2ed120e 0xe323e7c9ad1896 0xfa1c6c0111bf6 0xb6c61947d194ae)) (q (w 0x1e9a3f9c4c914ae 0x129c08947fb86fe 0x34a43db41138a8a 0x224414480f8f42) (w 0x11360c4844c8113 0x224a2f8c5f10ccd 0x350c32948538d82 0x14e4681486185ee))) (q (q (w 0x14e6294848d891a 0x1e8243fc377123d 0x28ec3d7488582da 0x13cc22648938762) (w 0x158452a897a912f 0x21a44dc3b10f5e 0xfa1adc35b01ce 0x5bc1ad430f861e)) (q (w 0xfc3d382130f56 0x189c3b3862d0c56 0x1eb42d0889a86b7 0x1ea41d887af0c52) (w 0x2c4393435b86b6 0x193c32d87b68c5b 0x4e416d84bb0ba6 0x39c2d0893b08de))))) (q (q (q (q (w 0x1ec43d1815a9137 0x1e9c2688a52913b 0x1eac31586290f5a 0x22fc3d348ad8e8e) (w 0xc5c499862c915f 0x18ac3fd88af0e8e 0x1eac1d887af0b42 0x1e9a316cd810f6e)) (q (w 0x18b4288862b15b6 0x24241ad87b90f56 0x18b631688ad0ece 0x21a456c96b0795) (w 0x58c0c5818d1b26 0x18ac3d3862d115f 0x26fc1998b5e9173 0x340c29188ab0896))) (q (q (w 0xd6c1d8876713e6 0x1d1a199c62d1172 0x1ea41adccb71aa6 0x1e9c31687670666) (w 0x1d9c1ad43338c56 0x126c3d4862b0f4e 0x196a199c62d0666 0xd6e25d84cb1746)) (q (w 0x18b60c3829d181d 0x276245cc471132d 0x13443a388df1432 0x18c43db48bf8ece) (w 0x56c3d388bf1193 0x1ec43d1890b0e4e 0x237a45fcb2b0672 0x13fc59487270626)))) (q (q (q (w 0x5bc2a385430886 0x233645f83390ece 0x23343a381691659 0x49a45fc7b9117e) (w 0x137a466c07501c6 0x15742af89078a56 0x1ea408680b2922f 0x1c9c3d58497124f)) (q (w 0x374c3a34929917e 0xcd4124813f028e 0xc4336876710f6 0x19c0098053010a) (w 0x16cc12580bb016e 0x36142fb8ac30d8e 0xa740c684510c62 0x1ea43b387b91252))) (q (q (w 0x4e45f87ab092e 0x137c2ad84ff1439 0x1ebc1d0833917ce 0x24a4228818d0026) (w 0x22fc3d584970f52 0x241c2ae40138f72 0x1eac228818d198a 0x1562018c7b9117e)) (q (w 0x111c26f88ab0a4a 0x1c9a09fc03d122e 0x51e0098031124e 0x2fbc125c1050165) (w 0x4c0188727028e 0x4e3dc88bf0f56 0x1e9c01a89d10f51 0x4c3dc83330f6a)))))) (q (q (q (q (q (w 0x22ea009c8bf0f56 0xcc40a8837d0962 0x150c29f80c10472 0x18fc66488750caa) (w 0xc628887890992 0x188430f856b12cd 0x4643d4414781ce 0x2c8466441518f4e)) (q (w 0x18fc26489eb18fa 0xc0219ac50d0a06 0x7aa180c4370a6e 0x304445541eb8a22) (w 0x14fe17686b08963 0x15663d783b10f69 0x234a2b5c9710f51 0x24b4455887b8896))) (q (q (w 0x33e43d048bf8a52 0x234e3e987a70666 0x2bdc5c6842307d5 0x2be56980ae920f) (w 0x2652283c5070189 0x1184469491785da 0xadc3d048d38f6e 0x234c31587a6924f)) (q (w 0xf94296880091a7 0x4943e081289003 0x24a625f85428f83 0x15543d085290ad5) (w 0x1a122b5c65d0026 0x250e662872712d6 0x15ac09f8451031d 0x137c1a188050f72)))) (q (q (q (w 0x1e8209fc74701be 0x137c3a3813f1286 0x5dc06f8dba827f 0x2e3c1178d22831f) (w 0x536174814d06a6 0xfa117c319007d 0x21c401f41b98372 0xc0e181803e8633)) (q (w 0xfa186c30d007d 0xa9c07e42b98572 0x406153810081fb 0xfa07ac0f5007d) (w 0x3ec01f40ef81de 0x15ae319803e81f7 0xfa319c637007d 0xa9c0e341bf837e))) (q (q (w 0xc6e18d803e838f 0xfa31bc2a712a5 0xc2401f48719186 0xc8615383208613) (w 0xfa461caab007d 0x2d6c01f494395de 0x88e15382229297 0xfa4a6cb85007d)) (q (w 0xa9c695435586aa 0x254e6b0803e92a3 0x702495c2a71255 0xa9c54941c1854e) (w 0x18e631c803e854f 0xfa2ddc5bb007d 0x235449f403f8fe6 0xec440d4387870e))))) (q (q (q (q (w 0x253441447f39042 0x205465984d50c66 0xbc1fb818b0b16 0xdf439d83c891ab) (w 0x3ac62382b4927f 0x32cc6a9858a92b7 0xbc1fb88d50c22 0x354a46ac77f102a)) (q (w 0x1e4342495f8efe 0x26fe22887331327 0xbec3638ba51069 0x6342ad85d309fe) (w 0x187439984bb0ca6 0xb4c2068993132a 0x20cc3a982f9137e 0x15243d449bf805e))) (q (q (w 0x17ac5b0883511ae 0x174c2ad86c709fe 0x18743998653031a 0xbe4169840d1326) (w 0x112c01788330ea6 0x23544af89bf09d6 0x30fa169c8d50d62 0xb843dd440d81c6)) (q (w 0x149427188a48f77 0x26fe31f8cd892bf 0x19aa11fc233047d 0x322437249d38a5a) (w 0x46e071811b0cf6 0x9a0fec9ad03f9 0x114409d49ad8c66 0x1cac61c874b13af)))) (q (q (q (w 0x281408284970166 0x1d2c226872a93b7 0x113653e8c390166 0x13fc3188d650fd1) (w 0x279608285290fd6 0x148c53e84eb0899 0x1ac44f284971386 0x11344ed86b0889b)) (q (w 0x276e2c5875e889b 0x279641f87951aa5 0x227a474c1a511d1 0x1762347c37f0d1e) (w 0xbb432a8b8f07f6 0x1d4c678883293d3 0x27be16d82eb05da 0x284e33681ff0c1d))) (q (q (w 0x245c17685151865 0x108449b45158992 0x20cc25a87528843 0x24de3bf8a3113b2) (w 0x19b419c85f716bd 0x17fc5434a198672 0x28663ed8a190432 0xedc4a98c4f126d)) (q (w 0x1dfc16988271432 0x152c56643b78fb6 0x1704606891911ae 0x1ea431580888eff) (w 0xedc41886290efe 0x12ec4ca43b78fb6 0x1cf23bfc2f901be 0x18c4bf48d79566)))))))) (q (q (q (q (q (q (q (w 0x1e1e1768786926f 0x85610a89871bbd 0xaca052cc810149 0x75a0f6c1ed168a) (w 0x223a0ebc3a91bea 0x186c61d43a983fa 0x1aca119c2330ca6 0x94c3cd82330d7a)) (q (w 0x1644179834f16d6 0x2b4c3d187b102ee 0x25ac6e942338752 0xa740c683648f37) (w 0x4c43a83230f36 0x26ec3d582330f42 0x3652119c7470752 0x58c0bd479b8c6a))) (q (q (w 0x6da0bdc12504c2 0xddc1e383c300f2 0x27ac0bd80d308ee 0x1ee431883990f6e) (w 0x12946c28523138e 0x1e6c29a87a30f62 0x6de24b89c309be 0x34c23b83e10f09)) (q (w 0x41424b876702f6 0x49406983e08f37 0x1bdc08a88850dfe 0x22ac0598727198a) (w 0x125c4e184df036e 0x3dc09f41b7820a 0x45437f83e101f6 0x125c29388ab022e)))) (q (q (q (w 0x196462d87a081f7 0x114409d84df0e8e 0x45624b826102f6 0x1c9a0bdc0df0d61) (w 0x5ec3a3813b0166 0x125c0828115088e 0x137c3cd88aa822b 0x340a07dc0fb022a)) (q (w 0x3ec1f281158a46 0x281407dc497036e 0x1e84173813e8277 0x1edc3588875065a) (w 0x2fbc3dc84970c62 0x148c45584ff01f6 0x75a07dc13b0a4e 0x1ebc43c83a1142e))) (q (q (w 0x1ee433885eb0bee 0x94c11984ff11b2 0x16440bb834f0646 0x18c43d18747101e) (w 0x1e8407d87a90752 0x257c0c484b08277 0x2f9c643806712d6 0x3ec3d482710a62)) (q (w 0x4ee191813b0f42 0x1e8409d888506a5 0x4ec442834e8277 0xea43d0853f0f42) (w 0x323a09dc0fb0f52 0xe8c35882f7119a 0xcc4197845d143a 0x28240868cb90a3a))))) (q (q (q (q (w 0x1ea41d487a30f62 0x4fe09d801301f6 0xcc450e839b11c5 0x32044db8c710a3a) (w 0x19541fd817b9412 0x4c31f813f03ce 0x3ec3d483a90276 0x158a07dc7a30f62)) (q (w 0xbb45c7865516ee 0x94c35a81830eb6 0x1ebc02f81b48277 0xac458680e301ae) (w 0x1a6409d861d134e 0x1ec43ad86af09fe 0x94c19187b90f46 0x5343d982ed06a6))) (q (q (w 0x4c3d087ab0306 0x17c35e87a080bf 0x1eac00987a10306 0xcc44ce405f81f6) (w 0x133409dc3d90d6a 0x12fc3d1863f0d42 0x35c544413f8f62 0x1b9409f86fd01c6)) (q (w 0x1e8c32a84cd097e 0x1eac31f86a10f62 0x4ea09fc05f01f6 0x18fc35087a30f62) (w 0x4ee17b80fb0f56 0x4ea0dbc5031251 0x17c09f81b71aba 0x234209dc0fb0f56)))) (q (q (q (w 0x2c5433f8b4713e2 0x17645c487070e1a 0x5bc09d413f8c9e 0x1e2209dc0fb0f56) (w 0x1eac02f81b78a22 0x2324358813b01f6 0x3ee31787b680bf 0x1d42678a690375)) (q (w 0x17c31587b48277 0x6ee16e88c080bf 0x22c20ebc8ed0f6d 0x4d20ebc1d70f9a) (w 0x111c5f9855b1b26 0x1ed40a887a70a4e 0x161a09ac05f0666 0x1e9c5f9855b1b26))) (q (q (w 0x324130423380be 0xf6465086251a7a 0xde41d2857d14a2 0x12941e583c90702) (w 0x112c22888ab12d6 0x1e9c3d187b1086a 0x6344b540c980be 0x2d7a119c55b0466)) (q (w 0x148c45585c30512 0x17b409a80c90466 0x21d45b083230bd6 0x54401787b70c7e) (w 0x1ed402f857b10f2 0x9860eb87a10666 0x2fb41ad8c130e8d 0x1ec401887b70bba)))))) (q (q (q (q (q (w 0x17c3d387a10f46 0xb2411c813e8513 0x31f42648cc90182 0x1eaa09fc63f10ea) (w 0x75e0eb82610512 0x1e843178c450f6d 0x17c3d381d70026 0x39423886ae84c3)) (q (w 0x1af413e827710fa 0x1ec44528727010e 0x58c02f87a70f46 0x203c6c98728810f) (w 0x1edc02f87a70e8e 0x5fc21a86048513 0x21c393896b0ab6 0x15ec43c8289114a))) (q (q (w 0x1ed429487b70f42 0x1482043c62f0c52 0x4c04342c98776 0x1eac0eb87b9010f) (w 0x21fc11441d784c2 0x1ea2130c2ed01ce 0x17c3d381d719fa 0x17c62287a683af)) (q (w 0x1e8409f801285cf 0x15943d187b105ce 0x1ee209fc05f0f4e 0x148c29488ab02ba) (w 0x17c3d380350f52 0x5ac33b84b682bb 0x17ac2c983990792 0x1144393896b16c2)))) (q (q (q (w 0x574009855b086a 0x1eac01a87a90b06 0x16cc31787b7027e 0xec43da805f0f4e) (w 0x18ca0aec1d70f5e 0xb9e02f87a704c2 0xb9c3d088af02b9 0x18bc3db813f0f56)) (q (w 0x1e9c0eb87af0b66 0x1454319413f80be 0x75e209810882bb 0x1edc02f815d0f4d) (w 0x1444009415d8f42 0x4fa0aec13f02ba 0x18bc0ae42e78a22 0x39c22f853c82bb))) (q (q (w 0x9846a987a086b7 0x1d1c0ae87ab0ece 0x18cc31787b71966 0x2cf20aec05f0f4e) (w 0x16cc0ae43a98db6 0x45624d811482bb 0xcc407dca3501f5 0x104e0ae87af0bde)) (q (w 0x11761bc843d0785 0x1a9a127c24f069d 0xb6c493445f81d2 0xb9c3d588b1005e) (w 0xf244f581d685cf 0x1abc35a867b074a 0x9f406c80e5155a 0x1c9c4b58d8f02fe))))) (q (q (q (q (w 0x1ec43d08289114a 0x1e9c2d284ff0f46 0x32ea0ebc7b700be 0x32465080fb01b2) (w 0xf241e58419074a 0x22ac393896b094a 0x8cc21a844b08a2 0x15943d881d7026a)) (q (w 0x1694209813f09fe 0x5743d786290f6a 0x1edc31f805f0f4e 0x48411d40c985ce) (w 0xef458a8379087a 0xcd466483a50472 0x140c28684c918fa 0x1eaa07dc63f0b4a))) (q (q (w 0xb9c3db80fb0192 0x1e8c3d886290f6a 0x4fc2b2805f0f4e 0xf62064c15d0f5e) (w 0x2d2207dc5170a3e 0x8120ebcaa104a2 0x1ec4282820582e6 0x4c3d084c90f46)) (q (w 0x8ce02f87a70f6e 0x1694119843d0849 0x4fc3db88d30f6a 0x4c3d0815d0f5e) (w 0x18bc02f87a70192 0x1eaa119c13f0a1e 0x3243dc8233010e 0xa92043c15d0f5e)))) (q (q (q (w 0x21c3d4813f006a 0x1ea2064c05f0f4e 0x3243da87a71126 0x452043c05f010e) (w 0x18ca064c3b107ca 0x17c3d387471966 0x4ac02283bc822b 0x1ec46c98177024a)) (q (w 0xbc3d0805f0f4e 0x13c427088ab081e 0x21c25d81150f6e 0x17bc51a41158e8e) (w 0xd0c31b8632827f 0x17c3d384f50f6e 0x57604384bb022a 0x6d422b83790845))) (q (q (w 0x14f4234846f005a 0x1ec4319823381ce 0x195411c85650f46 0x21c25d8cc90c7e) (w 0x1e8402f87a70026 0x1edc455840f02ba 0x45427a84f309c6 0x143c1024087810e)) (q (w 0x22743d541158a0a 0x21e02f87a7010e 0xbb468f888b1865 0x39c2b5415d8992) (w 0xea2102c05f0f4e 0x3ac1c342898d8a 0xb9e31388d2854b 0x2a7a19ac7670639))))))) (q (q (q (q (q (q (w 0x14b432d866f0bca 0xcd446388ab09d2 0xcd617387b5125a 0x1a543608d1316e5) (w 0x227c17880290366 0x574619876508de 0x299c19a87b70992 0x1e8417387b51b2a)) (q (w 0x1e8c3d8865d0026 0x1e9c04387ad0ff6 0xab45b4415d80be 0x299c23783d90052) (w 0x36542ea85d7113e 0x1ed4664888d1712 0x1ec43db88d30992 0x21c3d687fb0f46))) (q (q (w 0x19d2173c05f0f4e 0x117434a83cb0092 0x116455781b30206 0x8e462843358052) (w 0xea6676889e870f 0x15cc55786191521 0x2a4453644138aea 0xab4235861b0c3e)) (q (w 0x15ac1d484c70826 0x104e5338649070e 0x1b6c30c83011679 0x2abc36281390ade) (w 0x2cd43854423898e 0xf0c2b7839f0bb6 0x108c54884370c32 0x220c557439f898e)))) (q (q (q (w 0x6bc1cf88f91712 0x1e8c3d88a590eee 0x21c3d68a6708f2 0x23ca0d7c05f0f4e) (w 0x23e45c4846f066a 0xc04144433594ce 0x2ac430c84c71522 0xc0653381390ade)) (q (w 0x365420981af0ad5 0x21c3d687fb0f46 0xb9c324805f0f4e 0x1ed20aec15d0f72) (w 0x1e9a0d7c15d0fa6 0x1eb402f839f9136 0x6bc1d887af010e 0x21c3d6805f0ff6))) (q (q (w 0x8a20aec15d0f6a 0x1fec3d383fb0752 0x6be04387ad00be 0x187c36f8195121d) (w 0x4e42b78049167a 0x6bc08183c30796 0x1fec23c87a70f46 0xf3404387ad00be)) (q (w 0x1d942b587b68093 0x21c3d6805f0f4e 0x16842ac40498092 0x65604387ad1b2a) (w 0x27d445540498092 0x1fec1cf41af93e6 0x1f4c04387ad00be 0x3946518948873f))))) (q (q (q (q (w 0x21f46c7831f0787 0x47c22b86f4879b 0xc7c1e1836b08d6 0x47e2b08ae11a4e) (w 0x11ac093802312ed 0x1edc34c8d2086d7 0x39410281b312ee 0x1ec41e6811f06d6)) (q (w 0x2b84024815d0f46 0x65469382370ac2 0x17c3fd85010f4e 0x21c3d6839f0f6a) (w 0xa944bb846a823f 0x1e8c3d8811f01ce 0x12402f87fb0f4e 0x65404387ad0ac2))) (q (q (w 0x8c1d58946823f 0x1a7c36d83eb0002 0x2eec22b83d90d8a 0x10444a342058c3e) (w 0x1dd40d9436b8796 0x8dc102836b0046 0x1ec430f8bbb0ade 0x1fec23c87a70f46)) (q (w 0x12404387ad00be 0x47c3d783b10f6a 0x1dd41f54023832a 0x243c01487fb0f46) (w 0x1e9c0ca80870f5a 0xb6c15c420580be 0x1fec102856912ae 0x34c0d1856b0f6e)))) (q (q (q (w 0x21c3d68023121e 0x81602f87a7032a 0xfac0d9861908f5 0x8141b583d90d3e) (w 0xa42b587b7138a 0x1243fd87a30f62 0x21c3d68023121e 0x47c3d783b10f6a)) (q (w 0x6ce02f87a7032a 0x1b741d5804f10f9 0x196a102cac91532 0x2b41a9431b8636) (w 0x8144a340ab8156 0x1bbc59e84450156 0x271456486c50dba 0x166c15d8c008157))) (q (q (w 0x1ee429485f70ce2 0x1ee2056c3990e76 0x10e41be87271496 0x1a3c05580ad190a) (w 0x15d42e9831b0f6e 0x8c23384bb0366 0x11e43d387a30f62 0x21c3d6805f0ff6)) (q (w 0x1ed4024815d0f56 0x65408f87af0762 0x192c15586ba8047 0x1ddc52c89610ad2) (w 0x1fec3d382ed12ae 0x65404387ad00be 0x13d42a840498046 0x1e9c01180490f6e)))))) (q (q (q (q (q (w 0x21c3d6805f0ff6 0x8e0ca815d0f56 0x1eac0c589f7035d 0x193c237404982ba) (w 0x121c6b287b68157 0x62c626802f09fe 0x8c3d080490026 0x22b2024c15d0f56)) (q (w 0x148c54d88a5086a 0x17c3fd81351156 0x1e840ca80870f5a 0x1240ae87ab0046) (w 0x39c20789068047 0x1edc45585d50ad2 0x138c558889f08de 0x12401184bb09ea))) (q (q (w 0x1fec3d387a30f62 0x1eac04387ad00be 0x1ed2011c19502ba 0x17c3d380351126) (w 0x542024c0230f52 0x1eac46987b51b2a 0x21c01184f90092 0x364c3d3402380be)) (q (w 0x11a4024c02300be 0x1e9c0fe84d508aa 0x2b6011874700be 0x47e01188050e8d) (w 0x1f4c23686231349 0x1e8401187470f4e 0x1eb402f87fb0666 0x47c3e94135810e)))) (q (q (q (w 0x22fc3dc83330f42 0x1e9c09a84d50f6e 0x126c011874700be 0x364c05687a90192) (w 0x47e011805f0f4e 0x1eac26580491261 0x1d1c02f87a7023e 0x12604387ad0046)) (q (w 0x47e26a8cb31299 0x1ed408f802f0f6d 0x1eb401187470092 0x12602f87a7010e) (w 0x26e43980e10135 0x1fec0ca80490f42 0x1e9c04387ad0f46 0x126011874700be))) (q (q (w 0x299c11b8059155d 0x151c21b843d113e 0x1e8c3fd81951562 0x1e9c26580870f5a) (w 0x8c3a3817d00be 0xcd202cc0490f56 0x227c498823701d2 0x65417383010c92)) (q (w 0x1643d080130ff6 0x1ec402487ab0996 0x1eb402f87a70f46 0x2b40118747010e) (w 0x8e2d8806e8027 0x1fba024c4f11189 0xb4c41840598a46 0x11c028894680bf))))) (q (q (q (q (w 0x17b428c841c80df 0x1194460408786fa 0x2842056c2e115ba 0x4e209ac75b16ee) (w 0x13244aa41398b42 0x1c0c188876082a3 0xf6c1f284fc82bb 0x6be1bf8550832b)) (q (w 0x6ce28f80a302bd 0x4a102c3b71069 0x16b408c42998532 0x205a15dc7010e0a) (w 0x170400942e78a16 0xc462f086128603 0x17dc5be8b331235 0x184a18dc5b313aa))) (q (q (w 0xea43c843338802 0x1dcc1bf8c8d08c6 0x936149824c866b 0x20a21cfc41f12b1) (w 0xeae2d583a98c5e 0xd3c0c78253006d 0x4ac0928353008a 0x1ca20c7c0df05d6)) (q (w 0x316c3f443c381c2 0x33406743cb8ec2 0x33610e822f0126 0x1ccc39e80350e61) (w 0x8760bb875e819f 0x8be2ea82650a01 0x88465784f70681 0x148c29383ec879b)))) (q (q (q (w 0x744e6870887cb 0xbe4130840505b6 0xe4c073810114b2 0x18d431987050072) (w 0xe6317871106ee 0xf9424783990449 0x16fc00983770716 0x18a440583730072)) (q (w 0x2a6449183d88203 0x2aea1f6c78f138a 0x2e1c6c7846b08ae 0x2b221f6c3ed0f32) (w 0xbc3888a9912fa 0xe943c783ed0e12 0xfbc06583c70822 0x1f408087050726))) (q (q (w 0x16fc2d980130e3e 0xda437c80390b3a 0xe629a837306ee 0x1c5c43a8323195d) (w 0x125c2aa84ff0a52 0xe5c1ca837309d6 0x1e62080c03907fe 0xe41cb81010c62)) (q (w 0x1be40bd403986e6 0x18c438883ef06d2 0x26e2080c0390e3a 0x684315880b09ee) (w 0xe41b981010f3a 0x5ec1a1858e82f7 0x68410d81010f3a 0x18d41ca803906e6))))))))) (q (q (q (q (q (q (q (q (w 0xd431487948203 0xe438e81010e0a 0xe6080839706e6 0xe5a080c793004d) (w 0x5ee1b987990c62 0x123c0098bfb078d 0x165c05883990e4a 0xdcc0d0868b06ee)) (q (w 0x2ada10dc0390e42 0x9ec21f85f90472 0x6ac3c880c30aea 0x16e400980270162) (w 0x1c041bb86f90436 0x368401c872102f6 0x61c57e421b86e6 0x88435884b5003a))) (q (q (w 0x101c01c872106e6 0x24a2110c29b07b6 0x1ae436283938396 0x2db444883530502) (w 0x88438443db8306 0xdcc1b486f907b6 0x17546938237072e 0x158457083ff15ea)) (q (w 0xddc0588725072a 0xe439087010e3e 0x86c38f81010026 0xdcc1bb817b1b42) (w 0x40638080390e42 0x4043ca862b072d 0x33fc1b9410186e6 0x2eda080c10108f2)))) (q (q (q (w 0x4342858c810042 0x370c009402182de 0x86e31a810082f7 0x132423780e70c65) (w 0x1c841bb821b0e0a 0x40431787110072 0x4060b68ac08073 0x1c4210dc8cf0271)) (q (w 0x276388809d11ee 0x56a110c6310e21 0x88438286f906d2 0x16ac3178700846f) (w 0x5dc0d3801c86e7 0x17fc073812502c6 0x14a46008c31020a 0xf741f4830706ea))) (q (q (w 0x884382809d07c6 0x8dc390802f0e12 0x6bc38041a78e22 0x201400e84f50c5e) (w 0xbc38481a70e2e 0x88438282370e42 0x1fba0d3c71106e6 0x1c441f481a70c4e)) (q (w 0x69e04e83e307ba 0x272110c1fd0901 0x252c2dd409d8032 0xbee29482fa846f) (w 0xe32183c1fd1091 0x114433e437381ee 0xe56227862c871b 0x7f219dc33b1779))))) (q (q (q (q (w 0x16bc21f4397835a 0xa1e0c3828687b7 0xf321f6c5c716c5 0x17244714227844e) (w 0xffe2e38b14879b 0x2a8a0ebc25703ad 0x132454c44018b3e 0xdae2d5836a880b)) (q (w 0x22f2043c3a7010d 0xa3400943a78ac2 0xa3e1478012851b 0x4a0dcc1b90025) (w 0x16fc0094285850a 0x10462da8012880f 0x4a209c5b90025 0x204009429b8536))) (q (q (w 0x1fe03f80128103 0x4a0dfc1bf0025 0x77c00941db83b6 0x6f60de801283bf) (w 0x4a0e1c1c30025 0x80400941dd83ba 0x81e10380128403 0x71a009c2030025)) (q (w 0x7a404241c783d2 0x3c62e480f0810b 0x69e38881a70ad5 0x5b466186110e11) (w 0x1f4082812902c6 0x80e1ba849303d3 0x21d20f4c1e90e09 0x3004095871702a6)))) (q (q (q (w 0x128c03e8ca901ce 0x7a424a84ff0c66 0x1c1410181a706ea 0x7a631a84070b7a) (w 0x79a101ca5d085d 0x297a20ec2f711d2 0x6b43824423897e 0x13fc64f863502de)) (q (w 0xf740d38b3f09ba 0x32f21eec3e307d2 0x14f426984c3073a 0xf5c13d8a7103e6) (w 0x18d421a81a30e0a 0xa4c2f086170af2 0x1f41b486f9045a 0x281a149c1a70072))) (q (q (w 0x134c2618cc313c6 0x79c38285d105ee 0x1c5c31a85d31992 0xa4c0e383dd0af2) (w 0x18cc0d3836900fa 0x1c220e3c03903d2 0x1c140d381c704c2 0x71e0f486330c6a)) (q (w 0x28d45b081591951 0x27542c987170bd6 0x18d438281c70e3e 0x7a41ba81a70c66) (w 0x1c846a9801c838f 0xda437c80311966 0x18d43824031834e 0xcb438480310527)))))) (q (q (q (q (q (w 0xc438443d78c66 0xdd4112870504c2 0x13fc0d381e90c66 0xf5c4ce88750e42) (w 0xa641034031834e 0xf76083843287af 0x14d431d86350945 0xfa6314880a87c7)) (q (w 0x21bc14943e387c6 0xdd41f18493020a 0x308a149c16f0c66 0xc438b84dd037a) (w 0x71a018c1e90072 0xa4c39080310b62 0x17bc163403187d2 0x7a619c8420838f))) (q (q (w 0x32a2149c3010c79 0x2f54380803118de 0xf944528082858f 0x132414c87210026) (w 0x247c4aa87090976 0x742ef81a101ce 0x67c2bc85d31966 0xb1c20380390062)) (q (w 0xdd42c94031834e 0x20e38b85f71b3e 0xdfc09c80ab1275 0x2ac114419f81ce) (w 0x353c073835b0ada 0x1c040d38d9d028e 0x67c0d340ab8062 0xc438083b10e3e)))) (q (q (q (w 0x1c12018c0ab1016 0x2612055c0310c56 0xf6c4d8827b009a 0x68603e81ab124a) (w 0x181a163c6350e01 0xf221adc6f906d2 0xe4c1ad843716ce 0x4ac09486d1055a)) (q (w 0x2ac40581a70b56 0xe4c07c43db8362 0xda406b82ad0866 0xd6a1f1c1a70df2) (w 0x12fc1ad43e58a0a 0x69c09283e50a86 0x6c41f18b7707cb 0x193c2b843db87b6))) (q (q (w 0xf8e15982b50c42 0x35c302843301f1 0x151425f84ff07c6 0xf6c37c83690a8e) (w 0x2ac40585ab1aba 0xd6c09440f9834e 0x1b9407180d70866 0xda425f83e306b7)) (q (w 0x16ac6ae83db0df2 0x10dc0d380ab1016 0xda41ad43db81f2 0xbd41f2435b8df2) (w 0xf6c2a1850506b6 0x16ac6ae80f9086e 0xb1c055880b034e 0x33ca07cc0310e0a))))) (q (q (q (q (w 0x7de0fb81f30876 0x20a07cc16f01f1 0x125c29c40838826 0xb1c15b8716858f) (w 0xc438280f90e42 0x20a163c1a705da 0x18d438082cd056e 0x125c0d382ed058e)) (q (w 0xc438280f90e42 0x1e458482b4858f 0x185c39280d3086a 0xa642098cc508ee) (w 0x79c16684bb0ba6 0x16ac1638709111a 0xe424b86350e02 0xc438280f90e42))) (q (q (w 0xb36055880b034e 0x21d403c85990791 0x13fc392843516c2 0x62c2598cc50abe) (w 0xbdc172801d09de 0x1c240d382cd05f2 0x1c042d5857b058e 0x3e439084970c6a)) (q (w 0x2ac40580310e0a 0x2ac0ba87168157 0x11da055c0f90e42 0xe407e801d0efe) (w 0x1c1407c8721092e 0x124a166c1a70062 0x157c1ab87250496 0x62c4fb8cc5007a)))) (q (q (q (w 0x1c2405582cd09de 0x3e43908497058e 0x3352018c0310e0a 0x11dc39280d300f2) (w 0x2ae01c84ef198a 0x740188a270e39 0x12ec48b40ab8156 0x3f400e847701be)) (q (w 0x2ac3848039034e 0x13bc69b847681f3 0xe4055870901f2 0x1c7201cc0310e3a) (w 0x17a2055c03112e2 0x24c30a8613080e 0x11441c680bb04de 0x1f439283950532))) (q (q (w 0x740b1816b00ce 0x4345138125024e 0x69c32480ab0e12 0x2eda055c0310e3a) (w 0x287430f839b16e2 0x1c9445284ff08fe 0xda40868c810166 0xc438e81a70df2)) (q (w 0x7407187010b56 0x127440580ab01be 0x7201cc6350072 0x1c7401c84ef144e) (w 0x26bc38e40398062 0x2ae01c87210062 0x86010816f16ed 0xda405580f9899a))))))) (q (q (q (q (q (q (w 0xc438e81a70df2 0x8201cc0390e42 0x28ec38e40ab8182 0x1c7c01c87050062) (w 0x25e439040fd8762 0x1c14018871d006a 0x3f440540318072 0x202c3e980318062)) (q (w 0x3f60b687088073 0x13fc2948d650e2d 0xdd2125c495034e 0x4a4082824b11b6) (w 0xb1e55086b68497 0x18fc556847b19ca 0x18cc38081a70df2 0x328c09242cd8062))) (q (q (w 0x8b408287050d66 0xdd426e8c01044a 0x1c7c1138b6d0d7a 0xda416687170106) (w 0x1e403681a70df2 0xc43198d9d0e02 0x1c24125807d0072 0x1024187809e859b)) (q (w 0x6342ad83670176 0x11440338031059a 0x1f403c87250536 0x634308409f8496) (w 0xc8c1968caf0e12 0x13fc294871710ea 0x69c03c8725013e 0x24ca04fc24b0062)))) (q (q (q (w 0x5ac00e8725061e 0x3f404f803102ca 0xc4358401d813e 0x1ac4382409f8e0a) (w 0x36741bf803e81fb 0x69c01886330e02 0x27c01c801d0e42 0x69e0188632813f)) (q (w 0x167c38f8c430105 0x1c840d387010576 0xe42308119006a 0x1c6a01cc09f0e3a) (w 0xf7c200845b19ae 0x3f2041ca170742 0x289207ec0310072 0x69e047829b0312))) (q (q (w 0x92e0ef84130025 0x165c47742bb8536 0xd5e0f587e8859b 0x7960ee81e5152d) (w 0x79416680630585 0x24bc47287e880c7 0x4c15d82710532 0x21ac1618acf0386)) (q (w 0x121439f4013999a 0x19c0828acf0102 0xbf40de82008387 0x1b8c04f41e58532) (w 0x13fc50240338066 0x210415388230cce 0x20340b681eb0256 0x7943f4832d10be))))) (q (q (q (q (w 0x25bc00980670386 0x21ac2ca85eb085a 0xb342d88633199a 0x4e3cc8a4111de) (w 0x11e18f80471985 0x11c34882dd1b4d 0xd2c0cd889904b6 0x1b46fa8d1c808f)) (q (w 0x269409586210546 0x20343f483cb02ee 0x210204fc141054e 0x1e64406815b1aa6) (w 0x15434a41c390be 0x1cbc1588b95046a 0xa8c5ca40558c42 0x30520f2c6970cf2))) (q (q (w 0x11c0f286a300aa 0x1b40e187e90ed6 0x217c406812b00ea 0x27c3b0816d054e) (w 0xf12023c3430fd2 0x38462f40558a3e 0xbac634818e813f 0x18c009418f81be)) (q (w 0x63a031c1df0027 0x203442f817782ee 0x328c59c86808387 0x8d62648d1e83cb) (w 0x16215dcde51061 0x77c50140598a4e 0xbf624d878a859b 0xc7e2ef838b0af1)))) (q (q (q (w 0x177c14c84070c2d 0x14c05b435b8896 0x10c37d40bb8176 0xa40da436788f2) (w 0xb94150827b0562 0x17ca1b4c6970d56 0x11343f04375865a 0x2d14026872c8717)) (q (w 0x329417a81270546 0xbd6492807d0356 0x3421c6c9890fb9 0x18ac41f40d18262) (w 0xf165ce84928263 0x1f721e5c3f11575 0x104c103437586ea 0xb9446043db83be))) (q (q (w 0xf962d2883887c7 0xda09fc32b027d 0x10ca001c00301ae 0x2ea458d43e9942e) (w 0x278c331889916c2 0x20e2204c63f0ac2 0x108642187dd1312 0x276203bc077013d)) (q (w 0x30e43aa842593ce 0x10b63c18a2d020a 0x58c082898b03b5 0x1844516821f1aee) (w 0x10b63c1842d061a 0x18619c806104bd 0xd8c14e816b0e69 0x10b40f4425f82c6)))))) (q (q (q (q (q (w 0x76c6bb442d9312 0x2ca2186c30d043e 0x2bb4367443b8a5a 0x20dc0cc860d033a) (w 0xbac41c883b0fea 0x2ca4698822d0c5e 0x274c3378a0f0bd6 0x6663a487830a5a)) (q (w 0x6ac21fc62f106d 0x18c440b80e90d36 0x113458b8754889b 0x1e0c5a58199193e) (w 0x21043a4892d0fba 0x274c698866e8333 0x1e0c58b8c9f0a5a 0x1d24226c755125a))) (q (q (w 0xdfc43944599082 0x18c440b883708b2 0x210431787dd1082 0x3c00a809c88b3) (w 0x11762518800813b 0x118e2bd863b09ca 0x1f643a580e91269 0x18bc318856b08cb)) (q (w 0x119e49684fb0976 0x29f42f18a130cb5 0x24b42fb841313a6 0x1d2c265846488d7) (w 0x244411444658fb2 0x15ac3ec865b05b6 0x1172236c6310bc6 0x11ac2368a7d0c62)))) (q (q (q (w 0x18bc496863b08ce 0x132c4894467813a 0x1f64235c1ab01d2 0x4cc318856b0e96) (w 0x14b450787e108c6 0x1d2a099c62f0fbe 0x15ac3ec846b162e 0x119c0998a7d0c62)) (q (w 0x274317892d0fbe 0x2b845da413381fa 0x118e2b081391a4e 0x49408289751131) (w 0x37a4304816f01ce 0x2b3460f85eb0fc2 0x1192233c52d13a6 0x119c0088b170c62))) (q (q (w 0x1652232c09d125a 0x1d2c23584131346 0x1f642b585f7162e 0x196a233c7df0c62) (w 0x119c0388b330666 0x17dc4e980170bc6 0x143c2a04333925a 0x158448981b115d2)) (q (w 0x132c353416982d2 0xb6c18e874b1256 0x5a0d8c09d0cb6 0x6c42f285e30876) (w 0x5a20d8c92d013a 0x12ec27d874b01d2 0x37a43f180410362 0x18bc3ef83330fc2))))) (q (q (q (q (w 0x2eba020c09d125a 0x1f41f3409d9626 0x1843a1894281d3 0x37645eb416981d2) (w 0xcce0ed82be8363 0xcea0d8c1b10ec1 0x264c3a043218642 0x6c00e433b8ec6)) (q (w 0x13c42708011002e 0xf9e30f8ade803b 0x2ca221dc02f0fb1 0xe1c583446b9732) (w 0x4e4237845715c2 0x24444ee85611276 0x1924073862f0fbe 0xef21c3c5a50faa))) (q (q (w 0x1f4093846907ce 0xa3c30b43e78b4a 0x3002147c4070bc2 0xc6407e8d4d022e) (w 0xae218cc76f0e96 0x1d2c438831901de 0x1d843d2845e8633 0x14a42898c1c88bf)) (q (w 0x103c1f3823288db 0xbdc0cf874b1436 0x12ec07386a705f2 0xc62119c7e30faa) (w 0xe940cd43198432 0x3fc570878f00de 0x1f8c48887df0ac2 0x514041406f8b4a)))) (q (q (q (w 0xa7c5b88b410792 0x20e2b085a50742 0x313214fc7c51045 0xc4460d440f8316) (w 0x11fe22385fd0c2a 0x1ce2242c18b13bd 0x4407e44b18166 0x111c008c01b002e)) (q (w 0x104c14c8a8d0806 0x184a00bc5f71b0a 0xc200dc44b0bce 0x306a018c00f002a) (w 0x17fc20186130bbe 0xc0c186821f16a2 0x87e19c8061195e 0x42018c0190061))) (q (q (w 0x125c4f9830b007a 0x116c2068bb6807b 0x206a181c86d0c46 0x2052185c7fd02b6) (w 0xb0a206c7f102b6 0x2e5208bc1dd022e 0x26343ec44478c42 0x12de406815a8967)) (q (w 0x137e0da86990e15 0x56a270c65710bd 0x15ac08c81e3179e 0x78c08a830a89cb) (w 0x13242a1842b0232 0x78c25b816d17a6 0x23ba08ac4e50232 0x167428a830b882a)))))))) (q (q (q (q (q (q (w 0x18cc6cd44e59b36 0x45608a84e509e3 0xd3c12986bd0269 0xf7c5408bc489cb) (w 0x141c0f08561129e 0x16941d0865d0c5e 0x63c58b875083c3 0x1dec496856b0022)) (q (w 0x20040c187ed103a 0x41444a8d6e831f 0x242c14b807909fe 0x1b146de8368852f) (w 0xe4c12982810d72 0xbb43d98915029a 0x8fc1a944f78306 0x2db409a82f1047f))) (q (q (w 0x18cc35e88190ac2 0x16946ae87ed103a 0x208c6ae829709ee 0x128c3f6881d031e) (w 0x206c2d281830c76 0x14dc6ee418f822a 0x1eec36a85770892 0xf7c1ec86e501e2)) (q (w 0x208c2908d5d178e 0xe8450b81e10a0e 0x16940c1818f102a 0x45440e87ed1036) (w 0x117453e41158cba 0x1f7c533846307de 0x1924496862f1222 0x169425987d50c76)))) (q (q (q (w 0x63e08a87d90fc2 0x11ba0f0c4371785 0x39c29e81510aae 0x1bc20386330992) (w 0x1f840c787e90992 0x98208ac1150fb2 0x11640cf8837080e 0x2b8442e41518fba)) (q (w 0x2bdc2b0813916da 0x18cc41b837f0eca 0x20ec3fa816d0d7a 0x15ac42088170b4a) (w 0x205c41c87dd02a2 0x4146004115822a 0x5b41cc812502a3 0x63e3178047054e))) (q (q (w 0xe941ce82a50435 0x11e02382a7109a 0x1d6210dc1c30ec1 0x42c65142618c82) (w 0x29cc219812b0252 0xa961b88c14852f 0x1a9414b836d000a 0x5b419487e50d66)) (q (w 0xa9e63089ce852f 0x19d40368adf1985 0x188415181b50d2a 0x39c49d82b1056a) (w 0x13741168bcf12b6 0xc8c6f843df8062 0x19044e787590893 0x721efc3df10ae))))) (q (q (q (q (w 0xf7c08a445d94ca 0x24ec3a743df8616 0xf7e1ef83f70c5e 0x24b42f2801d0cb5) (w 0x215c0c7804688c7 0xd40f184dd08c6 0xf7c16d8031022a 0xb5c60440478616)) (q (w 0x118c2ff80110456 0x273c618892d0092 0xb5e2798010831f 0x1242f282fb1651) (w 0xb6c02383f713de 0xc408a803507be 0x193426f89e88063 0x39c49d8903056a))) (q (q (w 0x1e1a023c2ed12b6 0xbb407380470dda 0xc9414b40318062 0x5b451b834e808f) (w 0xc2e19189ce852f 0x17f409283b302a1 0xb6c15c866b01a6 0x5b408b8529054e)) (q (w 0x45411384dd0372 0x9f406741518062 0xd3c17d8047112e 0x1694416863b052e) (w 0x193c4a64047806a 0x33e31988290272 0x33c1e180470b15 0xd40b6856b07ee)))) (q (q (q (w 0xc40a883370942 0x118a018c1150c76 0x1dec26e82a705b6 0x33e1768296808f) (w 0xbcc0a8c2370571 0x45c0dc829705b6 0x13740238823019e 0x45429480310ef6)) (q (w 0x33e12d8690808f 0x26f4290851b01e1 0x4340b68a1d1902 0x89e50b83a10b4a) (w 0x1fb440d8047102a 0x15aa018c65d0062 0x1ba023c7d9070e 0x6e418c84d50c66))) (q (q (w 0x1cac4978d8c80df 0x39c119874b114a 0x137403782339966 0x1fa43f085290ede) (w 0x1f6414887e1008e 0xc631d81150062 0x11e40f18bcd02b5 0x7a419989d8808f)) (q (w 0x11c018406f8672 0xc44e88031085a 0x208c25a8750808f 0x7a4199807113b2) (w 0x205c018877b0672 0xc340f44115808e 0x11c3bd8031022a 0xf92023c03113a2)))))) (q (q (q (q (q (w 0xedc08c80e70f9e 0x45602380310686 0x8de40a8de7102d 0x45602381151036) (w 0x20645f3835b0c05 0x208c0418339026e 0xcdc01a87ed0876 0xd0c32e811511aa)) (q (w 0x46208ac0470062 0x11c1a183b709e2 0x206213ec031022a 0x280c31981d112ba) (w 0x11c13e881b102a 0x4ca018c031022a 0x1fa4317804108ca 0x14b4274846a8083))) (q (q (w 0x24b458b831d0022 0xf8c1f68786808f 0x1a640da879e822b 0x53435e87e507da) (w 0xa04220811501c6 0xd3c12983690d72 0xbb40c1814d18f2 0x26a41f980a4822b)) (q (w 0xbcc1e140a59756 0x9f62b583f68267 0x6400780150071 0xa466ec81248073) (w 0x62c1b2828506c1 0xe601c877a850b 0x16542cb83af04dd 0x77c2ca405d80ba)))) (q (q (q (w 0xa9e20982978bee 0x274c53e40318062 0x17dc3f4892d08ce 0x274c300801085e7) (w 0x17dc20984030bee 0xe4c56343378532 0x35743d986bd16ee 0xd86176835b829a)) (q (w 0xe4e1a88dad069d 0xff2011c1d50045 0x59c3ff41d582da 0xebe59a803682cf) (w 0x1a046dd87e50725 0x41c08580730cf6 0xece0b781250256 0x30021e1c9c30021))) (q (q (w 0x3842a443ad875a 0x1ae035867a87bf 0xecc3f280d70cbe 0xba40c18a5d17f2) (w 0x357409a43b398f2 0x8ec5bb86e087e7 0x944b243fd94de 0xc2075c1a901d6)) (q (w 0x31e422c44038b62 0x2f3c1d944638686 0x100c018834308b2 0x2d2a1d9c1fd03c6) (w 0xc40fe8633004e 0x5f41a943b38766 0x5f6175834308b2 0x11960fe8041076d))))) (q (w 0x31ac233c0470ead 0x11ae01880390c5e 0x11ac0b4c1690fd1 0x5bc3be85430976) (w 0xc407381fd076e 0x8d7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,262463237818372264577114202116),(4,1805979735667294212),(8,14631420108),(9,9298203939530951565417),(11,1148544913673560104),(13,1071980420131061933),(14,1139534415615680718),(16,477434892654313538),(17,544992182982221831),(18,468412297619251205),(19,1026874047126208553),(23,16980385985),(24,140201960611880),(25,968365190423847046),(26,123703179010133),(27,2150098844208105591415719610859524),(28,1736867),(29,139649050722388),(30,123709488275616),(31,37782769240641387679481908),(32,347126234108028172531869651537144832327733),(33,139103723774005),(35,1148557007630123165),(36,139103322087612),(37,127557308907629),(42,172884047579944536825353180167725216137236),(43,1121521665903853652),(44,9150598493086072537208),(45,32039854985043497655091209),(46,1044962121573056655),(47,1117016417008885846),(48,17114341564),(49,76170886965371531002978344),(50,1035913684323213340),(52,4362567728),(53,14647012054641986838532),(55,9408875411619911540776),(56,1148557006153949346),(59,46731995881489),(61,468410098126192657),(63,79723788034088),(64,79723788017704),(65,38085775548871432930517058),(66,75325540171817),(67,572025879065714767),(68,1026938377012428841),(69,563005483926134801),(70,207993875794555024665588318212),(76,8117504253867792375965),(77,257522056684557140159210258461),(78,140200685346857),(79,46731190476808),(80,57179973910533),(82,477438191860375617),(85,37783433345946039964328002),(86,4612068862333228113973),(87,262474421636748952637578412054),(88,57181114761233),(89,180241),(93,7674638256168252833927),(96,563017030140936269),(97,66523675041828),(98,53332622827552),(100,136904298946775),(101,57179973910569),(102,52291945363584463420923956),(103,33551602465282556351012870),(104,842259452048605331),(109,50583239565331),(110,1769950940997263366),(116,53332018634793),(117,3837305602440192925701),(119,86321663205428),(120,2555858464184223903071265800699922),(121,139652271947900),(122,86321663090740),(124,4612163453320444960834),(125,15053115179580162408514),(126,9798992004),(127,563007134804648013),(128,4362412052),(129,468429892288651341),(132,8275532635339926829490472726577196),(136,218259367059460),(137,168797668231353641805062934865283362586652),(138,37782843023114081548017704),(139,14429511720),(140,66527433515093),(141,144295842370696156140246871918623695454214),(143,563016480653484061),(144,468418346275315733),(145,138555177050236),(152,123159597482080),(153,68725181521949),(154,2535563673064042631635110694584352),(155,140202833830081),(156,59380540940373),(157,314468810091671982966699122697),(158,9150287688078209581064),(159,572025879065534511),(162,468430991934496847),(163,55531981676597),(166,562985691106353184),(168,6936714435726596800540),(173,58280626528322),(174,1135023664799686749),(179,35737685065757),(180,77078318717945445314199593),(186,140203236532439),(187,477417848747499549),(189,8560329651540653170728),(190,77077285700259723245649949),(194,436884902143926289),(199,9408979012007084130466),(202,1008927826794635420),(203,38388006936217796809031732),(204,77077286006536938063659049),(205,544992186539229222),(206,544996034964398118),(207,563006585048834101),(208,20771337627079353574700221342639341572),(211,8301741978034516303912),(214,563003286044188704),(215,9335043350396437962805),(216,9298014782849043669045),(217,4685828813179796537361),(218,10773348923201055662084),(219,8523620411),(220,95118829191208),(221,35738087759892),(222,125905692565544),(223,90718635196456),(224,5111711971772292256281481385705525),(225,1134975280180797469),(226,69277353599062),(227,4686022491058282971183),(228,1013430327111753878),(229,68725852823612),(230,309516142871230884815804071958),(231,262468980880201815603684622340),(234,32039670463553516509429801),(235,572014334193311791),(236,88859885123832280323784710),(237,11745419304),(238,11208286248),(239,15503515688),(240,6510313551),(241,876630),(242,14942277077604128309252),(243,69827377856572),(244,140203169161404),(245,572015433302425665),(246,17614360195763416514307347751828004868),(248,468410098394669092),(251,20771337627079353500935763046810386440),(252,1148541614803247264),(253,572025878662881333),(254,8322211925),(255,105016045478050),(256,1044931881714614312),(257,32038969482772367475548192),(258,117656200593472),(259,1044931881714384936),(260,1139536064413335652),(262,122407650382626227061620802),(263,37480722217145821701881905),(264,980486898419940586668159139869),(265,140204444491991),(266,15089828501749435277344),(267,307041168638452088749129302044),(269,1134992876326363189),(270,1116978477548445729),(271,77078171621435447088521268),(272,8322211907),(273,1135012671898640437),(274,1013431976379195590),(275,4649124498760406679617),(276,46733808074805),(277,102266259734690),(279,4612235524109293625421),(281,4564091864232120126742999989747765),(282,4612172460519162650677),(283,1008923978503086164),(285,53332018831392),(287,31435797993671749508898848),(288,794711),(289,139101174472756),(290,97926828761958441661038596),(293,1040428281952796712),(294,8707732500884695056524),(295,35738289020960),(298,118761685434439),(300,468430990793498671),(303,8265010644216183521313),(304,1139537164662259740),(305,8523620444),(306,68727664648261),(308,9372008966515297362096),(310,29140346839060),(311,16040190086),(314,14610298719827592028177),(315,4362461201),(317,68723436593188),(318,117661972267060),(322,8301904132361858293800),(323,106113745002641),(324,17614380567315887108058750832987373634),(325,102266460979345),(326,106114751766568),(327,125908041441320),(328,12750946324),(329,16711876648),(331,140203303690280),(332,12953460776),(333,11879456808),(335,9298185950421208965161),(338,88859885128351824950394886),(339,17114652712),(347,8523358268),(348,103365100077108),(349,1117010363385962590),(355,314473646126955815360006520848),(356,31435871704086849809285129),(357,68726725025851),(358,140203236270120),(359,35738288988177),(361,1013427576855535702),(362,116557896908809),(363,1013431426824650909),(364,2751643665),(367,262463238002875734110222065670),(371,1008922871139590228),(375,14905446626656480772125),(377,5172586446146030486559307758051392),(378,262474724126350168241903837204),(381,1148541615004549206),(382,1121520017039089871),(384,16712015912),(385,2150190462048136699010205729857577),(387,85770229178396),(388,851275997957562420),(389,140202833797183),(390,869298642803392552),(391,106115556941876),(392,1071982619355644077),(394,139102986444973),(396,5172571586935701512453776076079132),(397,9408879935014238167202),(398,1148557005885292701),(399,1044961021927202980),(400,9408974490812586098741),(409,12752117800),(410,76469022671121025300078633),(411,1148544913002471464),(413,1144000076923781173),(421,454899300049461268),(422,563017027993190445),(426,4612231009514147192884),(427,76169410757471271985619010),(428,62870636581019528467644549),(429,309517049934530480011125104672),(432,37782843009586240235675680),(435,139095066730549),(436,973058653721331985961728704552),(437,4464566976134622248968),(441,8043753310768690602117),(442,554655170725227866112376979509),(445,66525822763049),(446,69827377635407),(451,76471642185341785233424437),(452,11953940565911115702276),(453,8302003224200056979520),(454,1148544913605656640),(455,572025876515127325),(456,9408956492909435781240),(457,122105418783589237266915360),(458,923344037020311688),(459,436900846740611104),(463,4095636603756207259692),(467,544992186538917895),(468,139102583029846),(469,1139528361589940310),(470,9408879932815282135190),(471,65965089436714193438302656806399295492),(472,2040039),(473,631417127703420359565138993200),(474,4362240008),(475,140202094542912),(478,3911124121526621863942),(480,119687567288493311418531906),(481,8523409191831235911884),(482,1035946675980648582),(485,262472305868950137101928120336),(486,33551455035463848864268334),(487,436900846203305999),(490,12839492374438441771036),(491,1044941227563221032),(492,15053020595190753755202),(493,127005405282344),(494,218257487486985),(495,5704589341),(496,8302007727800557142149),(497,68723436593172),(498,1035951067718557792),(499,299613529841725471283082502164),(500,1787985682753929225),(501,722988418740655753939327975428),(502,4021840609816753848364),(505,309517049934530476161894809632),(507,138552828133500),(510,14942340134597256822816),(511,32946918338680239438708780),(512,110621361619237330831917126),(513,140201960611945),(514,309517049787042104611669819408),(515,15638241320),(516,172884213733463819398723349341585698930732),(517,4686036001857030864941),(518,963886875604164694),(519,1013431975707943069),(520,128108608659496),(521,15638257704),(522,139103656943721),(523,9150598491985956544632),(525,4095636590562067726380),(526,38388006927186405009727496),(528,1008875592609431616),(529,68725987041312),(530,1148524020536459421),(531,32038969482774016138862596),(532,1144045712428376238),(533,563003285440143392),(534,140202766508128),(535,3911007016939986165764),(536,6510313489),(537,218257487446025),(541,1139534415010627648),(543,139103254118496),(544,563003284902903825),(547,722987209740900535980469157892),(548,105007722962973),(550,9408979011457327562780),(556,9408848389469840867381),(558,1148557008301695191),(559,76168082578369572420198453),(561,77077285700259723715452976),(562,42373807874508203947535742436324671541),(563,77078356079872830333550620),(565,42373442543525871189116045749419245621),(566,9408875429215721939150),(568,218257487486980),(573,563017030409134125),(574,9298185902040550121492),(575,631424381922875744841203294249),(576,8322187331),(578,68009198652316040866054301),(580,17282032914403956932462165568325222404),(581,1135012667737473111),(582,1148544363716608215),(583,66525151658025),(584,1044962121573064870),(588,68725651234869),(598,14757823148216879308818),(599,4501505510174121058354),(600,126453501706262),(602,68725986730013),(603,1134975282932621397),(604,999920078253678749),(615,53331481591837),(619,1144039658134085701),(620,2150173130585465956269840052797468),(621,118478567708927282362253318),(622,1148541614467416226),(624,138551350878261),(626,20771337609740637238386359704343642144),(627,127558852731015),(630,1139534415615606868),(665,1144037465621504206),(676,2751701012),(678,468430990793383983),(679,9371959417022582866041),(681,1139547059529613432),(691,32040297616812779986280454),(693,2072628),(710,8523620432),(724,56630687858729),(731,68913383840948738905874473),(738,163422896224259110650398244873),(741,66527634972742),(742,572025876515299360),(743,3837161480654375944197),(744,68726724976693),(760,572008835024666671),(761,38388006918186353922916405),(762,1648386740299874350),(765,1044962121103048879),(769,68010121097625910757654649),(770,8191322699826899189768),(771,32039854985043497655132164),(773,5839003689),(774,454896551270432809),(776,106113745027124),(793,1876020),(796,138552827412532),(801,12953419926),(811,105561505751093),(815,257511175171498902040569094152),(826,1751936540138848260),(829,1787965337157812228),(831,1751958533056086060),(832,1823994134176776196),(833,1842008532686258180),(834,29139004432392),(835,68725584339004),(836,4612100396325907177492),(838,3252501),(840,32038674249289998237229062),(841,3318043),(844,3252517),(850,3252519),(851,414377898989232148),(852,3350823),(853,1769972931565568044),(854,1787960941393371154),(855,1783483730447679532),(856,1744948),(857,1819512527466643500),(858,1842030525603495980),(862,68723839295520),(863,3350833),(865,468396903785209861),(866,14499618272979467206722),(867,1071986468787331217),(868,563005482315620381),(870,468400752277233669),(871,3726535066004918345748),(875,3318085),(880,14942340130748496445506),(881,14429765779),(882,14610298737421724516418),(883,4575283464424686755886),(884,314474552821518694062750154812),(885,3318097),(886,490925348289355796),(889,3318109),(890,17614380552460606341468262458105921544),(893,139103657705574),(894,572025875709927444),(897,954848891298914397),(906,262468980437430415491586138144),(918,2109623158496576760461501847879684),(925,69827377619015),(930,118210453405843),(932,139103255052384),(942,262470492037476332792856092678),(946,68726255427661),(948,9408974512256620175567),(949,46733606740021),(950,55531042111529),(952,1139534415481471191),(956,66498890031614532596768916),(958,53332622876701),(960,436895897461628969),(962,968382232652865668),(964,8523595835),(965,1013430876934693071),(966,38387158331941711203450884),(968,3837377668281373466665),(971,138555176222816),(985,563003284097843253),(989,15089999660526313381934),(990,8412670166289969750057),(991,563017029805056045),(992,2150175605558739445819580080193558),(993,8412417905886226620444),(995,1134992876326264853),(996,8265096163674661756969),(997,9187505492574142373929),(1000,56823350899569048402034740),(1001,2039860),(1003,2150098844208105591415721020260358),(1010,1783483730917580844),(1017,116556286443604),(1019,8412679115216517505065),(1024,1148544363515281623),(1025,14647106646730057334788),(1026,69823350874141),(1027,1026879545892315177),(1033,22542136090629),(1039,46733606690833),(1047,572024229798355023),(1054,9371972926716181389353),(1065,2150183033198864486649485104529412),(1072,563017027187785773),(1074,6375858196),(1082,69827377741886),(1083,51682885672982),(1085,1139534415682797773),(1086,4362256401),(1088,46733271195701),(1091,66498963579883003948712076),(1092,51682885394454),(1094,69827377725500),(1099,1013428677172764817),(1104,1116998268757925908),(1105,17114652862),(1106,1013431976714281105),(1107,8486529217774857560160),(1108,1013431976446238880),(1113,139104864895060),(1114,16979525716),(1115,562985690569449504),(1116,14647012061239996211204),(1117,262470492037476332793191841836),(1121,8322187316),(1125,140200551743650),(1126,3556950021),(1131,9150233644883486515220),(1132,8523538497),(1134,572025878662783005),(1135,869299194304897169),(1136,69825498677313),(1138,69823350833184),(1139,69825498456112),(1140,4021858611570007154696),(1141,2150190453584585897409895756611588),(1143,1135033558257049705),(1144,8560329672983143260247),(1146,4464575992129231691817),(1149,3837377660034230853670),(1150,126457663250599),(1151,436895897461628957),(1152,90713266470932),(1153,563000536660975669),(1154,572025878327337013),(1156,106113745027229),(1157,6510329873),(1158,69825498185745),(1160,1026926273861558336),(1162,562985691106377760),(1163,563000535318700052),(1164,136904768749782),(1166,10805239816),(1168,10133700616),(1170,55528894308390),(1172,563003286044237856),(1173,85767611654165),(1174,17114521807),(1175,12886081569),(1176,55531511914516),(1177,106115489833105),(1178,8412580039323250327572),(1179,13356220551),(1180,6509895700),(1181,55531041947701),(1182,69827377504309),(1183,572025879132758024),(1184,631419546145666184945985667229),(1186,69825498677280),(1187,544991085953859592),(1190,4612231009513811648564),(1191,3837377684776531107872),(1192,1008859098793811989),(1197,46733271146501),(1199,1148541614735728785),(1201,9194176532),(1202,382843355278901268),(1203,46732801359908),(1204,71333560125763489279221905),(1206,69825297104947),(1208,5839003668),(1209,13355458647),(1212,53332153114677),(1213,17114710209),(1214,1787975785739788305),(1216,468430988847120391),(1217,122602056810528),(1220,17114652865),(1221,2751725590),(1223,1071984270166900942),(1224,62870636653085369849487502),(1225,3557007377),(1227,29139205799955),(1228,139103254085719),(1229,454896551270359060),(1231,69827377766465),(1232,69825297096763),(1233,1040437078246555688),(1236,53332488675393),(1237,1139538262832316561),(1238,53332085735465),(1239,6510313559),(1240,454892702644117512),(1241,9408956494009484279928),(1242,562997787881807901),(1243,8523669591),(1246,4058752127208035762198),(1247,314474552710721136029979852844),(1248,562996688168656916),(1251,1013430327178879174),(1252,468429892288282644),(1253,1117010915222388856),(1255,140202833797310),(1256,140202833797313),(1257,140203706245335),(1259,8302034751048125751441),(1260,869298643609600157),(1261,9150598488138068492316),(1262,8412580035474758303764),(1264,262468980437398880948345708576),(1265,314470321470415540720478142508),(1266,1116998820997038176),(1269,572025879132741702),(1270,869291495978696861),(1276,2150173129678587110607332194140201),(1277,105011884302430),(1278,1144052858179518559),(1279,56631157776406),(1280,2150158270771006118245676999884844),(1283,69827377872919),(1285,56630687973398),(1286,1067410293070250052),(1287,17114652894),(1290,1135032458745126981),(1291,6912925715),(1293,8302030241949530955840),(1294,6308945990),(1295,11141300287),(1296,91267988701235),(1297,140199276593302),(1299,5838905373),(1300,1026937271394050132),(1301,69827377684545),(1302,17114341526),(1303,139101174251680),(1304,1139516821281816738),(1305,1044962118283944007),(1306,69827377872958),(1307,17114579007),(1308,2576128488644199574254043720392736),(1309,6912925781),(1310,1148541614803321039),(1315,69827377741871),(1316,1139534415682314385),(1318,10805764104),(1321,55531511914525),(1324,382843355748802580),(1326,29139809861637),(1330,17114603727),(1332,572010485097168925),(1336,57177826205732),(1337,5704515603),(1339,307041168527758110209454997532),(1340,3557064723),(1341,1176501089039917271056484411686916),(1343,2515281262251981731508037960089628),(1345,495453140528414807),(1349,1787975785739788320),(1351,1144032512986611838),(1360,69827176046639),(1362,69825296998447),(1364,54432000286740),(1366,572025876515348512),(1367,37480722203628425615786028),(1370,20251647521559262446026768),(1371,32038895664264827462058000),(1372,3984965149810598518789),(1373,262472305868950137102397882384),(1374,1787965338097467410),(1375,2211045119104011747347490360803356),(1376,2751725588),(1378,14905446628855839596585),(1380,119688268305299409180672066),(1381,69825297129531),(1382,17114579137),(1387,37782953708079925550268453),(1390,68725651284027),(1391,468430992672219143),(1393,468430992873758767),(1394,46731995906053),(1395,486445391383175204),(1400,292758717542432797),(1401,1639378441399312433),(1403,68726255476821),(1407,1035907085978312785),(1408,743153319124181060),(1414,140203236507838),(1415,1144030860094988372),(1419,1148557006959034525),(1420,1144020420103487504),(1422,69826370846779),(1423,123314344747337198137344066),(1425,571992890025566240),(1426,15571148975),(1428,140202632118434),(1432,103908211408928),(1433,1148544911525945506),(1435,9150584978438899138680),(1439,1148539963723579554),(1440,57181383213061),(1441,53332488609824),(1443,122408425186410819356295234),(1445,123153624596532),(1446,52231030439944),(1447,563003286044024861),(1452,69825901322327),(1454,106115489857681),(1456,69827377872990),(1458,3837377666631099293704),(1462,3837386693622905561120),(1464,563007134804754509),(1467,6510207008),(1468,10404369013426366930965),(1472,2150158273189152981948456065581074),(1473,6979977283),(1479,563017030878896181),(1480,436900846606229533),(1481,122607224676495),(1483,69827377766429),(1485,119687567256963715040862274),(1487,495453140528414799),(1493,53332153073729),(1494,130857722839121),(1496,140202296926398),(1497,140202296926401),(1499,262471701406067351385574752260),(1500,468430992672366599),(1503,572025879535558743),(1510,12952707139),(1511,5704802357),(1512,69827377520690),(1513,68725986992195),(1514,55531041890345),(1515,53329870954518),(1516,140202632265903),(1517,1013431976714305681),(1519,47834460635158),(1521,69825498636355),(1522,5839020054),(1523,140202833731774),(1525,8120721449),(1527,1148541614467752086),(1532,53330676531248),(1537,1148545463832068262),(1538,572025876313808919),(1539,9408852908468806017232),(1541,6979870728),(1544,7563957791726800871560),(1549,1117020816129425449),(1552,53330676531260),(1554,8302034749398522790045),(1555,1139538264443093156),(1561,563003285440069692),(1563,140203705860258),(1568,563000534513369133),(1570,563003286044188737),(1574,1013431975707672733),(1579,10804862996),(1581,35736074240020),(1582,68723839320093),(1586,91263827615773),(1592,8523726935),(1594,6510329936),(1595,114905475432480),(1596,53330676514864),(1597,136904768757975),(1599,55531511914549),(1600,745559),(1602,544991085618315332),(1603,5839003656),(1604,53332622811168),(1605,17046528094),(1611,136349106503689),(1613,1134986279256858705),(1616,32039855016569794759639046),(1620,46732801286166),(1621,116558701961237),(1624,110621398427152135985020977),(1625,68725181423645),(1627,5839167517),(1628,8523538514),(1632,3837242549296160636935),(1633,46732801130504),(1634,1013430876934512785),(1636,69827377856604),(1637,238715522013962260),(1643,123616465476733269268643844),(1646,110016861721360227189096492),(1649,47834460594229),(1650,8523358256),(1651,4362584112),(1658,1639370194458083389),(1659,3800484196078147936288),(1660,563003285440045109),(1661,69827377356839),(1665,1035949974583173326),(1667,463926292661051433),(1669,68726724984883),(1673,57180980633668),(1675,140200685994144),(1678,88859885128367218314510359),(1682,14905446628856040955950),(1686,106115691282594),(1689,9371648620262064889941),(1692,9372080965826292457557),(1694,1842018981268070406),(1700,2576121063724932449364843182899244),(1705,123708011462813),(1706,1116978477548609557),(1708,2535563671855448907461402672087084),(1710,68725986926624),(1713,1008892084881104917),(1716,869298093988085922),(1720,1148557009107083426),(1722,1035933475532513344),(1724,139104864895028),(1727,76471494534826903252738116),(1729,35736879530001),(1730,140203236532443),(1732,122608030015634),(1733,1148538315932745878),(1735,4362240017),(1740,9371981942711529709673),(1741,126459139006569),(1752,727940178934488086356751859717),(1754,66498779238544706290983045),(1756,2515276312909971341079932716826660),(1757,292763115857379348),(1762,47833252274185),(1764,10804707336),(1766,262470492037476332791446781956),(1767,3557007368),(1770,292768063793995808),(1771,571992889958408224),(1773,69826371108911),(1775,1842008535035191302),(1779,6913007703),(1781,1026926276277772352),(1782,1463717712080592900),(1784,35738289086493),(1787,139653010145313),(1788,8191322699826899263520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755665 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x332c41b81ed11f5 0x97c31780eb0256 0x10844208071089a 0x21945e7846b08b2) (w 0x78c018803901ce 0x7f41db84030cba 0x5a2075c3230766 0xc40fe80270c5e)) (q (w 0xecc075825f9696 0x3114211820c81d7 0xbc43598bd30856 0x26a40f1817306a6) (w 0x3ac26483250652 0xd4c17881d4841b 0x8340b6883b0fea 0xf020eac0eb0062))) (q (q (w 0x2a2c0d6842b0846 0x78c0188bd302de 0x3ac1d9c479041b 0x21dc0a9839681d7) (w 0x75407583b70a16 0xe5e21687dc81d7 0xfb2075c1d501d6 0x337461941d587f2)) (q (w 0x134c1f643c18992 0x3aa226c6550ca6 0x5b454544598616 0xc422c87f10fca) (w 0x1166075803503c6 0x14a4235cacd0fd1 0xd418583b68967 0xd2a185c0eb08b2)))) (q (q (q (w 0x15ac58b88291256 0x2ca417d83b70c5e 0xbc403442fb845a 0x273c1db82fb07ee) (w 0xc8c07580350616 0x3ae67380698072 0x5a601881691081 0x7a2020c0410fb9)) (q (w 0x228c020807180e2 0x10601c825f02d2 0x3ac02083b30fb9 0x5a41d9842c82d3) (w 0x1fa20b4c0eb0082 0xbcc23242fb8672 0x18bc19c825f0072 0xce40cc425f85f6))) (q (q (w 0xc4075825f84be 0x24c126416982d2 0x464106424d8bc2 0x5a46738397041b) (w 0x2fe4413416980d2 0x4640348169076e 0x195411c865080d3 0x18bc3de856a82d3)) (q (w 0x8e601884b313a2 0xeda119c2330fc1 0x1a40758119139e 0xce4294823285e7) (w 0x3282119c1750472 0x37e4539848f0872 0x362c395892f0732 0x286c00888a5094a))))) (q (q (q (q (w 0x4641db80310a52 0x30c0d183188617 0x137401882330282 0xe408c83b700d2) (w 0x1d2a034c2f301d6 0x3ac018806907be 0x1a620182f30672 0xd1c19283fd0d65)) (q (w 0x2f3c13c827303c6 0xbce1fe839281d7 0xc45e7811903c6 0x664075831982e6) (w 0xc403483430232 0x30cc56e81d48697 0x75617684c9046a 0xffc0f7839d078d))) (q (q (w 0x2b74056827b07f6 0x1a1c5e782790596 0x18645dc40ad85da 0x2b4357844d075e) (w 0x256c5e7827904e6 0x15940ea883905da 0xbca056c27904e6 0xd2a0eacbcf02e6)) (q (w 0x1a408c81e3015a 0xf3c0af40ad8062 0x15ac25b415f8a1e 0x664056811903c6) (w 0x422056c0310686 0xd242158547086e 0x19fc35a87070782 0x4265e984c915ba)))) (q (q (q (w 0x1fd411ac6bd13c1 0x9cc13c81090597 0x5b403480310aca 0x2b608c81e3015a) (w 0xecc020862f05f5 0x2b60568397015a 0x36e2179c4671099 0x1e4431082a1070a)) (q (w 0xc621a5c1ab0c1a 0x9cc18cc34b068a 0x23fc17980690062 0xc40cc80270072) (w 0xd161a180ad0232 0x8d21c2c1190b6d 0xc43fa827904e6 0xd141c2816d00d2))) (q (q (w 0x2b408c81e30062 0xc412f8040815b 0x1041d983968083 0x341c2b540ad815a) (w 0xc41fb862f0412 0x4242b285b68413 0x209c13982790412 0x78c05683b71056)) (q (w 0x16c403480310232 0x3ac0ea40ad8062 0x4640f180690c66 0xcd439b40eb8062) (w 0x442f18613089e 0x9c4018892d13a6 0x2132084c5f700d2 0x2b413f81090632)))))) (q (q (q (q (q (w 0x1a4018827301d6 0x3ac08c8031004e 0x9f419a88288213 0xc4075810907ee) (w 0x1041db40eb8232 0x3ac0cc40418232 0x10601880410686 0x20ec16540eb841a)) (q (w 0x1a40b6827904e6 0x197421080310082 0x16c407580ad0af6 0x229410d40418062) (w 0x2b6294862f0e7e 0x117422f84e305ad 0x18ec23f80ad0976 0x1a4018827f04e2))) (q (q (w 0x2b601c804109ba 0x2b41798449139d 0x2132056c0410072 0x5d4056856b0c66) (w 0x18bc1fb40ad8082 0x10401a80ad1052 0x63c6838856815b 0x3ae139834b05b6)) (q (w 0x159409c8c1b0095 0x215c39f84510097 0xe431d80eb0ad6 0x1a4018827f04e2) (w 0x14a45078041015a 0x1dac2b540ad8082 0xfdc0b68a8b0d5e 0x9cc13c80ad0fe2)))) (q (q (q (w 0xd40f1803100d2 0x8e41db40ad8082 0x2b2075c041006a 0x8d2056c0eb0806) (w 0x9cc0568beb02da 0xd40f1803104f2 0x273a075c04100d2 0x112c02541098466)) (q (w 0x42c319830b0fbe 0x27c3a582d9020a 0x1374566847f0fc2 0x1a413880390c76) (w 0x42403e81e30a52 0x3ac01a83b70062 0x2b3439541098082 0x66650d88a4831f))) (q (q (w 0x3841f38aa9173d 0x17ac0cc874b09aa 0x1f8402587df0622 0x114426e8acd08fe) (w 0xe431d8109031e 0x14a4056806904e2 0xd41db803103c6 0xeda025c04101d6)) (q (w 0x3ac020803502ea 0x1042d8804a8083 0x5cc1ad40418062 0x19bc22487508097) (w 0x1a601c80470ad6 0x109c3f2806b0251 0xa44056c0d700d7 0x207452e87b3029a))))) (q (q (q (q (w 0xc403488230fda 0x109a070c0410306 0x1cc21340eb8d9a 0x26b2084c12b024a) (w 0x1cc238418f88f2 0x63a039c12b024a 0x26b2070c03101c2 0x208c07083230f66)) (q (w 0x10423c881700d2 0x33dc50040698062 0x37c457884c115c6 0x18bc3a8881902fa) (w 0xe441180470ad6 0x5cc01887ed103a 0x2b2070c041102e 0x22dc0c7810914ba))) (q (q (w 0x2de403940ad82e6 0x22ec357869302be 0x2b41a88273158a 0x2d3c21186bd116e) (w 0x5cc2a18c8901c2 0x1fb440e806909fe 0x10440d88170062 0x206c40e80a480d3)) (q (w 0x1040348817102a 0x2eac1458bac80d3 0x232c0c285e50e62 0xe4191833d0cd2) (w 0x37c4023875080e7 0x19ac1918073102a 0x17dc01c856b1146 0x296192813480e7)))) (q (q (q (w 0xbb41a783231619 0x205c03480731046 0x205c0b980410062 0xc440b89ad0082) (w 0x322401040ad8082 0x205c3f6881d05ce 0x2b6056816d0082 0xbb43f6881d0095)) (q (w 0x1cc4118041102e 0x104018881700d2 0x1a64d680308097 0x1a43f6881d0041) (w 0x5b46448041102e 0x205c05684ff0096 0x9cc37340218082 0x18343a882a102ce))) (q (q (w 0xfe432d82db063a 0x23d40d58ae70ba6 0x2994276862f1032 0x8402080391046) (w 0xc035404b8062 0x24541a78a5d04e6 0x1043f6881d02da 0x137411682ed0062)) (q (w 0x206c02580210072 0x7bc48a40038082 0x434643816d039a 0x12c01887ed05da) (w 0x206c0018041102a 0x3ac16c40038082 0x12e13f82cf1b06 0x257c626847f0021))))))) (q (q (q (q (q (q (w 0x422034c2950312 0x3174409806b01aa 0x12c39880690ea2 0x22dc3f6881d0c76) (w 0xc2b5816d1046 0xe459480310082 0x320405740038042 0x205430183ef021a)) (q (w 0x13fc29585290a4a 0x207440d816d0006 0x196a001c0210082 0x13b4008801b03fe) (w 0x29944518d71186e 0x205200dcd850bee 0xc450785290c16 0x16c402080210006))) (q (q (w 0x332c0f640038062 0x6740b788130256 0x20642f587511956 0xe4317866d008e) (w 0xc440b87ed103a 0x10400187d90672 0x2ddc6ae86068043 0x12e0b784231316)) (q (w 0x208c035c16f14ba 0x205c3f6881d0042 0x2932010c0310082 0x843088a2d00fa) (w 0xc3ec881b0072 0x206c11b80310082 0x25ec3ec40218082 0x842fb80410006)))) (q (q (q (w 0x58c6558ac08043 0xc0c27f88a9081e 0x12841d0837b028a 0x112c10f89d1102a) (w 0x4dc5f3801107de 0x18ec40d85a70672 0xc43ec87ed103a 0x262402080030042)) (q (w 0xe02080030fb2 0xe641dd89210929 0xc603c85c48043 0x1d43408d25006d) (w 0x494095810b020e 0x4ac16480399b76 0x3c00a80fc8083 0x2f5c3b0400f8032))) (q (q (w 0x6621983c6802b 0x10ca039c1130a8d 0x12543028105132e 0x25a2056c3990042) (w 0x114c25a806513b2 0xa3c307831f0bfa 0x16746cd85e1037a 0xc1f2863111de)) (q (w 0x3c59f82190532 0x2be31a800280cb 0x37401087130801 0x2db44a7803900e6) (w 0x2bc1798561074e 0x78c230865d0386 0x18c45bb880d08f2 0x5bc235800f0006))))) (q (q (q (q (w 0x86001863110ae 0x11042218b830149 0x15941b486b90502 0xd3c129847903c6) (w 0x1ce0a682ed06a6 0xbb40a684e506a5 0x66c35e869081c3 0xdb400287fd0ff2)) (q (w 0x11e40f1836081d7 0x94c0a6807301d6 0x5b41768353069e 0x1ce010847903c6) (w 0x3ae10583ff0ba1 0x2cfc19c831306bd 0x1f7c3ab81098532 0x197405780ad0802))) (q (q (w 0x1b1438986e5096a 0x357423c81e316ee 0x2b6007816f0846 0x3c3f081090eb1) (w 0x2b456687d4815f 0x8403984b5015e 0x109c01881288043 0xe40a680e301ae)) (q (w 0xbb448a834f04a6 0x2b63ee807382da 0x8421687f51082 0x11e40f180030c62) (w 0x4546ba4021854e 0x23bc1f285ab00ca 0x11e40f180030c62 0x842ce82970042)))) (q (q (q (w 0x1232010c0030d62 0x84032c49702ea 0x197c56040218006 0xb7435740af80fa) (w 0x9cc13c842f08e2 0x60c4c58a5d015e 0x2fac23c81e30fd2 0x8404e80210b62)) (q (w 0x1aa057c0030c62 0x2fac23c810983c6 0x80a057c021015e 0x1fd441d811382da) (w 0x8421687dd05da 0xc31880af1082 0x4563588002815f 0x10d42ae40af815e))) (q (q (w 0x1f4094837b02c6 0x2fbc08284970042 0x2bc00182250732 0x2be31880028043) (w 0x1c2c2318af30ae1 0x189433d82a90556 0x18d44268561074e 0x38c06b84ab0952)) (q (w 0x2ddc2a1804114fe 0x118447788570a8a 0x13fc0b9880d0006 0x10601085291082) (w 0x11e40f181c3054e 0x27640d84135815e 0xbec19b833303d2 0x2bc42081350fd2)))))) (q (q (q (q (q (w 0x1ac400780210a52 0x14a421640af8006 0xca455a41358042 0x30841a986bd029a) (w 0x46a070c2ed01c2 0x4ac09480d70216 0x22e4219411b82de 0x1f54372811b00ea)) (q (w 0x242c5bb842301c2 0x13fc00883ef02de 0x2bc010852f0a5a 0x2b2070c47903c6) (w 0x8429480e10fea 0x2b623c81e3015e 0x35c37284330235 0x12d43a6829116ee))) (q (q (w 0xccc0b189d91252 0xa6468b835f026a 0x11e40f180ad0672 0x14b400883ef09fe) (w 0x3c05780210a5e 0x1fa2056c0030d62 0x2760018631013a 0x42c0d5857b0e59)) (q (w 0x1f404e884d0082 0x37c52e898b17d6 0x1384560863501ae 0xc31880ad0b62) (w 0x2fac31884e10096 0x10600180ad14ba 0x1041a181090139 0x1060568beb08f2)))) (q (q (q (w 0x5bc0208635004d 0x106056800308f2 0x20dc0d086311081 0x4a452e80d70c6a) (w 0x1fd441d80031582 0x10405685b100fa 0xe5a025c0210a52 0x14a4020804b02da)) (q (w 0x300a010c1150042 0x31c097404183be 0x27669988248097 0x151421b83bf039d) (w 0x84431815a815b 0x322c05640af979e 0x1b405780ad8a22 0x39c11d812b00ea))) (q (q (w 0x8458780af8042 0x840f58824818f 0x2182070c7ed103a 0x46c1f984330546) (w 0x21d425f825d0dca 0x28bc411863f16c2 0x32243f6881d036e 0x3c2a284370a86)) (q (w 0x45618b88de8213 0x3843ec81870211 0x2094063890b0e62 0xef2057c021015e) (w 0x2b4431809d1686 0x4ac03a806d0476 0x27605780211956 0x32ac5eb813b0255))))) (q (q (q (q (w 0x209440e87ed0ea2 0x2760578021013a 0x272056c9a11101 0x76c518409d82de) (w 0x31e50f896c815f 0x22ea070c1a505fd 0xaca084c9e31bb6 0x3522070c2b101c2)) (q (w 0x60c0dd834f05d2 0x12e02581608237 0x309a097c50d0be1 0x212c1bb81a3080e) (w 0x39c49d8a59056a 0x22ec5a380c4826b 0x6ec1a782e91a4a 0x39c404885b065a))) (q (q (w 0x46c6588350818b 0x31419580e70a22 0x1b8438c804710d2 0x131c313885b1012) (w 0xcac097800f097a 0x189c0238869018a 0x5cc00784bd098e 0xd640c940c59166)) (q (w 0x312005c00b0152 0x132c45940c58c4e 0x31631380c50ebe 0x2c133826b0589) (w 0xa6c2278081016a 0x3404b88870326 0x25e19187b28017 0x3441158c770131)))) (q (q (q (w 0xb140ed81dd01fa 0x11d4239800b012e 0x13fc0c185350686 0x121c297852d0722) (w 0x1eca005c867001e 0x13443af800b146e 0x31443384c91042 0x24dc1e2400b8976)) (q (w 0x14bc1b989cb0926 0x17f433940979002 0xc8c04b8b3706e6 0x1d7c00587b31002) (w 0x132426888691042 0x21a415380c510ce 0x2e062886703f6 0x18f43d983231761))) (q (q (w 0x132431588250602 0x2aba04bc1fb0016 0x39c6dd813916ee 0x2034314884d0306) (w 0x131c25e83b110ae 0x2c04b862b1046 0x60c052400b818a 0x31e204bc7b30652)) (q (w 0x25e176809704f2 0x25a04cc80910b6 0x264315881d0fda 0x25e00584c9099a) (w 0x26604b863110cd 0x2c04c87811041 0x18ac31388228133 0x2c3c080970132)))))))) (q (q (q (q (q (q (q (w 0x25e31888188017 0x4444b807b0e61 0x20640d585a30192 0x205c314849b05fa) (w 0x205a03dc62b0fe6 0xc04315809998f6 0x1ee00584bb00f6 0x20da052cbd5106d)) (q (w 0x20e43cb8629033e 0x2c03d86270762 0x1d040738d82818b 0x301c2af81630b9a) (w 0x324008844b112e 0x1e5c24d84bb05fa 0x31403d800b0c4e 0x46e24d829280f7))) (q (q (w 0x206203dc0c500f6 0x32ac08d86290d9e 0x31631588170ea2 0x1354097c6270f2d) (w 0x266c3ab41378eaa 0x4bc26a82ed0c52 0x31409b811b1256 0x219a03dc07b0016)) (q (w 0x208431880c5927a 0x283c236411b80f6 0x21a4097c529147a 0x208424b84bb0236) (w 0x46e005807b107e 0x4de434852900c9 0x258a080c0e70201 0xa6c02c8c1102da)))) (q (q (q (w 0x207c39e8a490312 0x406080805981ce 0x1ec08d800b107e 0x1cf2062c07b018a) (w 0x21a429488a5103e 0x20fc25d811b018a 0x21a2062c07b0016 0x1d7c1758529056e)) (q (w 0x37c10e8ac08237 0x1ec062813b8ebe 0x1dc43c5801082b7 0x20143af415f90f6) (w 0x194434807b018a 0x57c43384d51042 0x20fc062811b0ebe 0x19625d807b0016))) (q (q (w 0x1354175813510cd 0x56c03284971042 0x2c41f80c50ebe 0x13243f4400b80f6) (w 0x132405240658fba 0x1943ec407b853e 0x58c486873080cb 0x205c0ae8909050e)) (q (w 0x31600780a580ca 0x1ee062862900f5 0x296007800b0149 0x168414380b10e7d) (w 0x132442b884d142a 0x2c600783b102ba 0x183c30b81db0851 0x4e40d185d30402))))) (q (q (q (q (w 0x168418082991392 0x18a441b83b11072 0x18a405280b112a2 0x18ac313806500f6) (w 0x19203dc65d0016 0x10940f440a58c56 0xa7c26488250163 0x3c0ae83b10c52)) (q (w 0x46e69c8824818b 0x56e1ce83a50eb9 0x7a2062c62b0189 0xa64314815f9282) (w 0x46c1d8815d0602 0x294062862b001e 0x29603d800b0c4e 0x3c0738c571211))) (q (q (w 0xc0414c815e818b 0x31400786290762 0x4c440b84d50eaa 0x1f7442186270f2e) (w 0x1ee005807b014a 0x35a2052c02d0711 0x3c18a83170532 0x34b408a88d6818b)) (q (w 0x39c25d8315018a 0x18c441084cb0ebe 0x2c03d87e7107e 0x3c14340c5801e) (w 0x454485873c822b 0x2c3f38511107e 0x20fc43384d10ebe 0x52208dc07b018a)))) (q (q (q (w 0x36d404783051b12 0x3607b800d030e 0x219c26880b10ebd 0x21a419b883f018a) (w 0x1ec00587e70236 0x14c042408f801e 0x341ca8095016e 0x110c39e8187053a)) (q (w 0x13fc1c88c75086a 0x23c00587e7159a 0x46c43484d10ebe 0x31443384c91042) (w 0x3603d84bb107e 0x354a029c3810141 0x325c6e7407b801e 0x13544108497198a))) (q (q (w 0x12ec01788670ebe 0x1ec00587e7001a 0x216006800b0fce 0x3c4f6828d1a59) (w 0x32ac62b8292811f 0x112c2af818b0c56 0x126c17e80c90022 0x28625d8085001a)) (q (w 0xa4c058c62b0f79 0x21424d86290142 0xd7a005c00b001a 0x3600782bd015e) (w 0xc540ca85331a05 0x212a042c00f1a5a 0x20410384071262 0x3451889cb03b6)))))) (q (q (q (q (q (w 0x2084251808506be 0x28bc14c81910c62 0x1c60078071001e 0x2e4c22780910169) (w 0x272c0408acd0722 0xce419081910582 0xa645cb88691a2e 0x37c41f807110ce)) (q (w 0xca038c00b0ebe 0x28bc100819100fe 0x104c14c81df07b6 0x219a03fc071001e) (w 0xcdc434807f11ba 0x1c641f875f00e2 0x1be007833700dd 0x1fe0b7800b1289))) (q (q (w 0x20fc038806f10d2 0x133c0f08b1e80df 0x1d408386830a86 0x2c62d812b008a) (w 0x37c0c1880910b6 0x20fc037875f0fce 0x1c603f883e808b 0x2af203fc00b122d)) (q (w 0x108c3d986e502b2 0x60c2a18d5d03c2 0x1fc042c0d70103 0x1c4434804710ce) (w 0x1f9c404885b0016 0x1bc022800f107e 0x20fc0bc8ac1008b 0x20fa023c75f01be)))) (q (q (q (w 0x7d2037c0451272 0x260c5ec4071956e 0x10c439e88df13b2 0x5bc13188690672) (w 0x20fc00787e70016 0x18c4040886680ff 0x1fc404885b0016 0x20fc023806f01ae)) (q (w 0x115c1bc83fe808f 0x1be234846f0ca2 0x208441f80e90089 0x9ec13a4045808e) (w 0x11c40d5807d1362 0x3c115404781c6 0x206007830880ff 0x1842048c00f13b1))) (q (q (w 0x3c59940a1801e 0x2d60078a2e815f 0x1e12062c00f1a59 0x3c26e40c9801e) (w 0x46e007831a81ef 0x1212098c00f0509 0x3c1864149801e 0x57e0078a2282b3)) (q (w 0x2232007c00f0035 0x219c17c801b8016 0x1d7c02287e7005e 0x58602287e700f6) (w 0x2ec05b826f0d8d 0xd9406282470492 0x2de228818d16ba 0x1140b089d110d1))))) (q (q (q (q (w 0x68c12641618fce 0x188c46f8967018a 0x39c353846905b6 0x5ce481882082cf) (w 0x4d631a81351041 0x5843af82eb0035 0x5cc00dc045026e 0xbac005813510ce)) (q (w 0x219a09ac1610ebe 0x294c41088b50036 0x2c3af81351096 0x18c402c88208037) (w 0x21a202cc161008a 0x125c277812f111a 0x58417680450016 0x164097c86702e6))) (q (q (w 0x6e0b0800b0036 0x6e00d813b02c1 0x11431881011041 0x6c097801b02c2) (w 0x7d200dc1610016 0x24c2022c1d303ae 0x4c202cc81712a2 0x1faa047c18b011e)) (q (w 0x213a080c8251206 0x31fc412412f84c6 0x18a4315812f04c6 0x20da097c00b0036) (w 0xa4c315849b00b2 0x6c0058629025e 0x4c65d9829280b3 0x1f6407386291269)))) (q (q (q (w 0x2c02c862b0262 0x2f5440d40598036 0x18ac00d4131908a 0x3a60748818826b) (w 0x3a45ea82631049 0x164005862b0c52 0x1f2441b40e98036 0x1ec3648750826f)) (q (w 0x1a243e1413b9032 0x48c09d80e700f6 0x16f43158137005e 0x18a463d81368247) (w 0x2c07481230c56 0x2c2074c0590036 0x6c07480b18c52 0x11c4c540e980b2))) (q (q (w 0x206408a816f0e62 0x24e40738cab0fda 0x11e4314829f03c6 0x6c02c81350c4e) (w 0x18a410987ca808f 0x3a402c801b008e 0x11e00d80590162 0x40202cc8e110d5)) (q (w 0xd0c313805903f6 0x24143cb40598c56 0x33e4073847c8163 0x240c180809881d3) (w 0x16431586270f2e 0x20f431380b080b3 0x164314812f026a 0x166023800b0036))))))) (q (q (q (q (q (q (w 0x1fb44118085122d 0x189c074847903c6 0x6c023862b0c52 0x254435340858016) (w 0x1e5c1768213102e 0x2c042862b0c4e 0x2e00d8059008e 0x6e0ef84110b29)) (q (w 0x2c41883431141 0x1662fd8148808f 0x20c428582bb10a9 0x23c443440858016) (w 0x1f9c20981df059a 0x262c0058831010a 0x2c418816f021a 0x2c51388308133))) (q (q (w 0x1f9c04c89e48163 0x31204cc0b10ebe 0x16cc02c86170bc2 0x1f41d1872c80b3) (w 0x77c10040b18b5e 0x4ac219821081d3 0x216042883e8203 0x24a43e084cd1351)) (q (w 0x10c433810d0a16 0x20c442d8809010a 0x26441f81830016 0x219c0fe88b48087) (w 0x11a042c00b1062 0x11e04c875f01be 0x262091cc250941 0x4be0058831190e)))) (q (q (q (w 0x212091c1230ab9 0x48a042c099127a 0x11c0c48c111366 0x114414d808510d2) (w 0x4bc0338c9700fa 0x2a2021c00b0086 0x8f404989910176 0x11e0a781c10446)) (q (w 0x10a042c6271065 0x2c40a80938c56 0x18a40cf88288133 0x21404c83b11056) (w 0x246204cc0430016 0x2a600580430602 0x127405dc62900ad 0x2a4021800b0526))) (q (q (w 0x1d6409c87568153 0x18a413485d3136a 0xc041d8865d011e 0x127c14c809903fa) (w 0x10c00584610526 0x2b342a58d16811f 0x168450641238532 0x213c26b82690ac2)) (q (w 0x23c314812310b2 0x2c1498299093e 0x118402183010762 0x23c31489dc811f) (w 0x2a407384550086 0x338c054408f8132 0x4c2047c08f0132 0x23c02183b10c52))))) (q (q (q (q (w 0x23c51d80ba811f 0x24c00580990086 0x10e12d85888017 0x912047c6311065) (w 0x1b41e4405180a2 0x41c02d4093874a 0x2f5c534812b00b7 0x2a04cc0df02f2)) (q (w 0x1440f940a9813a 0x1acc15686d70d02 0x2fac2d884990caa 0x1bec42b40518016) (w 0x11dc1f080c88177 0x4409284eb01a6 0x8942498527020a 0x1f6a064c497138e))) (q (q (w 0xf743574123805e 0x4be1f1812b024a 0x123a098cbcf0fd9 0x4d623b837704aa) (w 0x13bc27583c30eb1 0x4d624b81c9026a 0x1abc2b385cf08e1 0x10ec41141398216)) (q (w 0x48e09188328277 0x52607386311049 0x19ea0a7c6310275 0xf1a0b0c6a51b62) (w 0x5ce42986e51006 0x9120bacdc51815 0x264c39c41799bda 0x342c158417d8eb2)))) (q (q (q (w 0x47608e81788307 0x5e61c081a912c9 0x49c0c2c1531809 0x75c01c41878256) (w 0x22ec12c8a34831f 0x2d644f586fd13c6 0xf8c1d085a5010e 0x310420441918016)) (q (w 0x13640b986230932 0x38c06f83e919ae 0x27ac0c886e507b2 0xe842d2808716b2) (w 0x1520c8c00b142e 0x20aa02ac61b0c8a 0x64e0058839013a 0x2c40b809d1029))) (q (q (w 0x1cd404e87328333 0x51c6bf419d8016 0x4ec48887df08de 0x210c04e8834828f) (w 0x1d620cfc00b0006 0x10f457f81150132 0x2d40b1858d16ee 0x7ac3f040998ffa)) (q (w 0x20e43fe88570132 0x80427380328133 0x77c209829907ae 0x92c06389008067) (w 0x4ac0928067020a 0x20341ab40c783be 0x26401986311082 0x31c02a82c68133)))))) (q (q (q (q (q (w 0xa6c0b68ce51b76 0x20143b5819d00ab 0xcc07387dd1b1e 0x4c40c98199013a) (w 0x103204cc00b0132 0x26604c8827011e 0x98401788050fc1 0x13fc4eb419390ae)) (q (w 0x125c6c780c70e7e 0x1cfc03c83c6818f 0x1de423b818906ee 0x3241cc80c701a6) (w 0x5b427782db04e2 0x18c410d82b719ca 0x64c01984970716 0x8a416d8146818f))) (q (q (w 0x32609d891101ce 0x19c15981a30495 0x9c4163812b0c3a 0x33940b682e905ba) (w 0x1fa0a3cd8f056e 0x179459285230972 0xb6c024865b0022 0x3240a38cab056e)) (q (w 0x1244019801d0c5e 0x1cfa024c41303be 0x39c40f876b00aa 0x12441187e90386) (w 0x14d401980c70262 0x2052024c0990326 0x13d40d780558c62 0x18bc63288290ea6)))) (q (q (q (w 0x77c02481231066 0x3ca024c0990326 0x67c047800b0042 0x2164010882a80ff) (w 0x20940d7884e811f 0x1244318801d0c5e 0xa9c0ef883510d6 0x12403f808f0826)) (q (w 0x2a00ec1e30016 0x12600588ef082a 0x16740ef86310025 0x7402480138016) (w 0x26621f884080ff 0x26404e83a91065 0x7400585ab00fe 0x26ac291801080ff))) (q (q (w 0x1d5c39b829b1492 0x12446f58c65103e 0x18bc51481df0066 0x2c2d5859d0756) (w 0x12403f801300c6 0x4e00e859d0016 0x7643580211065 0x12623c817b0175)) (q (w 0x1d8405b89930e7d 0x122c031c29900f6 0x104c1b380491082 0x12600984790176) (w 0x104c43589730081 0x263a020c4790176 0x6c02088410ed2 0x104c024886b0bee))))) (q (q (q (q (w 0x4c23c83670176 0x6e31880a88027 0x2fac2d88a5d0911 0x6ac53c892500fa) (w 0x1260b780418016 0x18bc00d8631026d 0x18c4044401b8026 0x6e009801b0c5e)) (q (w 0x1f404b80e70769 0x2260b6804080ff 0x18bc01780c900fe 0x6c00585b10c62) (w 0x18d4054401b8026 0x1fe00d88331082 0x210403f80491099 0x2b02024c01b0026))) (q (q (w 0xf40b1818b0f8e 0x25b4070407f8fd2 0x54c0aa86cb015a 0x5e45f5816508e2) (w 0x32a403e80e70256 0x4ac0b6800b1046 0x1f431a882301ce 0x2134044807e812f)) (q (w 0x20cc0248097053e 0x7200dc0130036 0x18c40cf407f8c62 0x18bc318883c8113) (w 0x3a04bc00b0042 0x25c31788350fee 0x6c047801d0092 0x1e32007c0130016)))) (q (q (q (w 0x4344fe801b919a 0x2c23c865d17d6 0x126007801306ce 0x182c43582fb1145) (w 0x11e41b380bb0092 0xf32007c013001e 0x21d425f837d04ba 0x98c2c680c116c2)) (q (w 0x2b5a009c63f0a22 0x175c0f340499702 0x7ec3ea409785ee 0x4c3fe87f10066) (w 0x209c01983748133 0x3c04c87f51072 0x2a8467d81f48133 0x2fac00940a98c7e))) (q (q (w 0x18d441b40138016 0x7da05dc817015b 0x10413d816b02da 0x61c07380bb0356) (w 0x16c403e81e30026 0x4e005800f0132 0x26600582d30fb5 0x1ec01980b702f9)) (q (w 0x17405c40bb8532 0x1cac228829b0312 0x268c248806700f2 0x614095405d8826) (w 0x32cc3a5805d1986 0x1f841c587d901ce 0x4c00780990176 0xf202ec00f127a))))))))) (q (q (q (q (q (q (q (q (w 0x1f409a81051b92 0x9141418cc08177 0x1b6435c816105b2 0x1ad435586af0272) (w 0x1f40058beb0b62 0xa8419782d08183 0x52c09680c105ca 0x12ec2d98b250122)) (q (w 0x107431f80511032 0x35c07180d30152 0x61c073881b0fb2 0x146005807d0b62) (w 0x10413d816b03ed 0x1f640c580510356 0x39c06f80bb1956 0x3c04c818701a6))) (q (q (w 0x1f400585b10026 0x102009c1e300ba 0xc9c1f689b1068e 0x2e3c2f9888d07f6) (w 0x1074054801305da 0x1742d88beb00fa 0x4e005800f0c7e 0x6e086851d0035)) (q (w 0x1062e48bbf1075 0x6e65c836f0035 0x1462e88abf0931 0x1fd2009c01b0025) (w 0x843ed401b97c6 0xcc41a405d8fd6 0xce005805d1312 0x84408886300d5)))) (q (q (q (w 0x2460058033040a 0x162054c0df0a91 0x5ac3a08b1908a2 0x20f441280e71582) (w 0x2a43b1818b007a 0x8401980911086 0x23c007805d040a 0x210a019c00b0026)) (q (w 0x1ca047c8270042 0x1ca048c82d0fe2 0x244010881110c6 0x195c08940918016) (w 0xd0c176809117d6 0x4c007800b0066 0x25e401d80e88067 0x1ec421403b90b2))) (q (q (w 0x1d8c20982990076 0x26ba01dc8590fd6 0x21443fe883901f2 0x1ec3ac4091871a) (w 0xec12080910fc2 0x3c0198013144e 0xe6c1f78bb68153 0x13fc29584830022)) (q (w 0x5c3f187d5141e 0x90404880a91b0a 0x320408688cd0076 0xcc009800f144e) (w 0x35c1948a7a802f 0x1af41a78353029a 0x25c4466887d00da 0xbb40868c8702da))))) (q (q (q (q (w 0x5e019800f002e 0x44450e83ef1735 0x22940fc84ff0022 0x1d6425884ef12be) (w 0x214442c88391036 0x2c201dc10d1902 0x13fc4278a1d0356 0x13bc22888a500b2)) (q (w 0x153c3b18b190e82 0x2fac23c87eb1086 0x23340598241144e 0x1f4086812701ae) (w 0xe6c0b940598016 0xfbc50e88890c1a 0xd8c00884ff05b6 0x2bc19c8be70ce2))) (q (q (w 0x32042d8811917d6 0x35c0948163119a 0x2c03e810d024e 0x11a054cd850bee) (w 0x11440fc8011012a 0x58c3a5892f09de 0x2a2023c00b0006 0x3614023811b100e)) (q (w 0x34c01d80590122 0x2334094812702c6 0x1924513810d0482 0x2fac23c8013001e) (w 0x5c2d8811900fa 0x5c30580330016 0x314006400f8066 0x2c04e840c801b)))) (q (q (q (w 0x41c06f81008027 0x14440b780150ec2 0x18c464d8115101a 0x560f180130b1a) (w 0x4c00a86310fd1 0x23f4249401383c6 0xc5408a81950586 0x41403c800d0e6a)) (q (w 0x66407381250256 0x2d40b186310946 0x210441387dd0532 0x3c2bd863b0026) (w 0xbc031400d8016 0xe1c0054013801a 0x3400987e9029e 0xbc044400d801e))) (q (q (w 0x2c006801d00ba 0x108c6ae8108801b 0x18fc417816f0a22 0x1bf41f181e30027) (w 0x1a4200ac00d001e 0x141b88589038e 0xf8c37e801506da 0x78c31f800b0b4a)) (q (w 0x48200ac00f001a 0x5e21e8d5d04ca 0x126425f804901d5 0xce150827b0ba2) (w 0x56c37288530031 0x20bc04b87bf097e 0x5c06b80e301ce 0x4c00585a50c7e)))))) (q (q (q (q (q (w 0x39c41781e30066 0x169431f801701ae 0x144451040178016 0xdc45e8858903a2) (w 0x169400a801706da 0x56007800d0016 0x15845b88323137d 0xb6c53c81b506ba)) (q (w 0x1abc01b86810d32 0x1b437e83e30d66 0x2c2d2818700ea 0x17bc1988a348033) (w 0x640b1812e8067 0x111200cc0330dfa 0x24c05989eb06fa 0x1bac3408471074a))) (q (q (w 0xcc2d286b30d5e 0x147c02840378016 0xee17287890396 0xec01b80970159) (w 0x38c06f80d70332 0x543fa801901ce 0xa64006800f03c6 0x6614c8018802b)) (q (w 0x1a9400c836d0549 0xcc0c386af00da 0x2c2d283e30dfa 0x1ec3a8401983c6) (w 0x8b40828642808f 0xec39180370166 0xf40c5818d0e9a 0x38c06f80d7008e)))) (q (q (q (w 0x2640f1801901ce 0x3400780150a6a 0x1f8c3ea8012802b 0x1022009c6fd07c6) (w 0x15845b88011094a 0x2e407e81b5014e 0x69c05e8a791822 0x10cc3a5829b08a2)) (q (w 0x58c0b2892f0d32 0x4bc357806700ea 0x4c3ee8033030e 0x2c2d283e30dfa) (w 0xda008c7d50fc6 0x18d401d87df012e 0x37c06b80170fb2 0x1f5400880e701c6))) (q (q (w 0x3400780150fc6 0x4ac5bb805a8023 0x5bc2118d5d024a 0x2c01088631022) (w 0x1ec05b833a8027 0x17414c80131086 0x4e00582050042 0x373200ac18b0079)) (q (w 0x5bc2118d5d16ee 0x20943b180151086 0x39c07180df01ae 0x8440888630026) (w 0x34008805d040a 0x63c672400d8016 0x78c00585a502da 0x1202008c00f001a))))) (q (q (q (q (w 0x912008c011179e 0x1a0421983a5074e 0x912009c6af0dae 0x5e36b8681074a) (w 0x4e2d280130d65 0x169400981d71645 0x5b415b82dd0016 0x35c07180e703c6)) (q (w 0x6417482b68033 0x1204007800d0022 0x3449e801101ce 0x1a7422385848023) (w 0xd44340825104ae 0xe4213810716da 0x494095806d00ea 0x660b6800b0b4a))) (q (q (w 0x3c00c816d1b75 0x2c00881c5001a 0x1fc401088108033 0x2c01081488067) (w 0x39c005801d00aa 0x714019801900e6 0x36005800d0022 0x1fa2008c9991081)) (q (w 0x4409d863100c6 0x1b5c03682448033 0xce34a869d0cea 0x1624505804d019d) (w 0xacc31086231506 0xe842e585a5036a 0x46400c40378016 0x162200cc00b0b4a)))) (q (q (q (w 0xbdc3108a83019e 0xf1c01682b50566 0x172c2d2800100ea 0xb600583e30742) (w 0xdc17b86ed0305 0xf8c041802d0066 0x285c2d281190742 0x89c00c402d8016)) (q (w 0x26dc005802d1bce 0x107c02180f08033 0x282c4de861f08b6 0x285c1d085a513fe) (w 0x37426d402d8016 0x38c016810f023a 0x4641d089b70032 0x17d200cc00b0b4a))) (q (q (w 0x1aa4348871b0dfa 0x162468e83e304b6 0x8845f281751506 0x641e9800506e2) (w 0x169400683a10b96 0x29c2002c00b001e 0x2682006c1a504da 0x152400cc21702aa)) (q (w 0xe943eb81271582 0x78c03e8045001a 0x5b400585a517d6 0x188456f40339582) (w 0x29201bc7d70562 0x30c011802503ca 0xbbc0a18ab70dae 0xdc560899305c6))))))) (q (q (q (q (q (q (w 0x2fac03e8127001a 0x123c1bd83f10b4a 0xbd456080190016 0x340f18045006e) (w 0x16945f5807d024e 0x36a00cc00b0066 0x19ec122844507aa 0x1bac3798023004a)) (q (w 0x34941a486af0dae 0x640bb8d8f0376 0xcc1bd848f07e2 0xdc49c82f51582) (w 0x49c00681e3008a 0x2c2d28beb00fa 0x37da00cc07d030e 0x814010805d005e))) (q (q (w 0xe7456440258016 0x1abc0fa81670a9a 0x5ac23888eb0e82 0x32cc0bc8763020e) (w 0x210c01e883d104a 0x9400e83e31272 0x2fac102805d0042 0x2b040b1807d024e)) (q (w 0x640e285a5001a 0x3c560816d0016 0x6dc009400d800a 0x2fac0f1807d008a) (w 0x1c200cc00b0b4a 0x12b4312402591d6 0x7d42c0857f0cc2 0x37400486b90506)))) (q (q (q (w 0x191c15080e7074a 0x35c02281e3004a 0x16945f5807d01c6 0xa0c01140338016) (w 0x1b4c36c86750d7e 0x14ec4d0860d048a 0x94150803306f6 0x38c07380190302)) (q (w 0x78c03e804501ae 0x6600585a517d6 0x1e2458e84ad095d 0xa841d28009065e) (w 0x377c07d40098c8e 0x123c1f8810b0f12 0x4a4009800906f6 0x11406b80e301ce))) (q (q (w 0x16945f581e300fa 0x249400b40098016 0x2fac2d288eb0d66 0x38c073807d0016) (w 0xf2c247401381ae 0xcc28b851f06f6 0x64004816b0f12 0x1145f581e30026)) (q (w 0x2600585a500fa 0x198c33081571699 0x1b6430e82450b02 0x2b9c1188ddf055e) (w 0x23a4538898103e6 0x38c0738009034a 0x2c2d2807d17d6 0x5e16e82b68013))))) (q (q (q (q (w 0x5c00981a503e1 0x169402281e30012 0x2092004c07d0016 0x2c102802100fe) (w 0x210c035801781ce 0x843b18825002a 0x39c5f5820500ba 0x2c00481c501be)) (q (w 0x23ac13981f4802b 0x2c5f585a50026 0x4e06b80e300fa 0x5400982dd085d) (w 0x240e280e317d6 0x342c15740138016 0x29c413c8231002e 0x2400981a511d2))) (q (q (w 0x2c00785a5001a 0xc1a004c00500fa 0x58c0bf813b184a 0x2aec10a80110d0a) (w 0x2d6428483d90322 0x13fc21a811900fa 0x2fac2d483f10606 0x172c2d2837b028a)) (q (w 0xb2006c00b0742 0x2c5f5800d021a 0x1600780050012 0x210a004c123104d) (w 0x740048021005e 0x360b68a388017 0x1d240048035029d 0x2e005805c8013)))) (q (q (q (w 0x3e3b180210ea5 0x1f6a008c0031049 0x3212009c82700be 0xd0200ac73b06fa) (w 0x1b8c06882c103b6 0x660028632802f 0x32a00ec0050d61 0x5a41ff83f504ca)) (q (w 0x862d8863f1992 0x123c0ec8581140d 0x401580290d86 0x2fc34686a501da) (w 0x375c55681290d5e 0x78c0b68ac1116e 0x282000c00500fa 0x542011c005123a))) (q (q (w 0x1438184d1061e 0x194467a8654804b 0xae0fe80848053 0x1f4a016c0050571) (w 0x142b54033800a 0xe60028242806f 0x28201dc0050101 0x143e8403d800a)) (q (w 0x11600286ac8087 0x29da023c0051185 0x140464049800a 0x9e0028026809b) (w 0xd52028c0051299 0x146bc4055800a 0x16e00283ea80b3 0x18e202ec005032d)))))) (q (q (q (q (q (w 0x14077405f800a 0xfe002803e80c7 0x3d2035c005061d 0x14066406d800a) (w 0x1ce00281be80e3 0x56203ac0050371 0x12c0d94005800a 0x356407d86930146)) (q (w 0x9dc0b887bb0d66 0x130c26982f105c2 0xb84178839e8097 0x1fe3748875146a) (w 0x20632284a70cc9 0x32036c06d01f9 0xcb40b6834d0d7a 0x134c01040838c7e))) (q (q (w 0x130c014402187a2 0x219a014c70f07b2 0xac2a940858f2e 0x44410402b87ee) (w 0x226047883e8023 0x23641880031069 0xd600180351085 0x2702047c0030a9d)) (q (w 0x115401589db1aaa 0x2e44024402b9062 0x2f42048c511036e 0x232003c007008a) (w 0x1fb40f540458c16 0x2aba049c1e3003a 0x106406583f50a2e 0x2d041c18ab91342)))) (q (q (q (w 0xb7c000804d0092 0x2b040f182b70216 0x2d940b681291bae 0x205a000c5ab00fa) (w 0x24e049804d803a 0x24c04ac01d0fb1 0x1af402582c68127 0x12e31f88e5069e)) (q (w 0xadc55282310121 0x14440b681ad11ce 0x122048c09303c6 0x8c45658875154a) (w 0x1d9455088ba8093 0xdc420863f05c2 0x8c4024851f0a2e 0x5041968ce5056e))) (q (q (w 0x25e00c87f5106e 0x20e40cd83b90135 0xb0c0e881df114e 0x358c092812b020a) (w 0x5b40f180970eaa 0x25e00c87f5106e 0x2b2c196824f0019 0x2660b687f5001b)) (q (w 0x145c37281030ed9 0x26404eca8b0a3e 0x16c43fa883703c6 0x24c048816d012e) (w 0x19413140918032 0x2443ee8461006e 0x267c43340658126 0x1943f3883f006e))))) (q (q (q (q (w 0x1cc3a280fc80cb 0x172048c11700ea 0x144408b8091004a 0x194023801d103a) (w 0x13400c8027009a 0x136031806c804b 0x1ac08b8091005a 0x1740ae826280bb)) (q (w 0x194012803708c2 0x13408f875480bb 0x24401b802d1082 0x17441b8117000a) (w 0x17600c802500ca 0x1012031c019004d 0x1db449f8ac912fa 0x21042d6807d00a2))) (q (q (w 0x6441b883b0fea 0x9402e8063006e 0x17601b8832804b 0x2054414805507ed) (w 0x640128827003a 0x6b44104025806e 0x219c00e816f0a22 0x1cf2031c025107e)) (q (w 0x2d44998163121a 0x1940128039107e 0x1df4410403980c6 0x1d7c41f8511003a) (w 0x9601980250072 0x9423c803700bd 0x6c02080aa8073 0x9401c863f0a12)))) (q (q (q (w 0x2f7c5198a348037 0xafc1618323020a 0x16742d888a703be 0x7440b81fd0232) (w 0xe600c801b004a 0x20fc1d88a3b1071 0x7440b80250072 0xdc426401b8036)) (q (w 0x7440c40258032 0x11c2020c0190073 0x1bc094806381ca 0x12c01885ed0d5e) (w 0x23945398a35069a 0x18fc42387f9065a 0x4cc09f816d155a 0xc600c80250082))) (q (q (w 0x1ad449f80210051 0x10401888b700fa 0x5b4556813f1b36 0x9431f88470ff2) (w 0xe2010c0190af6 0x1cdc00c8079013e 0xf403d818d0eae 0x6c01080298fbe)) (q (w 0xd3416340218032 0x414191887d06a2 0x211c0ef82c3057e 0x2ab401088450c7e) (w 0x20c00c816d004a 0x211c3fc801d1032 0x6c0148019004a 0xcc42540218032)))))))) (q (q (q (q (q (w 0x22ea010c0190042 0x107c28b807f045e 0x239451a88751542 0x18fc23d8aad065a) (w 0x27400640258042 0x2c04016400d82da 0x2040268d13041e 0x26c02187610092)) (q (w 0x45c00e8823142a 0xb6c672832d101a 0xdc00c8021056e 0x34000402983c6) (w 0xa401081e317d6 0x1aba000c0210b56 0x1af40128aa1000e 0x18fc23d816d19ca))) (q (q (w 0x40f180078042 0xb406981868003 0x24405b800505aa 0x6c04a8299003a) (w 0x3ec4fd400d808e 0x41404586830582 0x1cc440980d50216 0x6343a88ac10252)) (q (w 0x7401e807b02c6 0x345f5807d012a 0x78c000801b008e 0xdc3f4400d8042) (w 0x1cfc03c809e804b 0xbc03d80b70ec2 0x2aea014c0250532 0xc603b8a53098a)))) (q (q (q (w 0xc4017807b0ec1 0x1f43b6836b0206 0xa40128bcd06fe 0x78c000801b0a6a) (w 0x16a012c00d0042 0xa602982890ac2 0x1e40858d3d030d 0x1a6401484050166)) (q (w 0x14400a8ac907b2 0x3fc0f1891115ee 0x1f540068021004a 0x27e2018c0190002) (w 0xe657b876d002a 0x14d43ea80311222 0x3fc0f180010036 0x640068021004a))) (q (q (w 0x2cc03181868003 0x1bbc014844500f2 0x5456486c50d32 0x14d41bf8af700a2) (w 0x9407f81e30036 0x340008bcd0042 0x541bf8038802b 0x9407f8001179a)) (q (w 0x8400d8535001a 0x601085ab03c6 0x20b4003400d80ba 0x1e00087db001a) (w 0xd44033827107b5 0xb0c082816d0252 0x360ef82bf0646 0x400383430025))))) (q (q (q (q (w 0x631d801b0a6a 0x6c29a80370109 0x5c07e40078002 0x45c02689cb0027) (w 0x1cc598802c802b 0x1f9c196804d002a 0x6c32e807b022e 0x11c455686ae802b)) (q (w 0x4a46ea863f08f6 0x394196807d0042 0x5400088091582 0x208403d87e702da) (w 0x78c003801b003a 0x4f441040158002 0x63464b801d002f 0x5941c787e7007a))) (q (q (w 0x400d80150ebe 0x20c2003c033000e 0x600380010066 0x2402f400791b2) (w 0x422004c4790a6a 0x428e8c810f12 0x961b78cb8802b 0x52014c5c918e1)) (q (w 0x158411780870816 0x8401480250c7e 0x291c20d40158002 0x14746388a1d0f12) (w 0x187c20540258002 0x400a8cb9004a 0x2401085ab0042 0x1e000801b000e)))) (q (q (q (w 0xbc004c8d90fcd 0x28ac00d8535010a 0x8a00ac001000e 0x1f9c14c80b7192e) (w 0x400d8007002a 0x63416c873c802b 0x6c0868009007a 0xcc00380150002)) (q (w 0x1e19f83328003 0x45c0268a8f0025 0xb6c11f40098002 0x1cc33d802d0d5e) (w 0x29cc35e8009003e 0x21ac099800f009a 0x45c1d38b6d006e 0x36642b08119106a))) (w 0xc4318811109e 0x15ec1a1801d0022 0x2600c800102da 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127),(1,17114497145),(2,12953559080),(3,17114193960),(4,1116959234954108968),(5,4649138019455497584704),(6,15502680104),(8,136353669955668),(11,9150539909450900439048),(12,229),(14,213),(19,125350835830825),(21,74961702814827057089806421),(22,12617810068),(25,249),(26,7821987007332795211861),(27,253),(29,12685000861),(31,4612154448320481894468),(34,9150548947436883681321),(38,10537312390),(42,563016480653582421),(43,1121521665903853652),(44,16980574328),(48,17114341564),(52,5172628536712198169291481456713769),(53,12953559197),(56,6383294111765681569937),(57,11074052136),(58,11611185192),(61,15101075613),(68,1117015861346697302),(70,1117010369560166486),(71,1013427578130645113),(72,118210453348392),(123,140202833797292),(127,563007134804648013),(129,468429892288651341),(139,14429511720),(140,66527433515093),(143,563016480653484061),(175,17114169494),(244,140203169161404),(265,140204444491991),(339,17114652712),(358,140203236270120),(359,35738288988177),(437,4464566976134622248968),(470,9408879932815282135190),(523,9150598491985956544632),(619,1144039658134085701),(829,1787965337157812228),(882,14610298737421724516418),(890,17614380552460606341468262458105921544),(906,262468980437430415491586138144),(950,55531042111529),(1187,544991085953859592),(1214,1787975785739788305),(1253,1117010915222388856),(1255,140202833797310),(1256,140202833797313),(1309,6912925781),(1321,55531511914525),(1376,2751725588),(1394,46731995906053),(1403,68726255476821),(1458,3837377666631099293704),(1517,1013431976714305681),(1627,5839167517)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755665 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x1d403989cb02bd 0xb2007c00110d2 0x212a009c04d0076 0x4c3af84d514a6) (w 0xdc4338117001e 0x740088007011a 0x64000800910d2 0x7451d8010800f)) (q (w 0xa003c001000e 0x340008859003a 0xa9c42a4009800e 0x4003800910d2) (w 0x7400840078066 0x15443540098002 0x244278869006e 0x1d8a006c0190002))) (q (q (w 0x14016804d023e 0x23c00581170122 0x11840068843006a 0x1fac434884f0012) (w 0x3600c8001000e 0x1f9c166800503d1 0x3400484610006 0x9a002c033000e)) (q (w 0x4440b805708f2 0x40028019003a 0x400e8824800f 0x4410980568013) (w 0x640038009003a 0x9c04440078002 0x2600280190002 0x21a442785ad0232)))) (q (q (q (w 0x640028001000e 0x16b41b586f4801b 0x3e002800706fe 0x1c5437882cf0889) (w 0xdac06c804f0cf6 0x40c4a38b650252 0x1db403e837f1582 0x3429a816d15ca)) (q (w 0x213c3f588690b5a 0x1c00288631022 0x219a006c0190002 0x16bc1bf8059007e) (w 0x1c001883f1096 0x3400c801d000a 0x7401580068023 0x5616780048027))) (q (q (w 0x1a403883ad082d 0x1cf4069818917b6 0x273c19180150256 0x5b407b807d002e) (w 0x4429480030fce 0x4600e8005001a 0x4002801d0089 0x4400680030fce)) (q (w 0xd0c006c033003a 0x213c001884a8023 0x560008019003a 0xdac007897d0dc9) (w 0x3fc26b807d15ee 0x16b408c80270016 0x54431881110d2 0x640008005000e))))) (q (w 0x3403080018022 0x22002c00d00d6 0xc002875f196e 0x1600e80070002) (w 0x1e006800113a2 0x4001807b0025 0x740068007000a 0x66)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h36 h44 h58 h59 h64 h76 h91 h92 h100 h120 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2755665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4091,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1037 u92 92),(R u101 Z1933 101),Z2849⟩,⟨Z179,(R Z1205 u56 56),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3325⟩,⟨(R Z509 u76 76),Z1525,Z2383,Z3756⟩,⟨(R u12 Z795 12),(R u36 Z1727 36),Z2613,Z3999⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4121,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1065 85),(R u37 Z1974 37),(R u57 Z2927 57)⟩,⟨Z300,(R u57 Z1242 57),(R (R Z2273 u76 76) u100 100),Z3498⟩,⟨(R u12 Z576 12),Z1551,Z2403,Z3868⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1773 36),(R u36 Z2650 36),Z4019⟩⟩,⟨⟨⟨Z88,Z4139,Z88,Z88⟩,(R u85 Z1107 85),Z2026,(R u57 Z3111 57)⟩,⟨(R u1 Z411 1),(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),Z2333,Z3553⟩,⟨Z671,(R Z1603 u79 79),(R (R Z2457 u44 44) u176 176),Z3917⟩,⟨Z924,(R u36 Z1834 36),(R u120 Z2691 120),Z4039⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4159,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1157 85),Z2117,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z472 12),Z1504,Z2358,Z3661⟩,⟨(R (R u15 Z749 15) u143 143),(R (R Z1655 u92 92) u128 128),(R u57 Z2490 57),Z3959⟩,⟨Z972,(R u101 Z1892 101),(R u120 Z2792 120),Z4072⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4097,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1041 u92 92),(R u101 Z1940 101),(R u120 Z2901 120)⟩,⟨(R (R Z193 u76 76) u100 100),(R u120 Z1217 120),Z2205,Z3388⟩,⟨(R u12 Z516 12),Z1532,Z2388,Z3811⟩,⟨Z818,Z1737,(R (R Z2618 u59 59) u179 179),Z4003⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4125,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1073 85),(R u101 Z1987 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨(R (R Z352 u69 69) u79 79),Z1294,(R u37 Z2281 37),Z3506⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u15 Z1561 15),Z2414,Z3901⟩,⟨Z897,Z1785,(R u36 Z2657 36),Z4024⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4143,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1111 85),Z2046,Z3158⟩,⟨(R u1 Z420 1),(R u21 Z1449 21),Z2341,Z3598⟩,⟨Z719,Z1620,Z2465,Z3944⟩,⟨Z931,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u37 (R u21 Z2716 21) 37),Z4043⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4166,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1168 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3257⟩,⟨Z478,Z1511,Z2365,Z3668⟩,⟨(R u15 Z781 15),Z1659,Z2548,Z3983⟩,⟨Z989,(R u101 Z1898 101),Z2804,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4101,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1050 21),(R u37 Z1959 37),(R u120 Z2908 120)⟩,⟨Z286,Z1222,(R (R Z2219 u105 105) u123 123),Z3445⟩,⟨(R u15 Z525 15),Z1539,(R u15 Z2392 15),Z3818⟩,⟨(R (R Z825 u76 76) u79 79),(R Z1759 u100 100),Z2639,Z4008⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4130,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1078 21),(R u101 Z1999 101),(R u122 (R u121 Z2978 121) 122)⟩,⟨(R Z375 u136 136),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2299 u173 173),Z3522⟩,⟨Z650,(R u15 Z1573 15),(R Z2430 u79 79),Z3907⟩,⟨Z903,(R Z1813 u100 100),(R u36 Z2667 36),Z4028⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4148,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1130 21),(R u120 Z2057 120),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z455 u89 89) u105 105),(R Z1470 u157 157),Z2345,Z3613⟩,⟨(R u15 Z727 15),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2474,Z3950⟩,⟨Z936,(R u37 Z1875 37),(R u101 (R u85 Z2742 85) 101),Z4048⟩⟩,⟨⟨(R u36 Z154 36),Z1182,(R u122 Z2155 122),(R (R Z3261 u125 125) u128 128)⟩,⟨Z492,Z1515,Z2369,Z3691⟩,⟨(R u15 Z785 15),(R u37 (R u1 Z1678 1) 37),(R (R Z2563 u58 58) u178 178),Z3989⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1906 37),Z2826,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4116,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1060 85),(R u37 Z1969 37),(R u57 Z2923 57)⟩,⟨Z293,(R u120 Z1226 120),Z2252,Z3491⟩,⟨(R (R Z560 u76 76) u79 79),Z1543,Z2399,Z3824⟩,⟨(R u21 (R u1 Z842 1) 21),Z1765,(R Z2645 u123 123),Z4014⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4134,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1085 21),(R u36 Z2018 36),(R u122 (R u121 Z2982 121) 122)⟩,⟨Z404,(R (R Z1335 u89 89) u92 92),(R (R Z2325 u105 105) u125 125),Z3546⟩,⟨(R (R Z665 u69 69) u79 79),(R u91 Z1586 91),Z2439,Z3911⟩,⟨Z920,(R u36 Z1822 36),(R u120 Z2680 120),Z4033⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4153,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1140 21),(R u57 Z2074 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z463 12),(R (R Z1496 u89 89) u125 125),Z2351,Z3641⟩,⟨(R u15 Z743 15),Z1640,(R Z2484 u128 128),Z3954⟩,⟨(R Z962 u27 27),(R u37 (R Z1888 u5 5) 37),(R Z2776 u56 56),Z4068⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1193,Z2170,Z3319⟩,⟨Z504,Z1519,Z2374,Z3703⟩,⟨(R u12 Z790 12),(R u36 Z1723 36),(R Z2590 u113 113),Z3995⟩,⟨Z1016,(R u37 Z1911 37),(R u120 Z2838 120),Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4092,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1038,(R u101 Z1934 101),Z2858⟩,⟨(R (R Z189 u76 76) u100 100),(R Z1206 u56 56),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3327⟩,⟨(R Z511 u76 76),Z1527,Z2385,Z3757⟩,⟨(R u12 Z796 12),(R u36 Z1728 36),(R (R Z2615 u59 59) u179 179),Z4000⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4122,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1066 85),(R Z1983 u167 167),(R u57 Z2928 57)⟩,⟨(R u15 Z309 15),(R u57 Z1245 57),(R (R Z2275 u76 76) u100 100),Z3500⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z1553,Z2409,Z3896⟩,⟨Z883,(R u36 Z1774 36),Z2651,Z4020⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4140,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1108 85),(R u36 Z2029 36),(R u57 Z3112 57)⟩,⟨(R u1 Z414 1),(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z2335,Z3557⟩,⟨Z687,Z1606,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3941⟩,⟨Z925,(R (R (R u36 Z1839 36) u44 44) u164 164),(R Z2697 u100 100),Z4040⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4160,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1158 85),Z2124,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z473 12),Z1506,Z2359,Z3663⟩,⟨Z777,(R Z1656 u128 128),Z2511,Z3960⟩,⟨(R u91 Z980 91),(R u101 Z1894 101),(R u120 Z2793 120),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4098,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1046 21),(R u101 Z1941 101),(R u120 Z2904 120)⟩,⟨Z262,(R u120 Z1218 120),Z2214,Z3412⟩,⟨(R u15 (R u12 Z517 12) 15),Z1536,(R u15 Z2389 15),Z3813⟩,⟨Z819,Z1755,(R (R Z2619 u59 59) u179 179),Z4004⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4126,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1995 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨Z371,Z1296,(R u37 Z2284 37),Z3517⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1562,Z2416,Z3903⟩,⟨Z898,Z1791,(R u36 Z2661 36),Z4025⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4145,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1112 85),(R u120 Z2051 120),Z3166⟩,⟨(R u1 Z421 1),(R u21 Z1452 21),Z2342,Z3601⟩,⟨Z720,(R (R Z1627 u28 28) u160 160),Z2468,Z3946⟩,⟨Z932,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u37 (R u21 Z2719 21) 37),Z4044⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4167,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1169 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z479,Z1512,Z2366,Z3670⟩,⟨(R u15 (R u12 Z782 12) 15),(R u37 (R u1 Z1666 1) 37),Z2551,Z3984⟩,⟨Z990,(R u101 Z1901 101),Z2806,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4102,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1052 21),(R u37 Z1960 37),(R (R u120 Z2909 120) u128 128)⟩,⟨Z287,(R u120 Z1223 120),(R (R Z2220 u105 105) u123 123),Z3447⟩,⟨(R u15 Z530 15),Z1540,Z2394,Z3820⟩,⟨(R (R Z828 u76 76) u79 79),(R Z1760 u100 100),(R (R Z2641 u113 113) u123 123),Z4011⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4131,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1080 21),(R u101 Z2000 101),(R u122 (R u121 Z2979 121) 122)⟩,⟨Z401,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3524⟩,⟨Z651,(R u91 Z1580 91),(R Z2432 u79 79),Z3908⟩,⟨Z904,(R Z1814 u100 100),(R u120 Z2674 120),Z4029⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4149,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1131 21),(R Z2059 u100 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z459,(R u85 Z1475 85),Z2346,Z3632⟩,⟨(R u15 Z730 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2476,Z3951⟩,⟨Z943,(R u37 Z1878 37),Z2753,Z4049⟩⟩,⟨⟨(R u12 Z155 12),Z1187,(R u122 Z2157 122),(R (R Z3263 u123 123) u125 125)⟩,⟨Z495,Z1516,Z2370,Z3694⟩,⟨(R u15 Z787 15),(R u101 (R u65 Z1692 65) 101),(R (R Z2565 u58 58) u178 178),Z3990⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1907 37),(R Z2829 u56 56),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4117,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1061 85),(R u37 Z1970 37),(R u57 Z2924 57)⟩,⟨(R Z296 u69 69),(R u120 Z1227 120),Z2255,Z3493⟩,⟨(R u12 Z566 12),Z1545,(R u15 Z2400 15),Z3825⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1770 36),(R (R Z2646 u113 113) u123 123),Z4015⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4135,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1103 85),Z2020,Z3052⟩,⟨Z405,(R u91 Z1384 91),Z2329,Z3547⟩,⟨(R (R Z666 u69 69) u79 79),Z1588,Z2444,Z3913⟩,⟨Z921,(R u36 Z1825 36),Z2682,Z4035⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4156,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1142 21),(R u57 Z2076 57),(R (R Z3208 u125 125) u128 128)⟩,⟨Z469,Z1500,Z2353,Z3644⟩,⟨(R (R u15 Z746 15) u143 143),Z1646,(R Z2485 u128 128),Z3955⟩,⟨(R u91 Z967 91),(R u101 Z1889 101),(R Z2777 u56 56),Z4069⟩⟩,⟨⟨(R u36 Z160 36),Z1194,Z2188,Z3321⟩,⟨Z505,Z1520,Z2375,Z3742⟩,⟨Z791,(R u36 Z1724 36),Z2594,Z3996⟩,⟨Z1022,(R u37 Z1913 37),(R u120 Z2839 120),Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4093,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1039 u92 92),(R u101 Z1936 101),(R u120 Z2888 120)⟩,⟨(R (R Z191 u76 76) u100 100),Z1213,Z2201,Z3328⟩,⟨Z512,Z1529,(R u15 Z2386 15),Z3773⟩,⟨Z797,Z1729,(R (R Z2616 u59 59) u179 179),Z4001⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4123,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1068 85),(R u101 Z1985 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z323 u5 5),(R Z1256 u27 27),Z2276,Z3501⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u15 Z1556 15),Z2411,Z3899⟩,⟨Z894,(R u36 Z1775 36),(R u36 Z2655 36),Z4021⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4141,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1109 85),(R Z2035 u56 56),(R u57 Z3117 57)⟩,⟨(R u1 Z415 1),(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2336,Z3559⟩,⟨Z700,Z1608,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3942⟩,⟨Z926,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2700,Z4041⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4161,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1166 85),Z2135,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z474 12),Z1507,Z2361,Z3665⟩,⟨(R u15 (R u12 Z778 12) 15),(R (R Z1657 u92 92) u128 128),Z2541,Z3981⟩,⟨(R u91 Z982 91),(R u101 Z1895 101),(R u120 Z2794 120),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4099,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1048 21),Z1957,(R (R u120 Z2906 120) u128 128)⟩,⟨(R Z272 u5 5),Z1219,(R (R Z2217 u105 105) u123 123),Z3415⟩,⟨(R u15 (R u12 Z519 12) 15),Z1537,Z2390,Z3816⟩,⟨Z823,Z1756,Z2626,Z4006⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4127,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1076,(R u101 Z1996 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨Z372,Z1305,(R u37 Z2287 37),Z3519⟩,⟨Z618,(R u15 Z1563 15),Z2420,Z3904⟩,⟨Z899,Z1808,Z2662,Z4026⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4146,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1128,Z2052,Z3168⟩,⟨(R u65 Z434 65),(R u21 Z1455 21),Z2343,Z3602⟩,⟨Z722,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2470,Z3947⟩,⟨Z933,(R u37 Z1873 37),(R u37 (R u21 Z2720 21) 37),Z4045⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u85 Z1170 85),(R (R Z2142 u58 58) u170 170),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z484,Z1513,Z2367,Z3689⟩,⟨(R u15 (R u12 Z783 12) 15),(R u37 (R u1 Z1672 1) 37),Z2560,Z3987⟩,⟨Z992,(R u101 (R Z1904 u69 69) 101),Z2823,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4114,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1057 21),(R u37 Z1961 37),(R (R u120 Z2910 120) u128 128)⟩,⟨Z288,(R u120 Z1224 120),(R (R Z2222 u105 105) u123 123),Z3488⟩,⟨(R u91 Z554 91),Z1541,(R u15 Z2395 15),Z3821⟩,⟨Z830,(R Z1761 u100 100),(R (R Z2642 u113 113) u123 123),Z4012⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4132,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1081 21),Z2011,(R u122 (R u121 Z2980 121) 122)⟩,⟨Z402,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3525⟩,⟨Z654,Z1583,Z2435,Z3909⟩,⟨Z906,(R u36 Z1819 36),Z2677,Z4031⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4151,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1132 21),(R u57 Z2067 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z460 12),(R u85 Z1481 85),Z2348,Z3635⟩,⟨(R u15 Z731 15),Z1634,(R Z2482 u128 128),Z3952⟩,⟨Z946,(R u37 Z1879 37),Z2770,Z4065⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1188,(R u122 Z2159 122),Z3317⟩,⟨Z502,Z1517,Z2371,Z3696⟩,⟨(R u12 Z788 12),(R u101 (R u65 Z1698 65) 101),(R (R Z2567 u58 58) u178 178),Z3991⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1908 37),(R Z2830 u56 56),Z4085⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4118,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1062 85),(R u37 Z1971 37),(R u57 Z2925 57)⟩,⟨(R Z297 u69 69),(R u120 Z1228 120),Z2261,Z3495⟩,⟨(R u12 Z567 12),Z1546,(R u15 Z2401 15),Z3854⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1771 36),Z2647,Z4016⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4136,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1104 85),(R u36 Z2022 36),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨Z406,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2330,Z3548⟩,⟨(R (R Z668 u69 69) u79 79),(R u91 Z1592 91),Z2450,Z3915⟩,⟨Z922,(R u36 Z1828 36),(R u120 Z2684 120),Z4036⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4157,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1144 21),(R u57 Z2080 57),Z3211⟩,⟨(R u12 Z470 12),Z1501,Z2354,Z3645⟩,⟨(R (R u15 Z747 15) u143 143),(R Z1653 u92 92),(R Z2486 u128 128),Z3956⟩,⟨(R u91 Z970 91),(R u101 Z1890 101),(R u120 Z2790 120),Z4070⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1196,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3322⟩,⟨(R Z506 u76 76),Z1521,Z2377,Z3746⟩,⟨Z793,(R u36 Z1725 36),Z2606,Z3997⟩,⟨Z1028,(R Z1931 u166 166),(R u120 Z2840 120),Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4094,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1040 u92 92),(R u101 Z1938 101),(R u120 Z2897 120)⟩,⟨(R (R Z192 u76 76) u100 100),Z1216,Z2203,Z3376⟩,⟨(R u15 (R u12 Z513 12) 15),Z1530,Z2387,Z3810⟩,⟨Z817,Z1732,(R Z2617 u179 179),Z4002⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4124,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1069 85),(R u101 Z1986 101),(R u122 (R u121 Z2973 121) 122)⟩,⟨Z333,Z1288,(R u37 Z2278 37),Z3505⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1557,Z2413,Z3900⟩,⟨Z896,Z1782,Z2656,Z4023⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4142,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1110 85),(R u120 Z2045 120),(R u57 Z3118 57)⟩,⟨(R u1 Z417 1),Z1447,Z2340,Z3560⟩,⟨Z718,Z1614,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3943⟩,⟨Z930,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u37 (R u21 Z2710 21) 37),Z4042⟩⟩,⟨⟨⟨Z141,Z4165,Z141,Z141⟩,(R u85 Z1167 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z475 12),Z1510,Z2362,Z3666⟩,⟨(R u15 Z780 15),(R (R Z1658 u92 92) u128 128),Z2547,Z3982⟩,⟨Z985,(R u101 Z1896 101),(R u120 Z2795 120),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4100,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1049 21),Z1958,(R (R u120 Z2907 120) u128 128)⟩,⟨Z284,(R u120 Z1221 120),(R Z2218 u105 105),Z3417⟩,⟨(R u12 Z521 12),Z1538,(R u15 Z2391 15),Z3817⟩,⟨(R (R Z824 u76 76) u79 79),Z1758,Z2630,Z4007⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4128,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1077 21),(R u101 Z1997 101),(R u122 (R u121 Z2977 121) 122)⟩,⟨Z373,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3521⟩,⟨(R Z643 u5 5),(R u15 Z1569 15),Z2425,Z3905⟩,⟨Z901,Z1811,(R u36 Z2663 36),Z4027⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4147,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1129,(R u120 Z2053 120),Z3178⟩,⟨(R u65 Z443 65),(R u21 Z1458 21),Z2344,Z3604⟩,⟨Z723,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2472,Z3948⟩,⟨Z934,(R u37 Z1874 37),(R u101 (R u85 Z2736 85) 101),Z4047⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1171 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z491,Z1514,Z2368,Z3690⟩,⟨(R u15 (R u12 Z784 12) 15),(R u37 (R u1 Z1677 1) 37),(R (R Z2562 u58 58) u178 178),Z3988⟩,⟨Z1001,Z1905,Z2824,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4115,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1962 37),(R (R u120 Z2911 120) u128 128)⟩,⟨Z291,Z1225,Z2250,Z3489⟩,⟨(R u91 Z558 91),Z1542,(R u15 Z2398 15),Z3823⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1762 u100 100),(R (R Z2644 u113 113) u123 123),Z4013⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4133,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1083 21),(R u36 Z2016 36),(R u122 (R u121 Z2981 121) 122)⟩,⟨Z403,(R u122 Z1334 122),(R u101 Z2317 101),Z3545⟩,⟨Z663,(R u91 Z1584 91),Z2437,Z3910⟩,⟨Z908,(R u36 Z1821 36),(R u120 Z2678 120),Z4032⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4152,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1133 21),(R u57 Z2070 57),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u12 Z462 12),(R u85 Z1487 85),Z2349,Z3639⟩,⟨(R u15 Z734 15),Z1635,Z2483,Z3953⟩,⟨(R Z957 u27 27),(R u37 Z1880 37),Z2771,Z4066⟩⟩,⟨⟨(R u12 Z158 12),Z1190,(R Z2165 u105 105),Z3318⟩,⟨Z503,Z1518,Z2373,Z3697⟩,⟨(R u12 Z789 12),Z1712,(R u122 Z2582 122),Z3992⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1910 37),(R u120 Z2837 120),Z4086⟩⟩⟩,⟨⟨⟨⟨Z35,Z4119,Z35,Z35⟩,(R u85 Z1064 85),(R u37 Z1972 37),(R u57 Z2926 57)⟩,⟨(R Z298 u69 69),Z1229,(R (R Z2271 u76 76) u100 100),Z3496⟩,⟨(R u12 Z570 12),Z1548,(R u15 Z2402 15),Z3866⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1772 36),Z2649,Z4017⟩⟩,⟨⟨⟨Z87,Z4138,Z87,Z87⟩,(R u85 Z1106 85),(R u36 Z2024 36),(R u57 Z3106 57)⟩,⟨(R u1 Z408 1),(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z2332,Z3551⟩,⟨(R (R Z670 u69 69) u79 79),(R u91 Z1597 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3916⟩,⟨Z923,(R u36 Z1831 36),(R u120 Z2686 120),Z4037⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4158,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1156 85),Z2086,Z3231⟩,⟨(R u12 Z471 12),Z1503,Z2356,Z3651⟩,⟨(R (R u15 Z748 15) u143 143),(R (R Z1654 u92 92) u128 128),(R Z2487 u128 128),Z3958⟩,⟨(R u91 Z971 91),(R u101 Z1891 101),(R u120 Z2791 120),Z4071⟩⟩,⟨⟨Z173,Z1199,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3323⟩,⟨(R Z508 u76 76),Z1524,Z2382,Z3747⟩,⟨(R u12 Z794 12),(R u36 Z1726 36),Z2610,Z3998⟩,⟨(R Z1036 u92 92),(R u101 Z1932 101),(R u120 Z2841 120),Z4090⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
