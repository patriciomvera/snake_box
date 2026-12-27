import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2695527 : Store4 := (node (node (node (node (node (lf 57349) (lf 3288703013) (lf 1008927827197329612) (lf 136351656640566)) (node (lf 927837190414786694) (lf 4026966036) (lf 16175177901) (lf 927837190414786694)) (node (lf 100615985488019) (lf 1613893) (lf 3350935) (lf 100615985488019)) (node (lf 55528357437477) (lf 62128917192783) (lf 100065222246416) (lf 55528357437477))) (node (node (lf 11074117765) (lf 401455) (lf 9445746397716005126304) (lf 131955757547606)) (node (lf 1220629) (lf 1107989974220161190) (lf 132507057856689) (lf 1220629)) (node (lf 17593863946248) (lf 5839118407) (lf 3309863) (lf 17593863946248)) (node (lf 125906229502117) (lf 14698602707) (lf 131951596797976) (lf 125906229502117))) (node (node (lf 11208417415) (lf 35737416572945) (lf 1062977070777794724) (lf 11208417415)) (node (lf 117110136316053) (lf 12685107381) (lf 16577781943) (lf 117110136316053)) (node (lf 105014166282391) (lf 4698177544) (lf 3342661) (lf 105014166282391)) (node (lf 127005338443943) (lf 5839044630) (lf 100066161770526) (lf 127005338443943))) (node (node (lf 84122371432583) (lf 132503030833297) (lf 136904835915945) (lf 84122371432583)) (node (lf 47830836371475) (lf 35738221944865) (lf 17248952513) (lf 47830836371475)) (node (lf 53330676293649) (lf 14027432077) (lf 3195245) (lf 53330676293649)) (node (lf 22542538801160) (lf 136354475983060) (lf 126455112319016) (lf 22542538801160)))) (node (node (node (lf 1204357) (lf 7315234853) (lf 123710025097375) (lf 125357211287616)) (node (lf 7674638256168252850316) (lf 103366241173652) (lf 925799) (lf 7674638256168252850316)) (node (lf 118208171532423) (lf 5704818693) (lf 3277079) (lf 118208171532423)) (node (lf 55528894341157) (lf 7584096337) (lf 126453501706256) (lf 55528894341157))) (node (node (lf 13221798021) (lf 12819226791) (lf 59930162274341) (lf 126459138850916)) (node (lf 29138736029701) (lf 9076653868811560468630) (lf 1153054011597390000) (lf 29138736029701)) (node (lf 10805780629) (lf 6912794631) (lf 3244331) (lf 10805780629)) (node (lf 1368103) (lf 6174711876) (lf 1474612) (lf 1368103))) (node (node (lf 1122313) (lf 91882494582086001678942224) (lf 128108608413863) (lf 1122313)) (node (lf 954862087250813060) (lf 12685058221) (lf 140754200477928) (lf 954862087250813060)) (node (lf 8191075032088930599054) (lf 22146564172) (lf 3195211) (lf 8191075032088930599054)) (node (lf 100617059360903) (lf 14430036119) (lf 123155906297886) (lf 100617059360903))) (node (node (lf 92919001325701) (lf 132504104607889) (lf 136905372803241) (lf 92919001325701)) (node (lf 47832446984199) (lf 35738154827808) (lf 141303956119745) (lf 47832446984199)) (node (lf 106113677910169) (lf 15906611405) (lf 3244399) (lf 106113677910169)) (node (lf 792726454291169416) (lf 14967087323) (lf 105565196386356) (lf 792726454291169416)))) (node (node (node (lf 2483101701) (lf 15906250925) (lf 1843297) (lf 123159530176596)) (node (lf 14295127719955) (lf 1499191) (lf 843823) (lf 14295127719955)) (node (lf 7896026205551422750854) (lf 55531042021381) (lf 3326235) (lf 7896026205551422750854)) (node (lf 10773348927599370608644) (lf 101553901350691461298487312) (lf 92369177608216) (lf 10773348927599370608644))) (node (node (lf 4764803079) (lf 1450033) (lf 59380406452260) (lf 4764803079)) (node (lf 10182836929063844724740) (lf 12550824091) (lf 1859795) (lf 10182836929063844724740)) (node (lf 102815008776339) (lf 127008023044231) (lf 3211569) (lf 102815008776339)) (node (lf 56628540153895) (lf 117112149942421) (lf 1753174) (lf 56628540153895))) (node (node (lf 22541666164741) (lf 132503030849705) (lf 9076843046387410583718) (lf 22541666164741)) (node (lf 47830433718291) (lf 106115691372719) (lf 17181802684) (lf 47830433718291)) (node (lf 35736342749209) (lf 14631420108) (lf 3342667) (lf 35736342749209)) (node (lf 1035923583082487942) (lf 14430150809) (lf 136350046027806) (lf 1035923583082487942))) (node (node (lf 112161729912964) (lf 12550840499) (lf 1941613) (lf 112161729912964)) (node (lf 84023517546408279781031942) (lf 141300197744817) (lf 3187075) (lf 84023517546408279781031942)) (node (lf 106113677861009) (lf 647239) (lf 3252619) (lf 106113677861009)) (node (lf 1044931881915957384) (lf 53332555767885) (lf 131953475846196) (lf 1044931881915957384)))) (node (node (node (lf 4630814725) (lf 12684992653) (lf 6510215200) (lf 136353669906516)) (node (lf 14161207443) (lf 3691298838) (lf 7584194609) (lf 14161207443)) (node (lf 18143619768329) (lf 125908377182341) (lf 3227941) (lf 18143619768329)) (node (lf 99517145063557) (lf 1080987069898670284) (lf 117657945423896) (lf 99517145063557))) (node (node (lf 11208302727) (lf 62126769446959) (lf 1062977070778040516) (lf 11208302727)) (node (lf 117108257235091) (lf 173727132655660) (lf 16712130791) (lf 117108257235091)) (node (lf 119857371898002) (lf 4765294601) (lf 3326269) (lf 119857371898002)) (node (lf 10847144907794660253702) (lf 990909030104334484) (lf 1966192) (lf 10847144907794660253702))) (node (node (lf 1677860873) (lf 106114751766697) (lf 136904835916005) (lf 1677860873)) (node (lf 30238247673863) (lf 105015642808479) (lf 17249018097) (lf 30238247673863)) (node (lf 53330676293663) (lf 6241755205) (lf 3293533) (lf 53330676293663)) (node (lf 22542605918217) (lf 16711950549) (lf 116559507521576) (lf 22542605918217))) (node (node (lf 113810124972175) (lf 12550824083) (lf 1639371844329504812) (lf 113810124972175)) (node (lf 118208171548823) (lf 1153027620231151776) (lf 3260675) (lf 118208171548823)) (node (lf 1008911880453079192) (lf 13893165199) (lf 1179664) (lf 1008911880453079192)) (node (lf 1433773) (lf 14832853205) (lf 123157516910646) (lf 1433773))))) (node (node (node (node (lf 155653) (lf 4094042157) (lf 123710025195735) (lf 116561118134336)) (node (lf 6493974569610265067656) (lf 3557064724) (lf 15906676941) (lf 6493974569610265067656)) (node (lf 118208171532435) (lf 5704884293) (lf 3211529) (lf 118208171532435)) (node (lf 29139809902597) (lf 6510223437) (lf 116557896908816) (lf 29139809902597))) (node (node (lf 13221601413) (lf 385063) (lf 15504023779) (lf 125359358771296)) (node (lf 29138736029715) (lf 1107989974220161174) (lf 1153054011597586640) (lf 29138736029715)) (node (lf 17593863929864) (lf 5302181895) (lf 3326247) (lf 17593863929864)) (node (lf 125906229436549) (lf 14430134419) (lf 136349643374616) (lf 125906229436549))) (node (node (lf 13355901063) (lf 62126769446953) (lf 1892455) (lf 13355901063)) (node (lf 117110136283269) (lf 106115557138605) (lf 16577650871) (lf 117110136283269)) (node (lf 122608365609119) (lf 5369282568) (lf 3211591) (lf 122608365609119)) (node (lf 100616656707719) (lf 5839044630) (lf 105563719991326) (lf 100616656707719))) (node (node (lf 92918464454791) (lf 106114751733905) (lf 136905372803301) (lf 92918464454791)) (node (lf 47832446984211) (lf 4362567728) (lf 17248821441) (lf 47832446984211)) (node (lf 10625612834976808763408) (lf 14832738501) (lf 3309933) (lf 10625612834976808763408)) (node (lf 26391030841352) (lf 123159665344664) (lf 131952670539816) (lf 26391030841352)))) (node (node (node (lf 1204359) (lf 7315365933) (lf 122610245099679) (lf 126456722931776)) (node (lf 7674638256168252850312) (lf 99517749035156) (lf 925775) (lf 7674638256168252850312)) (node (lf 118209782210711) (lf 6778560517) (lf 3293463) (lf 118209782210711)) (node (lf 55528894275589) (lf 6510223377) (lf 131951059927056) (lf 55528894275589))) (node (node (lf 1105927) (lf 11745419407) (lf 7248584772) (lf 131956697071716)) (node (lf 46730922074117) (lf 12819341499) (lf 1153054011328954544) (lf 46730922074117)) (node (lf 10268876937) (lf 56630687948871) (lf 3309867) (lf 10268876937)) (node (lf 30239724216359) (lf 6174711828) (lf 1490998) (lf 30239724216359))) (node (node (lf 22541666164743) (lf 91882494649641645491191824) (lf 1108013067185963206) (lf 22541666164743)) (node (lf 1237015) (lf 864795044787683500) (lf 17248788669) (lf 1237015)) (node (lf 8191210140627843072142) (lf 1695949) (lf 3244363) (lf 8191210140627843072142)) (node (lf 127005875364007) (lf 9076798001593970114710) (lf 125354929586206) (lf 127005875364007))) (node (node (lf 92919001391241) (lf 8855234388183685070992) (lf 1117024664621465828) (lf 92919001391241)) (node (lf 84022336846697872777953286) (lf 106115691421857) (lf 141303419248833) (lf 84022336846697872777953286)) (node (lf 106113677910161) (lf 1695823) (lf 3285391) (lf 106113677910161)) (node (lf 1044931881915957412) (lf 14698569883) (lf 123157382692916) (lf 1044931881915957412)))) (node (node (node (lf 4630585349) (lf 12684992677) (lf 53332555735073) (lf 125358553464916)) (node (lf 10134659219) (lf 450598) (lf 647215) (lf 10134659219)) (node (lf 1253401) (lf 11953940565911115702276) (lf 3178785) (lf 1253401)) (node (lf 99517413531813) (lf 132506252353743) (lf 98966247473176) (lf 99517413531813))) (node (node (lf 2617434119) (lf 35737416622121) (lf 130307497681061) (lf 2617434119)) (node (lf 10182981044251920580612) (lf 855787295844221082) (lf 1859763) (lf 10182981044251920580612)) (node (lf 120409073901723) (lf 117661570228358) (lf 3178813) (lf 120409073901723)) (node (lf 56627600613383) (lf 14832804037) (lf 1835104) (lf 56627600613383))) (node (node (lf 1677795333) (lf 106114751783057) (lf 1108013067185733798) (lf 1677795333)) (node (lf 17044108140551) (lf 106115691372703) (lf 17181671612) (lf 17044108140551)) (node (lf 53328528793625) (lf 5436448837) (lf 3293521) (lf 53328528793625)) (node (lf 1035927981531652230) (lf 16711950551) (lf 98967321215016) (lf 1035927981531652230))) (node (node (lf 87420906365063) (lf 12148170899) (lf 62129722662989) (lf 87420906365063)) (node (lf 100615582834835) (lf 141300197744801) (lf 3195139) (lf 100615582834835)) (node (lf 123708011454617) (lf 14027448519) (lf 3187075) (lf 123708011454617)) (node (lf 1044931881915941000) (lf 191321466445900) (lf 105565330604086) (lf 1044931881915941000)))) (node (node (node (lf 9463472261) (lf 15906349229) (lf 53332488618016) (lf 123159664394326)) (node (lf 12013756563) (lf 105015642841239) (lf 7583965233) (lf 12013756563)) (node (lf 144128933447761928) (lf 116561924366468) (lf 3309861) (lf 144128933447761928)) (node (lf 125906229469349) (lf 1080978823360118928) (lf 123155503644696) (lf 125906229469349))) (node (node (lf 13355786375) (lf 35737416605737) (lf 1062977070778040484) (lf 13355786375)) (node (lf 117110136283283) (lf 173726931255340) (lf 16712130775) (lf 117110136283283)) (node (lf 119859250970779) (lf 5436399625) (lf 3350935) (lf 119859250970779)) (node (lf 10847144912193109417990) (lf 1761367) (lf 2031736) (lf 10847144912193109417990))) (node (node (lf 2751602697) (lf 132503030833321) (lf 128108608659625) (lf 2751602697)) (node (lf 47830433718279) (lf 864796144299262110) (lf 17249018081) (lf 47830433718279)) (node (lf 35736342700049) (lf 7315497029) (lf 3342685) (lf 35736342700049)) (node (lf 26940786663433) (lf 15101239449) (lf 117659019165736) (lf 26940786663433))) (node (node (lf 96217938911367) (lf 1482805) (lf 1639370194458083372) (lf 96217938911367)) (node (lf 100615582834823) (lf 9445602264933595480224) (lf 3293443) (lf 100615582834823)) (node (lf 1008911880453030032) (lf 1712209) (lf 86871082516496) (lf 1008911880453030032)) (node (lf 1532077) (lf 15101305045) (lf 125356540198966) (lf 1532077))))) (node (node (node (node (lf 141838207991812) (lf 7315267629) (lf 123710025195679) (lf 117660629778496)) (node (lf 7674566190327676371080) (lf 32988905898004) (lf 15906676909) (lf 7674566190327676371080)) (node (lf 118209782145171) (lf 6778626117) (lf 3178773) (lf 118209782145171)) (node (lf 55528894308389) (lf 7583965261) (lf 117657408552976) (lf 55528894308389))) (node (node (lf 11074183301) (lf 11879702695) (lf 15436906723) (lf 126458870415456)) (node (lf 46730922074131) (lf 1107986125593821334) (lf 1153054011597586608) (lf 46730922074131)) (node (lf 10805780631) (lf 6912925767) (lf 3162411) (lf 10805780631)) (node (lf 810742502202318980) (lf 1744981) (lf 1294366) (lf 810742502202318980))) (node (node (lf 13356032135) (lf 62125695639569) (lf 6912794663) (lf 13356032135)) (node (lf 954846693886673028) (lf 12953559221) (lf 2039929) (lf 954846693886673028)) (node (lf 122606218043535) (lf 5369266184) (lf 3342663) (lf 122606218043535)) (node (lf 127005875314855) (lf 14967038163) (lf 116558836432926) (lf 127005875314855))) (node (node (lf 92919001325703) (lf 132504104607913) (lf 132506789388457) (lf 92919001325703)) (node (lf 47830836371463) (lf 4362567712) (lf 141303956250849) (lf 47830836371463)) (node (lf 10625756967207516225552) (lf 15906480325) (lf 3342701) (lf 10625756967207516225552)) (node (lf 26391030824968) (lf 136354475983000) (lf 136350717116456) (lf 26391030824968)))) (node (node (node (lf 9798992004) (lf 11879686309) (lf 122609976598687) (lf 131954281152576)) (node (lf 1204243) (lf 846776247694688404) (lf 925743) (lf 1204243)) (node (lf 118209782145159) (lf 55531042086981) (lf 3326231) (lf 118209782145159)) (node (lf 10773132750418941878276) (lf 7583965201) (lf 1245208) (lf 10773132750418941878276))) (node (node (lf 1543577607) (lf 12819226767) (lf 7248584740) (lf 136355548954736)) (node (lf 46732801155093) (lf 12685107355) (lf 2023651) (lf 46732801155093)) (node (lf 720660063086346376) (lf 12027736550504854511622) (lf 3326251) (lf 720660063086346376)) (node (lf 56628003282983) (lf 5704810516) (lf 1572928) (lf 56628003282983))) (node (node (lf 1677795335) (lf 106114751783081) (lf 1108013067185963174) (lf 1677795335)) (node (lf 17044108140563) (lf 106115691405495) (lf 15906611389) (lf 17044108140563)) (node (lf 8191210140077751713934) (lf 1794253) (lf 3260747) (lf 8191210140077751713934)) (node (lf 127005875298439) (lf 15101255893) (lf 126454441230366) (lf 127005875298439))) (node (node (lf 684626317392527492) (lf 8855301943827497320592) (lf 1080992019110461608) (lf 684626317392527492)) (node (lf 84023517438318590189256710) (lf 141300197744829) (lf 1157561459784024256) (lf 84023517438318590189256710)) (node (lf 123705863954577) (lf 5436465223) (lf 3309935) (lf 123705863954577)) (node (lf 8560081976655523119240) (lf 999920078253867162) (lf 125356405981236) (lf 8560081976655523119240)))) (node (node (node (lf 2483200005) (lf 11611185293) (lf 6510313552) (lf 126458065109076)) (node (lf 14161191059) (lf 450582) (lf 1648379043114500142) (lf 14161191059)) (node (lf 18143619768341) (lf 125908377247941) (lf 3211553) (lf 18143619768341)) (node (lf 95119098552453) (lf 132505178595473) (lf 105563317338136) (lf 95119098552453))) (node (node (lf 4764917767) (lf 62125695688745) (lf 130307766132901) (lf 4764917767)) (node (lf 10182981059645083369476) (lf 1548349) (lf 1728691) (lf 10182981059645083369476)) (node (lf 120409073868947) (lf 126457663250566) (lf 3244349) (lf 120409073868947)) (node (lf 56628540203047) (lf 14832803989) (lf 1867876) (lf 56628540203047))) (node (node (lf 2751537157) (lf 132504104607919) (lf 1108012517094375590) (lf 2751537157)) (node (lf 30238650343447) (lf 106115691307167) (lf 15839494332) (lf 30238650343447)) (node (lf 35736342749201) (lf 6241787981) (lf 3178845) (lf 35736342749201)) (node (lf 1384489) (lf 15101255833) (lf 100066832859176) (lf 1384489))) (node (node (lf 96216999387271) (lf 12550856883) (lf 62129722662957) (lf 96216999387271)) (node (lf 87421443301511) (lf 869299194305052832) (lf 3227907) (lf 87421443301511)) (node (lf 123708011454609) (lf 14966989007) (lf 3219847) (lf 123708011454609)) (node (lf 385069) (lf 191321265045580) (lf 116560447045686) (lf 385069)))) (node (node (node (lf 10000343173) (lf 1433647) (lf 15101304993) (lf 125358687682646)) (node (lf 14161240211) (lf 105015642742935) (lf 62129655382064) (lf 14161240211)) (node (lf 17593863946260) (lf 125358017388676) (lf 3211559) (lf 17593863946260)) (node (lf 125905424130181) (lf 14430150867) (lf 125354526933016) (lf 125905424130181))) (node (node (lf 11208351879) (lf 62125695672361) (lf 1044961022799544484) (lf 11208351879)) (node (lf 99516071190661) (lf 106115557187765) (lf 16712130743) (lf 99516071190661)) (node (lf 119859250946194) (lf 5436383241) (lf 3178821) (lf 119859250946194)) (node (lf 100617059377319) (lf 712774) (lf 92369580261406) (lf 100617059377319))) (node (node (lf 2751668233) (lf 106114751766673) (lf 136905372803303) (lf 2751668233)) (node (lf 47832447000599) (lf 860289795624386718) (lf 17249018049) (lf 47832447000599)) (node (lf 53328528744465) (lf 7315628109) (lf 3318163) (lf 53328528744465)) (node (lf 26940786647049) (lf 16711852185) (lf 123156577386536) (lf 26940786647049))) (node (node (lf 113810124955783) (lf 33538661720085) (lf 16175177957) (lf 113810124955783)) (node (lf 118207768879239) (lf 1153027620231053472) (lf 3318163) (lf 118207768879239)) (node (lf 1351717) (lf 6510223439) (lf 92368640737296) (lf 1351717)) (node (lf 12483674284) (lf 15101305037) (lf 126456051843126) (lf 12483674284))))) (node (node (node (node (lf 1106053) (lf 4094009381) (lf 123710025162911) (lf 123158187999296)) (node (lf 7674638247921714299016) (lf 103366241173668) (lf 1080994217999302828) (lf 7674638247921714299016)) (node (lf 100615985488007) (lf 6778691653) (lf 3277077) (lf 100615985488007)) (node (lf 55528088969221) (lf 62128917192781) (lf 125353990062096) (lf 55528088969221))) (node (node (lf 13221666949) (lf 12819243183) (lf 1876069) (lf 131956428636256)) (node (lf 46732801122323) (lf 1107989974220062870) (lf 1085497268139327664) (lf 46732801122323)) (node (lf 10268893321) (lf 5839052807) (lf 3195179) (lf 10268893321)) (node (lf 1026915284316102788) (lf 51132995510293) (lf 1376296) (lf 1026915284316102788))) (node (node (lf 7305658333200028598407) (lf 91880723694654925561987088) (lf 6912786470) (lf 7305658333200028598407)) (node (lf 954862087250813074) (lf 12953559213) (lf 17249018089) (lf 954862087250813074)) (node (lf 7010483411371519295630) (lf 647245) (lf 3162443) (lf 7010483411371519295630)) (node (lf 127004935774343) (lf 16577716439) (lf 117658348077086) (lf 127004935774343))) (node (node (lf 84122371432581) (lf 132503030800529) (lf 136904835899561) (lf 84122371432581)) (node (lf 47832447049751) (lf 4362469408) (lf 141303956250817) (lf 47832447049751)) (node (lf 88521357598865) (lf 13758931085) (lf 3211631) (lf 88521357598865)) (node (lf 128104447385737) (lf 136354475966616) (lf 100067638165556) (lf 128104447385737)))) (node (node (node (lf 1409359877) (lf 12685025453) (lf 1008928926708908190) (lf 117661971955796)) (node (lf 1543675923) (lf 103366241058964) (lf 843855) (lf 1543675923)) (node (lf 7895918115861830975622) (lf 46734412128261) (lf 3293467) (lf 7895918115861830975622)) (node (lf 10773348923201055662084) (lf 62128917192721) (lf 86871619387416) (lf 10773348923201055662084))) (node (node (lf 2617319431) (lf 855780697969049742) (lf 6778552356) (lf 2617319431)) (node (lf 46732801122309) (lf 12819325083) (lf 2023603) (lf 46732801122309)) (node (lf 18924945435) (lf 127008023109831) (lf 3178801) (lf 18924945435)) (node (lf 30239321546759) (lf 50583239688212) (lf 1736788) (lf 30239321546759))) (node (node (lf 2751537159) (lf 97318524493969) (lf 1044962122311188646) (lf 2751537159)) (node (lf 30238247673875) (lf 106115691405471) (lf 17181802716) (lf 30238247673875)) (node (lf 1318945) (lf 1794255) (lf 3293515) (lf 1318945)) (node (lf 819750800968704134) (lf 16711868629) (lf 131951999451166) (lf 819750800968704134))) (node (node (lf 756688309476966532) (lf 12282405043) (lf 1117024664621465768) (lf 756688309476966532)) (node (lf 84023517546408279848181766) (lf 106115691323553) (lf 3162371) (lf 84023517546408279848181766)) (node (lf 123708011454623) (lf 663631) (lf 3342703) (lf 123708011454623)) (node (lf 1044928033423917192) (lf 1810525) (lf 126455917625396) (lf 1044928033423917192)))) (node (node (node (lf 4630683653) (lf 15906218149) (lf 6510313504) (lf 131955623329876)) (node (lf 10403111059) (lf 3691298838) (lf 1974385) (lf 10403111059)) (node (lf 13745439023113) (lf 125907840311429) (lf 3178789) (lf 13745439023113)) (node (lf 125905692598437) (lf 132506252353681) (lf 116558433779736) (lf 125905692598437))) (node (node (lf 4765048839) (lf 35737416622097) (lf 130307497435301) (lf 4765048839)) (node (lf 99516071190675) (lf 35738221977645) (lf 135255098540210) (lf 99516071190675)) (node (lf 102265185853586) (lf 5436399685) (lf 3277117) (lf 102265185853586)) (node (lf 56628540137479) (lf 121510330671253) (lf 1884262) (lf 56628540137479))) (node (node (lf 22541666230281) (lf 132503030849681) (lf 132506789404901) (lf 22541666230281)) (node (lf 47830836387863) (lf 105015911309471) (lf 140753327849660) (lf 47830836387863)) (node (lf 53328528793617) (lf 7315529805) (lf 3277149) (lf 53328528793617)) (node (lf 26940786663461) (lf 16711868569) (lf 105564391079976) (lf 26940786663461))) (node (node (lf 96217938927759) (lf 12282388627) (lf 62129722466349) (lf 96217938927759)) (node (lf 100615985504407) (lf 1153027620231151792) (lf 3252619) (lf 100615985504407)) (node (lf 1008894837821472912) (lf 14966972615) (lf 83572547584016) (lf 1008894837821472912)) (node (lf 19998818348) (lf 15101305051) (lf 117659958689846) (lf 19998818348)))) (node (node (node (lf 11074084997) (lf 3288719399) (lf 17248821409) (lf 126458199326806)) (node (lf 7748434236364146507923) (lf 855784546461073558) (lf 132507057856721) (lf 7748434236364146507923)) (node (lf 13745371906056) (lf 1630279) (lf 3227943) (lf 13745371906056)) (node (lf 99517413499013) (lf 14295916691) (lf 126454038577176) (lf 99517413499013))) (node (node (lf 13355835527) (lf 62126769446957) (lf 1062975421309026468) (lf 13355835527)) (node (lf 117108257235077) (lf 12953559227) (lf 16577781975) (lf 117108257235077)) (node (lf 1302559) (lf 5369282628) (lf 3293509) (lf 1302559)) (node (lf 96218610196615) (lf 712726) (lf 98966650126366) (lf 96218610196615))) (node (node (lf 79790579942186610048679940) (lf 132504104607917) (lf 132506789404841) (lf 79790579942186610048679940)) (node (lf 30238650327059) (lf 1581121) (lf 17248952545) (lf 30238650327059)) (node (lf 53330676293657) (lf 14027432133) (lf 3178861) (lf 53330676293657)) (node (lf 26391030841380) (lf 16711950489) (lf 125355600674856) (lf 26391030841380))) (node (node (lf 113811198828687) (lf 4026966052) (lf 16175177933) (lf 113811198828687)) (node (lf 118209782161559) (lf 1153027620096835744) (lf 3326211) (lf 118209782161559)) (node (lf 29140078370853) (lf 7583965263) (lf 98965710602256) (lf 29140078370853)) (node (lf 1417261) (lf 14832804045) (lf 131953610063926) (lf 1417261))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9a317c3250779 0xa8a14fc29f095e 0x2b414042a784de 0x18ce056811c8c63) (w 0x7dc31ac1ab0525 0x13dc28b8529031e 0x1427784f509e2 0x18e6259844c8c6f)) (q (w 0x164090463b895e 0x18fe07382948c7b 0x190605b80bd0019 0x190e13b82750279) (w 0x19162f8847d0bd9 0x191e16782d503f9 0x7f2324c5750a4d 0x3042d7464b8326))) (q (q (w 0x12bc144464d8b52 0x194612c81fc8c9f 0x1352329c26505fd 0x17d232ac3ef08e2) (w 0x135a32bc5e70182 0x13f4285465988fa 0x14ac2ae854e89fb 0xa22285c1f70692)) (q (w 0x3232dc0bb04e6 0xb14269465d8176 0x7dc280852c8cbf 0x198618f83bc8a5b) (w 0x198e16981c3053d 0x1432332c26f0511 0x8340fe450d8a02 0x19a623f84d68ccf)))) (q (q (q (w 0x19ae0e284c108a5 0x135a336c1bd053d 0x14ac0fb466f88e2 0x19c626182a48a57) (w 0x19ce07d80f30019 0xb9a32ec0c30cb9 0x53c17446758486 0x56417346778462)) (q (w 0x19ee2b884f48cf3 0xee233ec2c903f9 0xb0433e467f87de 0x1433d854a8cfb) (w 0x9bc145467b8692 0x1a0e0c2842e8d03 0x7f227fc50109fd 0xa2c14482d70426))) (q (q (w 0x12da280c26f054e 0x6140ef468584ea 0x1a2613a81fc8d0f 0x1822345c1850861) (w 0xe2420d468d860e 0x1a4602e83428d1f 0x3741e146938712 0x1a5e06b81208d2b)) (q (w 0x132234cc0cb0241 0x1a76224869b8972 0x7da34fc3070751 0x13d427b85298a52) (w 0xc1c1d746a1800a 0x13dc27a80048d47 0x8a411282f689eb 0x1a9602b812089ef))))) (q (q (q (q (w 0x12da1afc35f0635 0xa40d246a78742 0x1aa602e8340834b 0x15ba355c3070bd9) (w 0x15d427946ad8a5a 0x159e24a80050ace 0x169a357c3070bf5 0x1a2415146b180ba)) (q (w 0xa1a359c1cb0d13 0x1740f146b584de 0x1ae60e081fc8d6f 0xa0a35dc0ad075d) (w 0x1aec2d446bd815a 0x1afe0d086b48d77 0xd22360c3650635 0xaf40fe454b8a96))) (q (q (w 0xc6e014831a857b 0xa22361c0250511 0x136426446c58426 0x1b260af85ac8d8f) (w 0x1062365c0ad0b51 0x121421d46cd82be 0x13c427780048d9f 0xf0a278c0d909df)) (q (w 0x36409046d18196 0x1b5626e85ac8da7 0xd4234bc1530d2d 0x1b321fcc3ff07f2) (w 0x16b4366c5b90712 0x163434e84dd09b2 0x1b5e18c843c8d3b 0x48a36cc05d0241)))) (q (q (q (w 0x6140f046db8152 0x1b4618f86d08dbb 0x12da36ec05d0db9 0x16e21cfc39f04ee) (w 0xd841cc46df8486 0x105a370c08b0106 0x149c0fb46e382b2 0xf5c2d845278aea)) (q (w 0x1a7618f83bd0d3a 0x12da372c3dd0b5d 0x8ac04042b18562 0x1b9e158813c8103) (w 0xf0a15ec2c30579 0x10d414346e9864a 0x24c06246eb89a2 0x1bbe10884d08ddb))) (q (q (w 0x19260fb86490a39 0x139426446f18376 0xb6a272c4b908ba 0x43a379c1f903f6) (w 0x1ad237ac009000e 0xeb2361c26f0d86 0x41400646f7860e 0x9c40d382868df3)) (q (w 0x11415241fb83f6 0x124428546fb8086 0x108c22646fd891e 0x1c0623884d08dff) (w 0xbe417f825f0c8d 0x1c1635583ac8e07 0xa92383c31f08a9 0x1152384c1a90196)))))) (q (q (q (q (q (w 0xe341a2470b8086 0xbf2387c05b0e1b 0xb0c15e8647044a 0xbfc12e86468e23) (w 0x1dc117471385f2 0xaf4388864704a6 0x134a388c7130586 0x1c5e1d4871587de)) (q (w 0xa3c0be87010861 0xb4412f81fc8e03 0x1c6617c82ff059a 0x31238dc1cb0541) (w 0x1c7627184d307f6 0xa3a38fc2cd03f9 0x1342390c01d003e 0x284147472388fa))) (q (q (w 0x199e11386668e4b 0x199a01dc03b08a1 0xbfc144828f04e2 0x1ca625982868e4f) (w 0x12395c4b30515 0x12fc22844ff89fe 0xd12396c42308ae 0x95415e472f80b6)) (q (w 0x1cce0e682a48e63 0xb6a39ac2d10579 0x68c14547378556 0xa9c11482a48e73) (w 0x130438d422984de 0x1cf626082a68e77 0x1cde15382290e6d 0xa7a362c6c50515)))) (q (q (q (w 0xe3424e473f844a 0x8a428087368e83 0x20a3a1c26f0512 0xbf23a2c039007a) (w 0x3123a3c16f0c8e 0xa823a4c00b000e 0xafc0fe40418082 0x1cfc17e474b858e)) (q (w 0xb4c14f473f85a2 0xb0c12f82fe8e9b 0xb1439382f88e9f 0x8410a81a68e4f) (w 0x20601e80808ea3 0x13223a9c4bd054d 0x41c3314755897a 0x1bbe16486ee8cc7))) (q (q (w 0x1c4a359c4c10d65 0x5ac388471382d6 0x140611485008e23 0x1227dc4fb0009) (w 0x13e400244f389e6 0x7de29281f6800b 0xd2227cc5470691 0x15341a445258a92)) (q (w 0x15262a783488a8f 0x7da1a4c5510691 0x15cc27c41f78ae6 0x15362ba856089f3) (w 0x1492279c57509e5 0x15c428c45258aea 0x147e2b8851e8a33 0x151a002c56b0009))))) (q (q (q (q (w 0x157428745478ad6 0x14fe2ae853e8a1f 0x15622a7c55d0aa5 0x157427d45518aba) (w 0x15262ae854889f7 0x148a288c53b0a21 0x14ec29c45238a76 0x14ee359829e8a73)) (q (w 0x9fa2a9c1850505 0x7c0d34559830a 0x11422aec28b0d8a 0x86c26945618982) (w 0x89c136456b890e 0x15c619285ee84db 0x1c7a2b5c56b099d 0xbfc17c825304ba))) (q (q (w 0x15d616882fc8ae7 0x1ace2b9874b04a6 0x130c08687450549 0x89c11680828e3f) (w 0x1d5e01282868e8b 0x7f40fdc1fb04e2 0xbfc17c86ef044e 0xe241a247598e4e)) (q (w 0x1d7616285ac8eb7 0x16bc35883070eb5 0x121e10b84868ebf 0x134c143876186d2) (w 0x1a823b1c4af09a2 0x1d623b2c1ad0366 0x6a40ef4759858a 0x9bc35a82a102fa)))) (q (q (q (w 0x9c40fd82888ecf 0x97412981fc8ed3 0x1dae06784f484bb 0xe061c083870691) (w 0x195424e476d8832 0x35414a46558836 0x1dc638a84148edf 0x126624c81d70859)) (q (w 0xaee0fb85330575 0x14223b3c4c30ecd 0x1dd60788773800a 0xeac3bbc1150529) (w 0x11cc33d47798826 0x158c23d477b830e 0xd6c1d7447b8a92 0x33c3bd847b07e2))) (q (q (w 0x8240d78777023e 0xa522b1c1e503c6 0x127424585630232 0x36427f45638ef2) (w 0x48c09080ab014a 0x33c052811c8ef3 0x14402584fe8ef7 0x1dee3bd87790efb)) (q (w 0x122c1a4476d8eda 0x14b23bfc49d08e6 0x7940f181810356 0x1e0e06782948f03) (w 0x1df63c1877d0f01 0x1d9a2b1c5630ed9 0x172c2fd876785a6 0x11d623a850a8edb))))))) (q (q (q (q (q (q (w 0x122c246876d08e6 0x11ce0a98389093a 0x1db608582d30545 0x13fa3c0c4c304de) (w 0x1e1605580a501a6 0x11cc3c3c3890831 0x171a239c5af0ac6 0x53c0a982f505a6)) (q (w 0x1e241c486548f13 0xa2401281a7041a 0x158c2fb826f0d6a 0x8362d781d508e6) (w 0x11ce0ef87090239 0x4722b1c3ef0cdd 0x1dc22fbc0a5019a 0x104427686558712))) (q (q (w 0x1dfa106c20d092e 0x1c262da877d0702 0x169438487670b55 0x1c262d886c902a6) (w 0x364283c0050a0d 0x7943c18015016a 0x9ec02e81230242 0xd9c0384767874a)) (q (w 0x5f4050847286cf 0xfd2239c6b50512 0x11ca3b8c4f90aaa 0x16aa239c4c304de) (w 0x83438484730ece 0xa6014831c841b 0xa2239c0c30019 0x8342d8402986ca)))) (q (q (q (w 0xad417485ac841b 0x83610682c50d92 0x142a24cc4990525 0x126c20a848b07e2) (w 0xd12384c23d046a 0x1df602e8767860e 0x16aa3bfc1af052d 0x54c2d286c90f02)) (q (w 0x16bc384820c8f13 0x1e2e16982f48e13 0x4823c6c49b0831 0x8323c7c04b01a6) (w 0x3643b5478d8f1a 0x1e2c24c85aa8ed7 0x54c36485b50b4a 0x12661068231029e))) (q (q (w 0x106c18080a10cfd 0x1741c483450246 0x126624c878c8cff 0x1814364839d0cfd) (w 0x90c3848499058a 0x43437c420d841a 0x19fe05081228933 0x92c23c854d0a61)) (q (w 0x1be610283570a9b 0x157e27c855f08f1 0x191c384c48109a1 0x13843c6c2fb0f17) (w 0xb142dc85a50f23 0x1b240a9814f0462 0x1e56102855e8f27 0x14ba3cbc21f0525))))) (q (q (q (q (w 0x1e4a3ccc24b03ee 0x81423c4793841a 0x1e4e3c9841688f3 0x111a05ac5070169) (w 0x2ac0914507806a 0xb14332479b80a2 0x141e01985068f3b 0x10c23cfc2c50d69)) (q (w 0xfd23d0c35906ba 0x151c27a8557014a 0x8142a647a38a96 0x8841008798840b) (w 0x106411086f9085a 0x36406784f28a9b 0x1be40eb82988df3 0x8040c3824b0a62))) (q (q (w 0x1be619683428497 0x92c3d082050859 0x8343c4879702ba 0x120432342058f26) (w 0x10641c5854c8497 0x1592102c205041a 0x142a23cc4790a5a 0xad4172454d86fa)) (q (w 0x48c050828f0acb 0x1e660af817d03ba 0x1e641aa84790859 0x57c3c9820d0832) (w 0x816102823b0466 0x11e627f85450df1 0xee237cc35d0855 0x23c05a4793873a)))) (q (q (q (w 0x1e661c58344816b 0xaa2102c2050b69 0x12040d347a18396 0x1e9e02586d28f4b) (w 0x7923d4c01503c1 0x7923d5c18700a2 0x81417347ad80ba 0x1ec626182a68f5f)) (q (w 0xb142dc84e109a5 0xfbc10687af0b5a 0x1e0c1b884788f5f 0xd0c01b87890362) (w 0x814209805d03c6 0x81610287af0f56 0x105a23cc10b0551 0x9a42c04205840a))) (q (q (w 0x1b2410247898bfe 0x53c13487908f5f 0x16942dc815d0af2 0x8140a987af058a) (w 0x1a82102c5b5041a 0x8363cd878f0bee 0x9a6119823b0a55 0x16c2350c1cb0899)) (q (w 0xb5c0fe4205840a 0x1dee3bd83488f23 0x19fe085867f0a01 0x1d0c39b81fb05b5) (w 0x12ec34c87530452 0x1b0c0d341fb83aa 0x19f438442db8d6a 0x19fc0fd469983fa)))))) (q (q (q (q (q (w 0x1e6c27a41fb8976 0x16aa33fc78f0bee 0x7ee102805d03f6 0x1062384c23305cd) (w 0x8c4255473786fa 0x117420c837b05ce 0x136414981b10c2a 0x180a3c7c205079e)) (q (w 0x8143c787af879e 0xe0c20d478f83f6 0xe0c3bd47b387e2 0x1dee183834506fa) (w 0x7ec02e878f0b6a 0x1ed61f784168f1f 0x16e23dbc3cf0c25 0x1dec30b47b98cea))) (q (q (w 0x19d4102862b079e 0x180c346875a8ef7 0x1741e7877b0c1a 0x7ee3c7820503f6) (w 0x7f23bdc3cf0b5d 0x48a12fc25f04aa 0xc1c217817d0e4a 0x6c42db472580ba)) (q (w 0x16bc39285b48f1f 0x8140fd83cf058a 0x32c18f83ca83f7 0x1eee1c485b88e4b) (w 0x1d8426847bd8832 0x11cc08485a48ec3 0x16e43af85b488e7 0x75436484e7079e)))) (q (q (q (w 0x160a3afc1fb040a 0x1c0a2c1c5c50e22 0x54c0a785a5058a 0x1f060a985a48f7f) (w 0x161a3e1c7110b15 0x1f0c1c4877d0e22 0x1b242c187bf0f82 0x54c0ae875f079e)) (q (w 0xa220fdc20503f6 0xb6438d42058eae 0x7ee0fd85b08b07 0x134410287a5050d) (w 0x1643cc4587895e 0x8de11b82e68e37 0xa4a3abc3650639 0x6dc14b41b5836a))) (q (q (w 0x14a427d876b0ebf 0x8240c647998a56 0x1428480ea831b 0x5741c584188f4b) (w 0x1f0607481b88f7f 0x224045801b00e1 0x1f1626f84ce8f87 0x9aa3e3c47d099d)) (q (w 0x1d2c17c42118422 0x84426b47c98e7e 0x97c2ba421185fe 0x1c6638c82bf0e96) (w 0xea399c4c10e65 0x11c4215403b8072 0x1c6627087188f97 0x321c7c38f0939))))) (q (q (q (q (w 0x161c3b147cd816e 0xa2c36281a68b0f 0x12e422e84c88ec7 0x112c34e844c8f9f) (w 0x1f460ac84188d3b 0x13223e9c4230875 0x108c21c47d588c6 0x41c00647d788b2)) (q (w 0x1043a947d98202 0x1f52020c26f097a 0x6a414f47db89b2 0x1164211869c8fbb) (w 0x1164264469d8972 0x36c27f47df8972 0xd241df87e181a2 0x69c39080868fc7))) (q (q (w 0xc1c21747e5845a 0x1fa606b83be8fcf 0x472359c1750d65 0xe5c21047eb82be) (w 0x66c14747ed89be 0x10de21b83b88fdf 0x4b23f8c15f082d 0xf2a3f9c16700d6)) (q (w 0x11f421d47f58212 0x1fe60d882928fef 0xbd23fdc06503e1 0x53c20b47fd8c8e) (w 0x105a400c3ef0fff 0x544172480382a6 0x201e211843c900b 0x197a404c40307d9)))) (q (q (q (w 0x98c17f480b89c6 0x203e06e8294901b 0x1272408c1c503dd 0x137c32c481388e2) (w 0x205626182a88cb3 0xa921f4c3e9081d 0x1174363440f838a 0x66c05b828a902f)) (q (w 0x4c609882b29033 0xa1a40dc19b0d01 0x194240ec19b04e2 0x13041504651849a) (w 0x1a162608684903f 0x69621c82130349 0x13643e342138876 0x14de29b82b89043))) (q (q (w 0x208e05380af09fd 0x20261fb83a11011 0x7f2157c2af0279 0x134c267821b0556) (w 0x8400d81e8904b 0x52615781488037 0xabe1c581570831 0x3a414b80370781)) (q (w 0x1a5e02e8696904f 0x48a37fc1cb0dfd 0x5a417c482980ae 0x11c415a84d49057) (w 0x1ff60b487fc905b 0xa82417c0650259 0xd541fa483184ea 0xdb61b683bc9067)))))))) (q (q (q (q (q (q (q (w 0xf0a37fc4c10dfd 0xa8406584b30e0e 0x158a383c4c1053e 0x13042c14563856a) (w 0x8de0aa82368b07 0x1aca239c09308e5 0x2406446b389c6 0x12b422940c7818e)) (q (w 0x9cc40c40c9889e 0x114e0c9879e889f 0x1a2a40cc3f10691 0x158e2ac869f0ac6) (w 0x1b1a41ac18b0505 0x109425b46c788d2 0x20e602e811e906f 0xd8c18d483b81ba))) (q (q (w 0x11f441084390876 0xeb441188188637 0x19400643638d3e 0x20fe06e811e907b) (w 0x210624082c909ad 0x210e03281c303dd 0xef4068832b0cf5 0x1414058432b877e)) (q (w 0x8040c840b189de 0x211e06e8296908b 0xa3a424c65105f9 0x212e0608199058a) (w 0xa2413987fb0019 0x323fdc24d0182 0x3041448273037e 0x4b43858110909b)))) (q (q (q (w 0xc741b284d48223 0x53c20b83ef0772 0x79c23587fd0222 0x212c126884d0ff6) (w 0x19943f783dd07a2 0x9cc25a84b3095e 0xb1414781930512 0xa2413881fd0182)) (q (w 0x304162828f0326 0x105c1f7865e8223 0x138408841e7829e 0xc740f38652863b) (w 0x1722088c2c50222 0x64c32887fd0c7e 0x199414782710bf2 0xf4430d80c10512))) (q (q (w 0x15e2088c2c50222 0x3b20abc5a502ae 0x79e14a82930066 0x10bc216835b08e9) (w 0x10b625883b8863b 0x11d620c8355082d 0x12c627d85210371 0x17e641985470aad)) (q (w 0xef41b883270acd 0x18ec15245678c5e 0x71422d844c8ca7 0x1ac0f4470b8846) (w 0x1ff641183488ff7 0x20ce0c784fb0a35 0x212e0f8801f03d5 0x4f2426c0ad0b5d))))) (q (q (q (q (w 0xef204ec09d07d6 0x35c08e413d8642 0x2c2427c15107d7 0x88424a40b1811e) (w 0x214e05e873890a3 0x103a42ac3030cf5 0x6a4226440f8982 0x1c2e260870a90af)) (q (w 0x1fd242cc18503c9 0x2b408f47f58662 0x211e0d8884690b7 0xaa242ec31f0191) (w 0x1b4626084550da2 0xb9a42fc0e3077d 0x81c293486182a2 0x9bc15048638a3a))) (q (q (w 0x219e07c812c90cb 0x1a0a434c2b70a59 0x57c1734683860e 0x21b6257828690d7) (w 0x1bda437c27d05d1 0xe2420a4871815a 0x21d601f833490e7 0x636217818d0855)) (q (w 0x79205ac0170169 0x10ba0c0c1810476 0x106a188c1870622 0x21de1c1834506b2) (w 0xe0c18286f90835 0x106e02e8344860b 0x6be29481af09e9 0x14a243cc24305c5)))) (q (q (q (w 0x155c1f9487b891a 0x19240dc45578a8e 0x21f616982fc8c93 0xa6243fc3710691) (w 0x157409648818352 0x8cc23a854c8abb 0x19e40ac87d10476 0xdbe1b7850a8a9b)) (q (w 0x7dc33cc5330571 0xa4c0eb827e8fa3 0x1dcc0f3488385c6 0x82e105849c83cf) (w 0x47a3b9c0af09e9 0x2c2025c04b01b6 0xefc1de8885806a 0x222600c81e4910f))) (q (q (w 0xea2445c11505cd 0xefa186c30d0df2 0x9a444546f98196 0x2ac1df80db09f6) (w 0x222e2d386f7014a 0x36c188830d0655 0x87c0dd4311877e 0xa3a10fc1e103ca)) (q (w 0x5f4050888b0eba 0x2ac279851d043e 0xc4437b811701a2 0x312188c3bf01b6) (w 0xcae3ce879f004a 0xc4201bc03703c1 0x134a188c5a7101e 0xc843f1488b89c6)))))) (q (q (q (q (q (w 0xc24446c359077a 0x6ea447c3ab075a 0x21140c881e303ea 0x146c1928191843e) (w 0x45c27984fb0a3a 0x34406d888f0156 0x9ec1df83bd01ba 0x68c00643118622)) (q (w 0x224633285aa911f 0x21160f0884503c5 0xeb2188c3110b4d 0x1f42446c3ab111a) (w 0x1b2c44648938406 0x6435e85a8911b 0xc4444680ab075a 0xadc0c482848623))) (q (q (w 0x145c28f8190911b 0x19ea0c8c4f90a96 0x64233dc3090642 0xd41ac83090642) (w 0xefc1de862f0672 0xd4071867a8323 0xefc1de819106b2 0xb1427182fe8323)) (q (w 0xeac0c883ac912b 0xc442c641918dee 0x4e0098888912f 0x7f2444c1cd08a1) (w 0xa8c44cc2cd05a2 0x1ea600787a89137 0x2276007801503c9 0x90c11d86ad10a1)))) (q (q (q (w 0xdc41118887113a 0x1ab61de87f90526 0x14a428f8445043d 0x22740f082330476) (w 0x2c401a800f002a 0xc442d686ad0467 0xefc1de80350322 0x12cc22a86248477)) (q (w 0x1c5c14484e3095e 0xb143ce85ab0362 0x1c5e0d483bd063e 0x78244fc51d043d) (w 0x221c00780150e2e 0x6441d380a10622 0x221211dc27b0476 0xefc1d483bd002e))) (q (q (w 0x8ec13d81910622 0x5fc15b82848477 0x77c11185288e2f 0x9a4171827d056e) (w 0x2bc05384f509f6 0x1ab401a8232910b 0x8ec18881910bd2 0x1e42119c3bf077a)) (q (w 0x1e4629d86ad85b2 0xd641de83710aad 0x18da2abc3ab075a 0x22860c2863782fe) (w 0xef401a80e30506 0x60c14148a3877e 0x14d415c827e914b 0xd444285ac8a6b))))) (q (q (q (q (w 0x155e2ab83bf077a 0x221605383030cf5 0x16a2119c5570465 0x60c451423b8476) (w 0xad444545578506 0xeac1f788a38502 0x22a60b9812c914f 0x12410f844503c1)) (q (w 0x18aa454c1851152 0x16e2315c5fb0e32 0x5cc271862b0f8e 0xea41f7887b0c57) (w 0x22a427a817f110a 0x29c05784f30a3a 0x32c1de80350142 0xc9410f48ab877e))) (q (q (w 0x2bc279851d0672 0xefc1de8035014e 0x77c22281ba915b 0x18ac29a81f5047a) (w 0x22ac45683a907de 0x28416f80cb1152 0x2bc279851d09ea 0x29c1df83bd006a)) (q (w 0xc1c2b141f5914e 0x9fc15a84d28a6b 0x22141d483ef0c6e 0x2bc05381f50a6a) (w 0xd42718897114e 0x8ec11983bf077a 0x8ce242843e83eb 0x11a0fac1f50b65)))) (q (q (q (w 0x148c43f404780e6 0xea41f8862f043e 0x221c0078017002a 0x8ee1df83bd006a) (w 0x152411e856d10a1 0xfc443f83710a5a 0x7841d482210362 0x3c00b8015113a)) (q (w 0xc440c8823b110e 0x78a0c8c1f5077a 0x142c19c82210446 0xef40bf832107e2) (w 0x6c614183ab075a 0x21fa11dc3f110fd 0x8ec1d4841506a6 0xef401a81b11046))) (q (q (w 0x6460fa8191077e 0xfcc2aa832109f1 0x8d429441b186b2 0xd1c1f941f5847a) (w 0xc4605788a4846b 0xc8618183270cf5 0x78201bc031006d 0xdc1e08033005a)) (q (w 0x137c2708606805b 0xd241ad849c806f 0x121426a43398702 0xc9c0278340868f) (w 0xe0622b843886b7 0xe021f9c00f0689 0x23c3d243818846 0x15563ee81e08a6b))))))) (q (q (q (q (q (q (w 0x6422b1c2430939 0x1204276419183aa 0x16b40b585788adb 0x16cc0b785a48c57) (w 0x19ee15f86508c6f 0x19423eec1690b49 0x214617f82f9059a 0xafc3a586510ae9)) (q (w 0x5240a5457590a2 0x201a03ec0f500fa 0xadc29540f588b6 0x201e0ad85788293) (w 0x3d2443c6cb0b19 0x5cc2d640f58336 0x229e0cd86b4912f 0xf8233dc67b10f9))) (q (q (w 0xf8626283bb074a 0xb9243ec277081d 0x55611b814902aa 0x169a11bc26f081d) (w 0x203c2c6440f8322 0x22ae0e2881e9153 0x138c0b7867b10a1 0x214612c86468cf7)) (q (w 0x1d1a415c82b05fe 0x22b616382bf0ca2 0x2152457c2230371 0xe141f948558612) (w 0x15bc1878495075a 0x1474291852509e6 0xdc422282230372 0xd40c880e30526)))) (q (q (q (w 0x16da187c3bf077a 0x80417443f3846e 0x15be034800c8a47 0x16aa458c3550689) (w 0xefc19280cb07e6 0x16a4187840f077a 0x9ec44383ac861f 0x9ec443440f861e)) (q (w 0x21fc02f88b09167 0x21fa02fc11302aa 0x225c09680491162 0x13ec27f850300be) (w 0x2bc01a853509e6 0xeb41de80a1014e 0xc3c0c883bf0196 0x8ec2d9405f8226))) (q (q (w 0x29c057803509fe 0xc3c1df83ad077a 0x6c202fc40f00be 0x17e02f83bd0822) (w 0x12720aac7190b71 0xf820d8c2850412 0x138417b405f80be 0xd444283a88477)) (q (w 0x17c1df83ab077a 0x1d2c108405f861e 0xf86103818e8423 0x13cc28e88af0525) (w 0x6441d680af081f 0x38c41383bd064a 0x215402f830f077e 0xefc0718827027a))))) (q (q (q (q (w 0x1184226405f80be 0xc3e02f85ba8323 0x1d6a281c5710779 0x1d0a2b8c00f002e) (w 0x221613786c51136 0x12da44bc8550759 0x229c0628425012a 0x2214320867d0d86)) (q (w 0x8dc11482a50386 0x12f413783a50df2 0x19f41444641861e 0xa94230863a915f) (w 0x19042d448b1897a 0x22d6230869a8c83 0x1f1a45bc1970d9d 0x1b3c0fe48b989be))) (q (q (w 0x89433e881d0e52 0x20f2367c1ef03e6 0x1b0421d481d80d2 0x18bc2db483d887a) (w 0x22ec0e081909177 0x1cac145867d095e 0x1abc1d648bd851e 0x7bc0e3800c917f)) (q (w 0x2dc45d84610256 0x16ca095c8bd017a 0x5f43f348bd87be 0x1bda095c30f0256) (w 0x4ac2da47e78142 0x1b3e0cd86ce8257 0x119c227881d903a 0x1ba2095c30f0256)))) (q (q (q (w 0x1ba42db48c181ba 0x4ae095858c9187 0x10f421d80270d81 0x12b4257828b0d83) (w 0x87610e81fc895f 0xa2414782710c95 0x231640785aa8c97 0x4ae2d4812b0c82)) (q (w 0x190606582290cf9 0x113e22784651039 0x20763f787290d81 0x231e1fb83fd06a1) (w 0x22c2464c04d023d 0x7140c848b1838a 0x10f418083ac8323 0x233637d800c9197))) (q (q (w 0x20c2467c22503a5 0xaa2418c65105e2 0x12f40c848d185b2 0x234e07982a48323) (w 0x142a46ac6f70b69 0xadc0c748d78312 0x14aa46cc2810506 0xccc22a48db891a)) (q (w 0xafc323884891bb 0x20ae0b4882b058e 0x130435686390551 0x212610387d08c73) (w 0x18bc18788b10b6d 0x237e1df80cb0b56 0x3a4071862f081d 0x2bc0ea88df077e)))))) (q (q (q (q (q (w 0x103a095c3ad0256 0x754317812b0612 0x237c1df80e301d2 0x103e317859e8257) (w 0x22b417f885105f1 0x218c0dc485182de 0x22860c188a090c7 0xa041d582b50e29)) (q (w 0x22b445e8886915b 0x209c1b148ad84f6 0x177c2f183070916 0x178434d845908ba) (w 0xeb419083bc917b 0x16d2071c3bf01c6 0x237e2db83218fbe 0xad417f823103c9))) (q (q (w 0x1f74096804904fe 0x39c46f81850142 0xeec20883e30196 0x22f407183bf074a) (w 0x16b4317812b115a 0x1a6c25e85fc81c7 0x11742db40e78992 0xef419383628d37)) (q (w 0x1a6c2dc83070916 0x16cc07188df01ce 0x1cba071c58d07be 0x118c31440e78716) (w 0x18bc071436388ba 0x1a6e16285a881c7 0x16a432f8761051d 0x17bc18387008ec3)))) (q (q (q (w 0x1d84317845d06c6 0x10d426847018992 0x1c0422c8503051e 0x1a7c2f644358992) (w 0x10d634d84348bdb 0x17b421384890c89 0x134426985ef07de 0x191621a84b90c9e)) (q (w 0x12e432282c50a05 0x10742694435886a 0x193e16287590c8b 0xf8c3278459081d) (w 0x1682207c3bb0992 0x161c2cf87230912 0x164c162840f0972 0x1d6438a85ec881f))) (q (q (w 0x7f413886ea8bdb 0x116428186eb8dde 0xbe417f82270bda 0x4a6094869b0992) (w 0x103c09484b91175 0x38c09583a5086a 0x1a92071c6d50b5a 0xe941f1412982ba)) (q (w 0x38c089840f8776 0x57441444358822 0x1a9646280e28bdb 0x3140e880930549) (w 0x1b0c380c74903f2 0xb14137879d05b6 0x2b440788be8e2b 0x1f76056883a8ec3))))) (q (q (q (q (w 0x7d2414c0ad117e 0x22b610f81e50a3e 0x108c35e817d1195 0x20a23b0c0ad0ec2) (w 0x17523b0c76108b2 0x14ea3b0c761101e 0xb4c0b782f9058e 0x20a437b85ca9053)) (q (w 0x47c05680cb01ae 0x177a414c0ad00ba 0xf8c41488bd8dee 0xe943b084c908b2) (w 0x2b426e81130776 0x1f7431785fc8ec3 0x23042ea47dd8ec2 0x1f763b087dd0bc2))) (q (q (w 0x15cc17e82bf04b9 0x1f222b9c2d302d6 0x18bc2e682d302de 0xf8c3f483bf0196) (w 0x1d8408983bb074a 0x1b2a3b0c4dd0fba 0x1b2a3eec0a10e4e 0x13743ee841d1016)) (q (w 0x20a641d85e68fbb 0x20a426484590c9d 0x1baa45fc4dd0fba 0x5bc44a82f905aa) (w 0x12242e746eb858a 0x1f6c3f486eb0b9a 0x1f7441484c90c9e 0xeec1d283e3117e)))) (q (q (q (w 0x1bae3b084dd0226 0x193c22c86e90bc1 0x17742ea84c901ba 0x1d8426e86eb0ba6) (w 0x116432787048ba7 0x1bae26e84c90fba 0x1f22382c79d0b51 0x1ba4169816f0196)) (q (w 0x226a3e4c5ef0b7e 0x1b0c0d086ed8dda 0x9bc3ce879f0e2a 0x1bac3f487c9058a) (w 0xf8c26e8113074a 0xe9421a87610ba6 0x38c089812b0776 0x38c25e86a481c7))) (q (q (w 0x1374162858681c7 0x38e07185ac87c7 0x92e268824b05ed 0x32071c0e3061d) (w 0x122c18e4435839a 0x1d2c17d431d891a 0x161e13a881e85f7 0x1cfa2e9c65103e1)) (q (w 0x190a352c16901ee 0x190e0a58147080a 0xf8635e83e10c61 0x194a375c19b1039) (w 0x84c39146538982 0x118c26c847d095a 0x1c560d4885c8427 0x135c39fc3ef0d3d))))))))) (q (q (q (q (q (q (q (q (w 0x1a2e183868a8ec3 0x136434584710ec1 0x15642da468b8b6a 0x1a2e2d4868b056a) (w 0x1a2c23182130991 0x1f4a109c5a709b2 0x84c2dd468b88ae 0x1d8627d81488427)) (q (w 0x1f260c283a7085d 0x48a3d2c0350f49 0x1f760af87d380ba 0xc8240ec2ab0595) (w 0x1892190c8bb0dee 0x72c46848298c5e 0x1f263e4869e912b 0x122c1a4835b1045))) (q (q (w 0xd6e43983a707e2 0xc843ef87c90b69 0x16e41ad88288f93 0xc823e4c3210f92) (w 0x169c3e483df110e 0x15240a482e28643 0xeac1f8848d0916 0x136c2d980e30486)) (q (w 0x1f241ad85b28f93 0xc8619084db0b72 0x169a1adc2390291 0x84e10985a90642) (w 0x78a190c4c11129 0x1ec46e47c9809e 0x8c1b3407b80fe 0xd9e13788528047)))) (q (q (q (w 0x1f2350c4c10d41 0x118c18d407d8016 0x1ee115807a8637 0x1f2327c4e30c9d) (w 0x138c428407d869e 0x205e25c88169047 0xc6e3ed84ad0635 0x1b0c144870105b5)) (q (w 0xd8a16dc26f097a 0xd8e26c87550dee 0xb6c1b186410dd1 0xe9425e88170636) (w 0x16ca16dc5ab0226 0x23521b1c0e30fba 0xd8c26d875508b2 0x18bc21388de8c83))) (q (q (w 0x136c3aa864108da 0x20ec2d582db06c6 0xd8e34e85b285b7 0x1632236c8bb11aa) (w 0xb6e23683df05b6 0x169a236c7f90b6d 0xb6e095821305b6 0x56e0ad80590245)) (q (w 0x163216dc2db061d 0x1be43a1430f82be 0x38c16f80a1097a 0x16aa071c2db0426) (w 0x1782320c81708da 0x190640b86410c5e 0xe243b380550161 0x9ec08985b90b6a))))) (q (q (q (q (w 0x19042d583bf01d2 0x1a7423640b18b4e 0x1a742f046418b56 0x16cc05886410c5e) (w 0xb6c207821301c6 0xb043b440b18b76 0x1bd42c188c281c7 0x1b140d380cb03fa)) (q (w 0x9bc340888501c6 0xb6c05083bb097a 0x22a2109c5ab0426 0x2c41ef821307be) (w 0xb6e24485b88427 0x16ac25e87db11be 0x2c4454842709b6 0x2c605883df0426))) (q (q (w 0x84e13780f70ab9 0x16ea207c1730eb1 0x14b2058c12b0162 0x192a095c23f0472) (w 0x1c54149423f8cfa 0x17c058455d877a 0x108c0d2868a8163 0xfb609983ec834b)) (q (w 0xefa320c85d0779 0x192e2ae83bd0f4a 0x48a37ac67d09a5 0x1c560af87018d62) (w 0x16bc2d983d90b75 0x1c562c687150162 0x16ca3b3c0b10b5d 0x21462d787a587b2)))) (q (q (q (w 0x115c23e81a50cb1 0x15e42b985a4834b 0x1b242d584dd0cb3 0x214e3e9815302ba) (w 0x214642980b110a1 0x5742de85730af9 0x17741c4841902a6 0x137440b83d90bc6)) (q (w 0x2c42ec85d50bae 0x16ec2c6871510a2 0xba40ee82848e2b 0x21461be87e283bb) (w 0x11d420c885380a6 0x196436448958246 0x22542d5815d02a6 0x1044262856c8cb3))) (q (q (w 0xa0417285e88adb 0x1e442b684d5056a 0x47406586590f6a 0x1c240a4456d8e2a) (w 0x170c2df84fb03ba 0x47402880d10ada 0x169c1f5804b0246 0xdb61b6841883bb)) (q (w 0x13843e987870bc5 0x7762d5865903ba 0x21cc3ad83590625 0x60c0c287e10a82) (w 0x20e40588119115a 0x138402585b90b52 0x77432c84430d92 0xad414041dd8b4e)))))) (q (q (q (q (q (w 0x7760ee858c87d7 0xd6e172835b05cd 0x15061f583fb09a5 0x16d22b6c5af0b66) (w 0x90c0f28185068e 0x6ea2f4c7910b72 0x14743798275043a 0x6a4279829f054a)) (q (w 0x90c0f281e30306 0xfac2f4421d8b9e 0x16cc1fd84df043a 0x182210ec4c10886) (w 0xfac1fd8185068e 0xdc3c8860d115a 0x16bc10e86070b86 0x110c02581dd0ada))) (q (q (w 0x46406880d70162 0x20e42d480cb0e02 0x52a01bc5ab0b4e 0xdd4045421d80f2) (w 0x16ca1a3c0790296 0x138c2a041dd83ba 0x12cc03d864287d7 0xb4c269874b0642)) (q (w 0x32c06b85bf00f7 0x138c1fd84c10776 0x12721f5c3eb1072 0x169a104c2090402) (w 0x15c2bd43eb87d6 0x48c08e80d70b7a 0xfac0a7816f02ea 0x16ac01b876703ba)))) (q (q (q (w 0x11843aa40378b1a 0x32c45885ba80af 0x5d601b86c9023a 0x16ca0eec22703f9) (w 0x15a0bac5ab02ea 0x2012113c5bb09b6 0xf642fa43eb856a 0x2c40ba82270c02)) (q (w 0x137402b4175806e 0x137445a40578b76 0x5d402b8601044f 0x7143204057806e) (w 0x16ba2a0c03702eb 0x13d443d456d87f6 0x36c068888d106a 0x1ab40ca88108b9f))) (q (q (w 0x6560838101001a 0x13142f4c3bb07c9 0x190e0a482808c03 0xcec170882d0939) (w 0x47408f83c10502 0x117c2dc85b50b9e 0xdc058856d08b6 0x15c2a086010b52)) (q (w 0x1642bd40578b5a 0x53c08e812301ae 0x138c41186b30aea 0x7a40be82828783) (w 0x53c02485751062 0x14da2a0c11d023e 0x20d414081ff000a 0x1d3414f85cb1132))))) (q (q (q (q (w 0x32c06b80d101b6 0xb7c0e284c10a82 0x16fc1698706800b 0x17ac2f8878702a6) (w 0x117c0e283c1000a 0xdc02b817508b6 0xde27d835a800b 0x162c680050b55)) (q (w 0x1a5202bc063008d 0xd6e06e888110ba 0xa12002c80f0009 0x16ba1e0c2b70a46) (w 0x142c6452387b2 0x14cc24681f6800b 0x1f0414945338572 0x7142d54537852a))) (q (q (w 0x16d438585aa8a83 0x10b413a86d08b9f 0x15ac10d83650596 0x20921b2c4d3099e) (w 0x1fa42d2836505b2 0x28421385ab038a 0xd9600285cf07f6 0x18e4065885d0785)) (q (w 0x1fa42d284cf0902 0xd9422f85410b56 0x1fb21b2c5b307f6 0x9042bc816d82da) (w 0x16d40c2805d03ca 0xf0e2d385ad0b4a 0x1506267849f0c75 0x9f41df811505d1)))) (q (q (q (w 0x16e4121805d03ca 0xd4213ec5a70b5a 0x11fc2674315862a 0xf0c204840506a2) (w 0xfec0d287e90b4a 0xd942d9800504fa 0x17a20d2c0b10b5e 0x57c172427d8822)) (q (w 0x69613e81a486cb 0xda0bac45f02e9 0x28c05480db022a 0x142d685b9077e) (w 0xdc26f85b2806f 0x11d44284037834a 0xdc05486c90832 0x18dc03d4037800a))) (q (q (w 0xefc06580d70b4a 0x2c41dd85b30ada 0x1ee01b85ab0982 0xefa06bc4f3113d) (w 0x36e2dc8787022a 0x16ca03dc27d00f5 0x45601b807b09c6 0x1408a84e101b5)) (q (w 0x203c2d4803700f6 0x1ee43781e4806f 0x106208ac15f0db1 0x696054887710a2) (w 0xdc40b80db0f49 0x1605885af000a 0x163201bc00f0eb5 0x147c29b40db800a))))))) (q (q (q (q (q (q (w 0x1414059427d8a52 0x11dc43d40b389de 0x152c0fa8385093a 0x13d407283be83eb) (w 0x2cc00a827e81cb 0x101629a83be8787 0x102606d83db0b65 0x9b2079c0f310f9)) (q (w 0x3a43bf426d8de6 0x11fe0b9871888ef 0x14ea277c8990a75 0xa02279c2c70df2) (w 0x10242d743c38786 0x5a438c44098162 0x14d60b4878c8a0b 0x10e229bc38b0af5))) (q (q (w 0xece23e88210766 0x5da243c48709a1 0x1a64240849f0fca 0xa3c3a884d10496) (w 0x132412f83b505ee 0x1d641f180e309a6 0xeca0bbc2c507ba 0x5dc23187db095a)) (q (w 0x121c14741778b5a 0xb1426983ff076a 0xafc12f84a88497 0x1e7c10281a68767) (w 0xa220d3c2c504de 0xfec40543e38182 0x61c185842e88c7 0x121e28f8568885f)))) (q (q (q (w 0x2272256c2550e95 0x18d442f80b31126 0x154c2ac851f88ee 0x16dc06d81130b4e) (w 0x14ee317827b0162 0x15f22b4c1710e31 0x36c157871902e2 0x17842ea85d70b7a)) (q (w 0x15a434b859e8ad7 0x17f42e682af0b12 0x16ac2b485788adb 0x10622dec2af0afb) (w 0x1c642b4814f0a6e 0x15b406d85bd0b82 0x9ec2b585ad04f6 0x141406d45378c5e))) (q (q (w 0x15ae2f085d50bae 0x10541c587890a69 0x156415a84d307de 0x125c2db80db0a0a) (w 0x18bc2d6827b0ad6 0x102441445058a6e 0x16d413d853b0a0a 0x14d615a85588a0b)) (q (w 0xb840ef82230a15 0x105420b836b0706 0xad426983ef07f2 0x169c0c28559056e) (w 0x77e2da85b30a0a 0x16b432f88010eb1 0xdae2d981df0b52 0xa4c111842f0acd))))) (q (q (q (q (w 0x125c2d3842f90be 0x3040b382128a0b 0x16942bc83e502cf 0xeec20c838b0b56) (w 0x30410943e5898a 0x57c2c685ab0b4a 0x169c2a683e5029e 0x77c1b585050b52)) (q (w 0x16920efc5b50b66 0x2274202421382b2 0x9fc23b88a086d7 0xecc39143e590be) (w 0x8643e143b388fa 0xab40a342198112 0xdec1d985ac880b 0x77c3e383ef082a))) (q (q (w 0x207407b84048767 0xf9413085ab0596 0x1c8c13d82b50432 0x16942c6857900f2) (w 0x53c0b085a707f2 0x1fc420a841706f6 0xffc1f782df0dc6 0x95c10c40798f8e)) (q (w 0x15e433e807f072a 0x5842d483f90b4a 0xfbc20b814f02b2 0x1f1c03c872307fe) (w 0x1e62d981df0766 0x36c03fc2db0b6d 0x86643c85b883bf 0x1d742d442578b4e)))) (q (q (q (w 0x94c0b882fc84c3 0x16ac2c682cb9132 0xb1c09f815302ae 0xb2c2e0413f8e96) (w 0x1a942d542cb82ae 0x4fc3a582c70596 0xad41f282c503be 0x1e43de85a704c2)) (q (w 0x1e42dc41df8b5a 0xf9428f85568597 0x1e432a85b8872b 0x169a0efc1df00f3) (w 0x77c16582b510f2 0x13ca03cc5b300f2 0xd405941df85da 0xefc07080e48597))) (q (q (w 0x1e427085ac81c3 0x15445640e58822 0xefc016808f0166 0x61408980b10aa6) (w 0x44c05883950912 0x135401483b8805b 0x12d4147887307de 0x9842d4864d07c6)) (q (w 0x169c05885b9005a 0x1b6a014c5b501ca 0x1e54218402d80a2 0x1f8c18581870f56) (w 0x61e07285b880a3 0x61c058877110e5 0x106a176c1870916 0xbb41c3841506b2)))))) (q (q (q (q (q (w 0x169c01481870b1a 0x794017836a8053 0x61e0c285530d0e 0x16942bc81670b55) (w 0x10bc13481870b52 0x1524371841702c2 0x169c01480b10ee2 0x10aa0b3c4970226)) (q (w 0x10aa0c3c35d06b2 0x61c20a835706a6 0x1314276813d02ce 0xa416f841100f2) (w 0x169c028858c82cf 0xc3c1b6849702ce 0x11d2028c1670052 0x59c0148051061e))) (q (q (w 0x131401482df09da 0xa62da841100f2 0x16e2028c0e50f79 0x108c23740e589c2) (w 0x11c40be843f0882 0x1cbc24e81e50602 0x7d20b3c24500b6 0x149c28a40e181c2)) (q (w 0x8f402a80e102c6 0xd6424e875b091a 0x1054245877106ba 0x59c05881130712) (w 0xa426280e50712 0x1e427085a700a2 0x1802028c5ad0822 0x1a2a028c0510822)))) (q (q (q (w 0xdf42fc40e182fa 0x106420b84750162 0x58e09e877081cb 0xc6404684350c81) (w 0x157421c864b0b56 0xc942db84570846 0xd6419f834500aa 0x564058841502c6)) (q (w 0x169c02880e502be 0x79202ac02908fa 0xc9419d85b701c2 0xe0c2a48269077a) (w 0x169c028805506fa 0x1314276802908fa 0x14416f841100f2 0x18fc41585a48053))) (q (q (w 0x14ca028c02909c2 0x15614182810312 0x154059830b006d 0x44c05885b90b6a) (w 0x209c028885f05be 0xa420881110b52 0x17ec0ba8628806f 0x10641c5857c80ab)) (q (w 0x23c00a82ca80f3 0xefc140827f077a 0x1e40a782ff056a 0x138401b81130162) (w 0x16fa00ac02904ca 0x15a4415857f055e 0x44427080150bce 0x5601b80290822))))) (q (q (q (q (w 0x17fc2c581710ae9 0x1d2a03cc7870716 0x1e420c408d845a 0x20ac2ba85c080f3) (w 0x55a070c14f027e 0x53c41580e1101a 0xdc00a802900f2 0x85c3fd815680f3)) (q (w 0x20c426a889905a6 0x71426081df0e0e 0x18bc1f785ab0b6e 0x1e43de85b910e6) (w 0x5601b80150052 0xa4c15b822304f9 0x121c24a40378786 0x88c317813d0372))) (q (q (w 0x75414a829301d2 0x182a03cc4970052 0x3862f981750c5e 0x106420b84750bf1) (w 0x157c21540e986da 0xcdc075808f111a 0x10541df83bd006a 0x5642a387710a12)) (q (w 0x125c3178055027a 0x10ac02a408f81d2 0xd741ac833f064a 0x3840478383082a) (w 0x5d42e640558226 0x195c3f9408f8b82 0x5d42c440eb8b02 0x23c37c87f301d6)))) (q (q (q (w 0x5640b0864d0c5e 0x2c402a80e101d2 0x15603c80150052 0x1ef203cc0150b59) (w 0x3dc3f9405580aa 0x540ac85ac811f 0x15c405940e180aa 0x75405880368167)) (q (w 0x1c2074c85f0052 0x20c04583610036 0x1dc12781c100d6 0x15e42d285b703f2) (w 0xc9c07485a9047e 0x53c08983bd064a 0x1e40b0802901c2 0x6d4321401b80aa))) (q (q (w 0xac41a80e909f6 0x2e4326800d0b6a 0x1e400d80a1017e 0x6e08980b110be) (w 0x16ac2bc808f0b49 0x23e014816100f3 0x70c07d866100ad 0x342d585790b4a)) (q (w 0x58404780bf0172 0xa4070801b0b5a 0x16b200ac055002a 0x18bc01b401b80a2) (w 0x140a01bc82710be 0x113c00d80370aba 0xa40ea80b108ca 0x14ca00dc0150226)))))))) (q (q (q (q (q (q (q (w 0x2cc1408283040e 0x217c08980b10b72 0x16a200dc8270036 0x6c32682610fde) (w 0x6e01480150162 0x44c0ea80b1006d 0x1b3a01bc01b0052 0x16a42db806b08b6)) (q (w 0xdc1de83250af2 0xa4072801b02c2 0x1c2c2db401b802a 0x6c00a85ab0c5e) (w 0x28c27f40158052 0x542c6401b8152 0x48a028c80f006f 0x11d420c8853034a))) (q (q (w 0x36c01b862f0bde 0x1442d54055802a 0xefc06583f280a3 0xa402a80510c5e) (w 0x16b40a7815480ab 0x14401b805502be 0x5406d85b70912 0x1694331865c802b)) (q (w 0x543ae86650d92 0x1540af815300a2 0x161a00ac029006e 0x1652014c5d3059a) (w 0x118c2f9403788c6 0x15600a85b280a3 0x163202bc1a70b59 0x152047c05507b6)))) (q (q (q (w 0x102445d40b387b6 0x197c2d64015802a 0x5402a83fb09be 0x2fe05988a88173) (w 0xddc25586770841 0x1d5c00383330726 0x3243e2842d056a 0xfec1dd86a109a6)) (q (w 0x8ba070c1cb09be 0x169419082d9028a 0xb92072c7e90396 0x39421040e9829e) (w 0x127c25082b501d2 0x38426f87c509a6 0x9bc45d86f5011e 0x137c05c80bf0b56))) (q (q (w 0x2e600a805507f6 0x175a070c46300a9 0x142070c0e11076 0x2cc01b80e100ae) (w 0xfec00a84df1082 0x1ac441f403780aa 0x28405980518b1a 0x160c2d240578172)) (q (w 0x163442786f504de 0x28401b80570b56 0xfec45d84df0172 0xde02a80b3002a) (w 0x15400a84630b59 0x2e615a821880af 0x5f402e86df03c9 0x23c2d380b9051e))))) (q (q (q (q (w 0x2e602b8037002a 0x13ec29082230375 0x16e412187ab0d6e 0x17408f80d10b6a) (w 0x16342d3883b0096 0xdc02b80b90142 0xde05988bb0886 0x1692025c4c110c9)) (q (w 0x1ae42d5804b0d5a 0x22443f482c90582 0xdc00a88bb017e 0x41c11b404b811e) (w 0x203c32e85ab0b4a 0x23c02580a1109e 0x15c01b80151176 0x12d421b84d4806f))) (q (q (w 0x15a025c28f0512 0xdc15a88b904ae 0xfec025805507f6 0x12e01b8055002a) (w 0x12c05083db00a1 0x9bc152405180aa 0x19742d581cd0982 0x169c02e811f0196)) (q (w 0x12c0508051011e 0x18ea025c8bb002a 0x1632028c2710d72 0x15e2d5845b06b6) (w 0x5402a83db1036 0x23e45d80370096 0x14402b84c1096d 0xec4211845b116e)))) (q (q (q (w 0x541ed80f5011e 0x22ec01b80550096 0x164201bc5bb002b 0xda025c5e507ba) (w 0x4542c6405187b2 0x163406e85aa80ab 0x136422e875500aa 0x12c1ad85d480ab)) (q (w 0xf743aa801500aa 0x16cc26c88bb08ba 0x10a40f2404b806e 0xe24121875b0ac6) (w 0x15e0b0857880ab 0x1ee2047c3dd01b5 0x16cc1ee85a7061e 0xda025c0370096))) (q (q (w 0x16b2059c04b0daa 0x2cc02580db0496 0x2ce01b83dd1176 0x2cc26c8177011d) (w 0xf6445d80370096 0x6ac0d7404b806e 0x112c02281ce811f 0x1cc43a340b3889a)) (q (w 0x16ba05cc74f0e06 0x34605880bf802a 0xd0a070c0b10b61 0x16ba072c1210e4a) (w 0x11415440e9879a 0x4dc15684d2808b 0x22643d081fc81d7 0x3d416384d281eb)))))) (q (q (q (q (q (w 0x4d404d83cb066a 0x5bc075800b012e 0x130c40483f7069e 0x3ee27184030742) (w 0x3d424082c709ad 0x4d404d83cb066a 0xe6c075800b012e 0xe84261834d069e)) (q (w 0xfdc21088090d66 0xbea005c4e30806 0x205204bc07704ba 0x25c1cd80810a82) (w 0x52c1e5803f066a 0xd3c09982d30216 0x2c1d084c3069a 0xfdc27184211012))) (q (q (w 0x2e2d880fb0806 0x2c05885230b75 0x1852005c00b01a2 0x5401fc4090912) (w 0x226417c40818162 0x25e3cf82c50342 0x16ba04dc65105ed 0x24c38e405180a2)) (q (w 0x1c8c13584f7053e 0x138c0d0889905ee 0x1e743cf8025058a 0xf342d840258d66) (w 0x14602885af01d7 0x114c19581051135 0x4ea07ac4c304de 0x414151809f059a)))) (q (q (q (w 0x27e26182770746 0x1914175866d0e95 0x26a07dc4e30aea 0x194204dc2750536) (w 0x46a083c2f70566 0xa7410b81e90092 0x1344083889905de 0x19ec09c8575029e)) (q (w 0x138c04d80cb0016 0x2c33d809f0d96 0xa042bf400b81f6 0x7c204dc11b00b2) (w 0x26a036c84b00da 0x3ec065800b056a 0x53c07a80c70d96 0xe9427185750d66))) (q (q (w 0x2c42d8858d00a2 0x384028400b80a2 0x27e1e985ba8137 0x1aaa063c00b0c9d) (w 0x16d436586bb0aa6 0x154c2ce40f58b4e 0x3d42c988870b22 0xfbc0058051018e)) (q (w 0x221c2a985a8818f 0x16d402880c71016 0x202c0288887117a 0x228a063c00b018e) (w 0x2c0638025110e 0x31c01285a900a2 0xfbc1d540f58016 0x9407a888701f7))))) (q (q (q (q (w 0x2e028800b018e 0x2c431087410b09 0x183c0408616804b 0x2c1ef84110c32) (w 0x9423884ce8103 0xbf416282310102 0xf5410882d105f2 0x138c23f85750d66)) (q (w 0x2c1ed800b02e6 0xc1c0b3861c804b 0x16141c6805b0e1a 0xf7c05885db0c42) (w 0x138c2ba86b308fe 0x103a02dc00b02e6 0x5cc2718575012e 0xfc30b40818016))) (q (q (w 0x16c307403f8162 0xfec23f8081007e 0xf54208800b004a 0xb1c323400b8016) (w 0xfe15f8130804b 0x4840178031088d 0xe340b3402f8a0e 0x20622c843c80b7)) (q (w 0x15ba04bc093021d 0x3cc0e281ef1086 0x2c400a8610818f 0x41e23e868a81eb) (w 0x79a08ac483087d 0x1dca08dc0a7015e 0x29c1d54131814e 0x4d61b983348267)))) (q (q (q (w 0x4de1f7866f0855 0x2ae05280ab09f5 0x1e1a09cc05d10b5 0x9bc39c413b82a6) (w 0x4fe27387d4827b 0xcc0904145897a 0x1343694155809a 0x58e1a9831282af)) (q (w 0xc52040c4230101 0x80414241738816 0x90c43041758406 0x61e029834482ef) (w 0x1c8a0d2c4bd0ed9 0xf2a0d3c2550e96 0x13d20d7c10b0986 0x1d7a0dcc053009a))) (q (q (w 0x13840d341bb8a0e 0x73e0a98418834f 0xcb20efc371067d 0x79e19f83450062) (w 0xa920f4c37d0829 0x8462618277020a 0x18f210cc20305cd 0x83c0ee422d82ba)) (q (w 0x4414141dd8556 0x13d2008c6db0152 0x20f2107c0cd01a6 0x1992117c4230342) (w 0x26439e42378556 0x130425b8095046e 0x8ba04ac26f0846 0x10ec10d828d0176))))))) (q (q (q (q (q (q (w 0x108c0e581fd0342 0x113404a800904de 0x1ce2004c4230982 0x158204ac1a30d82) (w 0x108c26081cd0df6 0x254004800d04de 0x223a04ac26f0846 0x1b5c0064099839a)) (q (w 0x108c22681cd0132 0x2626080950012 0x25626083311111 0x26600484570b71) (w 0x68c1a883170229 0x86e108800c822b 0x108c26086a7022a 0xcc4004844904de))) (q (q (w 0xb4c0874115865e 0x130440f86fb054a 0x13e429e422f84de 0x640b1838506fe) (w 0x90c35487ad0d22 0x226404986c4846f 0x180c117881f054a 0x9bc2608597046e)) (q (w 0x19cc152423d863e 0x109c2ec823d06ce 0x112422d826f0982 0x233211ec1150012) (w 0x8fe137836711a6 0x16ec125c05f0b61 0x8f408a800908b2 0x188402f862c847b)))) (q (q (q (w 0x115c08a823d0c2e 0x207a08ac00908b2 0x9bc117865b0e6a 0x109c11b858c845f) (w 0x4542d383a5063e 0x1304224823f0132 0x87a11bc00908b6 0x14f418980010032)) (q (w 0xdfc29284f90a3a 0x1743548691070a 0x26411b85950bae 0x110c2138291045e) (w 0x112411f831f08b6 0x4541d284c10012 0x41ce84b68003 0x9bc21184c1022a))) (q (q (w 0x684164828c8003 0x108c260839e8133 0x2422c85ba822b 0x226415e86be8013) (w 0x8be0a885a4843f 0x108c00081cd08a9 0x30c09e42378982 0x45608a8237001a)) (q (w 0x169a09ec10d0e65 0x2c42cc423788b6 0x3842d7423d8b2e 0x92e12585ae847f) (w 0x2412583a3096d 0x1304211826f022a 0x4560d082328013 0x73433e82050019))))) (q (q (q (q (w 0x9bc00084550396 0x600484c10846 0x1bda004c2750ccd 0x2ae026851b0156) (w 0x11e201fc2cf007d 0xb4410f41cb8986 0x2e627580b8839b 0x17e210fc0a30505)) (q (w 0x1304226423386aa 0x95605683ac849f 0x22aa02dc1d500b5 0x89405942579132) (w 0x1322059c4a7089a 0x1e8c3f5426b89ce 0x1de4029804d0ed6 0xfc40af854b0692))) (q (q (w 0x9f644c82a084eb 0x2ca142c0bd051d 0x12fc0d1819b06be 0x115c1c0868b0846) (w 0x2c400a86148167 0xd0c0b183408537 0xa760d486b682c7 0x11ea127c1c5049d)) (q (w 0x9bc33842a38e2e 0x1c61b080708553 0xaea155c0110ec1 0x36415582ad8406) (w 0x1e0c1738797052a 0xa2155c15f06ca 0x1e140904029838a 0xd242a581b90246)))) (q (q (q (w 0x54c3d987370bee 0xace06f8896855f 0x23220e9c03903a5 0xde443a42cb81b2) (w 0xe641ba807c859b 0x184045808306c2 0x1c4045407d80e6 0x1c60fc82530e8a)) (q (w 0xb140d3876904bd 0x80c1b7408384ca 0xb9411084750832 0x16a20d3c15905ce) (w 0xeec0fd41f9857a 0x97e3e6876284a7 0x20e162808305fd 0x6ba008c0110ed5))) (q (q (w 0x138432f42c5881a 0x67e0cf8284859f 0x186a14dc29b0c3d 0x36c2d840f581ea) (w 0xbb606885b085d7 0x1740af80ad0245 0x108c22c824e85df 0x1f7c27485b2849f)) (q (w 0xc2e12187ac85f7 0xe8434286ff03f9 0x85c211848306a2 0xcbc22c80810fae) (w 0x116421184b90896 0xc7c14e84508103 0x166c121805d0682 0xf4c2ee86270c0e)))))) (q (q (q (q (q (w 0xc0422c84230972 0x1a7417d83d70102 0x2c430d40818b56 0xbac1ef83dd0b5e) (w 0x16ac34e80010102 0x20427285b28103 0x2062d5824f0d3a 0x12e415084b30321)) (q (w 0xbcc0444191838a 0x9b2044c6f3042a 0xa40f88021010a 0x3dc0928127119a) (w 0xa60e280c701e6 0x43c049866505d5 0xbaa042c19103ba 0x1ab4466801d0d8a))) (q (q (w 0xa40428101032a 0xf24199837306f2 0x12e423081910086 0x1f0c20f8178803b) (w 0x34080808904ae 0x7442581eb00da 0x1d540e284b90052 0xde41b9834b0322)) (q (w 0x10c23083c90666 0x71433586530c76 0x169c00ec5ab08c2 0x1b61e9823e8053) (w 0x21630486830c05 0x1cea036c3d900d9 0x1a0c2da408985a2 0x31e1eb858c8127)))) (q (q (q (w 0x6a404986dd0c25 0x1e0416985a9053e 0x4ec06340f3879e 0x31c07985a50b72) (w 0x3ce04085ab0052 0x15602e80550c05 0x1df2080c1fb0b51 0xa406385b90712)) (q (w 0x7ec17785a8821f 0xeec040810f0c12 0x43e07980c70052 0xf3c08780550c25) (w 0xa42dc808101e6 0xc2c3d74055818e 0x94c2d487b7030a 0xa404080c70b72))) (q (q (w 0x18240af867481e7 0x16e407981010d06 0xa404080c70776 0x1b0c04482bc81e7) (w 0x4ec2e5408984de 0x1a0c09d85c4821f 0x31c08583cf021e 0x16a404085b90052)) (q (w 0x15424c80f30112 0x142d840298b56 0x12c2d8400584f6 0x7401480e10b5e) (w 0x1b42d9401d8102 0x16ba00ec01d0053 0x55406b404b8126 0x2063e7801c80ab))))) (q (q (q (q (w 0x202044c32f0191 0x9aa00ec01d09b2 0xa32040c4b908ba 0x46a063c2730176) (w 0xa4c14180c98066 0x32414940d7852a 0xf4c2d940c9852a 0xf5c07086e481e7)) (q (w 0x16a208dc58d021f 0xf5c2d041258512 0x4ee18385d8824f 0x7ea0aac48b0a95) (w 0xa408d81798d3a 0x64611385a70b52 0x65600e811b06b6 0x169438881290af1))) (q (q (w 0x169c2dc8389039e 0x131c00e80dd0102 0xa408d8191032a 0x162a040c5a9044e) (w 0x9d434741298716 0x1b620c8c48b02be 0x37401480810d92 0x16c42d3801d0236)) (q (w 0x3741dd817881bb 0x169c01485a90236 0x5e61ad85b081bb 0x65606e84b90d8d) (w 0xf3c2d781910b71 0x374230819502f2 0x16b400e811b0052 0x44c00280298102)))) (q (q (q (w 0xf4c1b140058236 0x1dec0024081800a 0x13d40dc86da81bb 0x440aa40d981b2) (w 0x2b435183f10c66 0xa5408c83448023 0x1834008c0110712 0x14a20aac6090d1a)) (q (w 0x57c06c854b0926 0xc0c1d740d9819e 0x18cc15b80d907e2 0x554056815f0502) (w 0x177c09d801081b3 0x20404940118bc6 0x89c008802901ba 0x20406e881701b2))) (q (w 0x46c0148005079e 0x1dac14a4011803a 0xa0c0c4887a81b3 0xa0c0c580d9015a) (w 0x205c00886230c4e 0x7401480dd015a 0x20400283d30236 0xb)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,127008962437301),(2,2040039),(4,860288146155643045),(5,15101075639),(9,37936372719621),(10,14295179351),(13,1842001386330562566),(17,13221855373),(18,106115691421855),(22,238713322386694149),(23,56626996518919),(27,16644743255),(29,9076843046387410083975),(31,869297544366383251),(32,1121500773102297223),(34,74356280566225577106915463),(35,59847953106111429574983815),(37,125358553079849),(40,1843284),(42,16948752297899146146178560586592354308),(43,79171347292193),(45,9150666050372171538449),(47,8120885333),(54,2040033),(56,477902587829124466117000102020),(60,6235688629024300711952),(61,19647000139804861551255560),(62,594278925196855528492947873927),(63,1966310),(65,1153054008711487648),(66,8412670166289969750057),(68,1044962121573064870),(70,106115691421839),(71,2029340029034260742148),(73,125350030254121),(74,8560329705974398378119),(75,7895918115861831000198),(76,1031423832416952468),(77,1843414),(78,14161494171),(79,15101255800),(85,1319610221861216265),(88,712789),(89,596758434082337760202894786741),(90,3099363781346339233798),(92,8892344059559182336159),(95,8120885332),(99,959370086870974611),(100,25995041315934176456933397),(104,991319),(107,25995041315934176859635736),(109,127005673848919),(112,1753173),(113,125356876406952),(114,609133602644441458769033109512),(115,53330877685777),(116,15101255764),(117,15101239382),(121,16711868512),(122,123159664599136),(125,14831755284),(128,8412152194057900466201),(131,132506655170724),(135,2039961),(136,8265100717857529208985),(138,1031448572636602541),(146,103366039601204),(147,1121528263039909912),(148,1080943082923106385),(149,224857711714353),(152,1787975784867209222),(153,50583239565331),(154,126457864577158),(155,1153024865478615108),(156,382835108136296470),(158,1040449723704950919),(159,1121531563320582337),(162,1121528813735911607),(164,1819489987679658030),(171,30238717452295),(173,35735805788177),(177,11953940565910712549380),(179,614090803484090946724596883473),(182,8892344075504718176401),(185,69219231389185426411004063),(186,29140346839060),(187,508942494772486169),(192,454899299512557576),(195,43985028718597),(198,10773353439995627896836),(207,846776247359053957),(210,9187446928742395822239),(211,6510092319),(215,8191322758108935544991),(216,34155106153410185635667988),(218,6912663599),(220,218254735982601),(221,6912663559),(229,7932955736241568268447),(230,1031430430359216309),(231,53331682910233),(233,1035927981531652233),(239,5369356356),(243,12027736550504988786756),(244,6510313551),(250,217710886240297),(251,26105724972),(252,106115557081140),(258,103366241173637),(260,62127776047141),(261,508950742452011053),(262,25691370965446576981663769),(263,1787946096174227460),(264,118209782268051),(265,86867928686625),(268,35738221912096),(269,968374536339767428),(270,67103020796430335752716433),(271,29139474259987),(276,1107986125795221654),(278,53327991848977),(279,86865780940825),(281,51132928499790),(282,191321466445903),(283,128108608659496),(285,1085473625820594352),(286,117661972496408),(287,1753300),(293,14363033721),(298,46733808017433),(302,106115355779217),(303,68915450241121648733372548),(304,12684099636),(308,222105711288361),(309,1121531563320606913),(318,9076667379610442629286),(322,846776246755074181),(333,126458199482470),(335,104465886920854),(337,269901154587737650465431953428),(339,1107989974220185750),(340,968374537346662550),(341,53330676473881),(342,33538594709550),(343,53332018454553),(344,1108009767241474203),(345,25692551606601392131833862),(349,33538594684972),(354,7933045821429597528223),(357,30238247649287),(358,15436669071),(359,132505916678325),(365,1966183),(374,1753209),(375,3579051192005664514073),(386,55531847393312),(390,6778691661),(391,83569393803297),(392,46732801286149),(397,136905372770516),(398,7584129060),(412,15053052124236435988528),(419,512564606734553706001419346056),(420,27381055564),(434,53330676514841),(448,1085497268072390852),(455,508966138030718993),(480,292763115857379348),(496,88255274563517779733061636),(500,1008928926910234782),(501,103908211154969),(502,8191345281055680061599),(508,14832804046),(566,15435489321),(569,7933059317931674083358),(570,6510190624),(588,118209782145156),(598,132504104706225),(599,9113736533434378395812),(600,30829305680793252013326340),(631,1040437629076996246),(632,14351814601070975533060),(634,218254266122244),(637,222652312633348),(638,3318039),(639,224851335888900),(640,9076622342513382047892),(643,6912401415),(645,42886054133804),(646,3350807),(647,3318043),(648,3350811),(652,3252517),(658,26374422604),(659,26374160428),(660,26575487020),(661,27112357932),(662,27447902252),(666,103910627254313),(668,3350845),(671,3318085),(676,27179728972),(677,26575749196),(679,3318097),(680,3318109),(681,55528894308372),(682,7010586989207562256392),(684,55529364168745),(689,508966136890007593),(690,12684107808),(697,1153027619761152145),(758,436871705521192977),(789,88521356869648),(791,843863),(792,46733271146521),(794,3691372585),(796,70126220757663846895968406),(801,1819489987142729748),(803,106115691282591),(804,3763342980811548057606),(813,117110606307475),(814,117110136283270),(815,140752253886645),(819,105015844151461),(820,1153054010523623612),(826,62126769381408),(828,213309551255596),(830,12685058222),(831,14647097623035846582297),(832,100617461989524),(833,55531041890345),(836,9076653868811292082326),(838,1026926273861558336),(839,62128917282848),(840,43985163067417),(841,508960088904769561),(845,12953559092),(847,6778749013),(849,55531511914516),(851,1108009767845683378),(852,38487470710809),(854,105015642783903),(855,1026920776303419446),(858,103366375415972),(859,26391030841369),(862,46732801245209),(865,103366375415941),(866,99517749108884),(867,136905708413097),(868,105559626096665),(870,131947905425433),(875,8560320698775009263749),(876,22542136057878),(878,454892702174330905),(879,131945757810729),(880,594278926303732231058777817224),(883,9076816017641746686098),(884,6912925718),(885,8560320691076750287017),(886,4989997707412391031999718294200452),(887,140749636509869),(888,3763379010708347084806),(891,6778691604),(894,6912835628),(897,9445818439364976574623),(898,106115154214964),(900,35737282355232),(903,62126970707985),(904,1153027619626934417),(905,1153027620096696465),(907,292763115857453076),(908,132504104657056),(909,53330877554705),(911,532369531816794499237045960839),(912,103366240837765),(913,140753663467708),(915,1153027619626942612),(916,124807187701924),(917,124806717800596),(918,8892371100950437871782),(923,6510207008),(924,1031423832416747653),(927,14831886421),(929,9076662876011016405140),(930,7047444454062500708488),(932,116558434312327),(933,12953559214),(936,125355601207437),(937,1121500773102297238),(941,62128917086216),(944,19647295310230786880356356),(946,3800227460110377697284),(947,1736791),(949,1787959290313760772),(951,3691241497),(952,51132928475212),(954,25993897505195122300600324),(955,30238784561173),(957,16711868500),(961,3691192339),(963,7584096288),(965,9445818439365178130591),(967,126447528517671),(969,990910129817288852),(971,3691388975),(972,31131869204114583092084740),(973,382828510462550021),(979,247720521641435143),(980,22542538678277),(982,26391030824985),(984,968378385771700374),(985,53332018831392),(988,131945757745184),(989,16106922065),(990,16106922016),(991,6509764625),(995,140753663467740),(996,26391030841351),(997,15905628228),(1000,35188466106412),(1001,22542136057876),(1004,100615985488004),(1005,136905708413157),(1006,436884900734509076),(1011,10000048213),(1018,74357461301979076927676551),(1019,1085495068914892964),(1020,6912663593),(1022,3136297815086557470726),(1023,10805321820),(1025,53332488216601),(1026,35738154688537),(1027,79169199546393),(1033,130299711848496),(1034,7932955736241568268438),(1036,1837521980522930254),(1040,136905372770524),(1047,6235720156976914792583),(1049,30224768984008543076139012),(1050,55528894136325),(1051,1108011967472877746),(1058,88255274414892394825711620),(1059,463918594066292761),(1060,35188466106405),(1062,116551789518869),(1066,382848853910634502),(1067,1108013067185963047),(1068,454892702644117512),(1072,35737349382169),(1073,30829859110137612229451782),(1075,7932820615056929751176),(1076,1842007985816510510),(1077,53330676416537),(1078,135802303979684),(1080,55531041890329),(1081,7584096348),(1083,53331481591816),(1084,62126769537065),(1087,27381039175),(1089,292766964819337257),(1090,1107986125795016852),(1093,123709823656124),(1097,35188466130990),(1101,9076667379610442629270),(1106,29139809763333),(1107,1031427681043259561),(1111,99517749117076),(1113,83568588398613),(1116,132506520920284),(1117,1884247),(1123,15101305038),(1127,1035927981732978822),(1130,15301517332),(1131,3726593625445263327269),(1132,88255274473445787185610756),(1133,27112906796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695527,get4 s2695527 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695527 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x461d0840b07d9 0x760d082c3050d 0xbe2014c2050b51 0x16a2040c2fd095a) (w 0x9cc2d440d98ea6 0x46e36185a881bb 0x16a209dc45b0dd5 0xa1c2d441558326)) (q (w 0x62614585a882f3 0x16a20c5c2a70b51 0x3042d441918586 0x64e14685a88183) (w 0x16a20cac28f0b51 0x2ec2d440b7816e 0x2f605e85a88177 0x16a2061c0c30b51))) (q (q (w 0x9bc2d441998332 0x7ee13885a883bb 0x16a2102c2c10b51 0x6842d4419b8336) (w 0x68e0d185a88343 0x16a210bc2c90b51 0x14042d442278d6a 0x94e34085a8849f)) (q (w 0x16a212bc7210b51 0x1b142d4426d8dde 0x9c633e85a884df 0x16a2139c7430b51) (w 0x1ce42d442298452 0xa1e39485a884eb 0x16a2144c72b0b51 0x1ec42d4428b8e4e)))) (q (q (q (w 0xa3e32e85a8851b 0x16a214ec7110b51 0x11cc2d440418082 0xa9e32f85a88543) (w 0x16a2088c1110b51 0x22142d442bd90da 0xb0e45785a88583 0x16a2164c8a70b51)) (q (w 0x38c2d442d1895e 0x2e605c85a881c7 0x16a206dc27b01b5 0x7342d4427b8cb6) (w 0x26604c85a8839b 0x16a208ac1150b51 0x2cc2d440018002 0xaa615485a88167))) (q (q (w 0x16a2142c2850b51 0x31c2d440838106 0x67e0cf85a8818f 0x16a212fc25f0b51) (w 0x742d442cf859e 0x4ee09d85a8803b 0xbae30c80050c29 0x122c18e830d11ad)) (q (w 0x131402d42f3891a 0x2a445242f9892e 0x5405885c485f7 0xbac058861e8607) (w 0xc3627087228617 0x92c2dd43138d36 0xc5e2708080862b 0x138404080250e05))))) (q (q (q (q (w 0x2061118292804b 0x16c205cc16f0171 0x10c022416f802a 0x1163ec80968087) (w 0xe3a04bc4cb0945 0xc427f4245848a 0x18407e812c863b 0x32605680c88643)) (q (w 0x64a10cc21905c9 0xcc14a43258346 0x4c41d543278526 0xcb63e584d48657) (w 0x16c2197c3fd0cd1 0xde1e683d9006e 0x163401b83d50495 0x8f41e985a28667))) (q (q (w 0x8fa11ec333006e 0xdc11e833387aa 0x222c05680fa847b 0x1440568281056a) (w 0x22cc2cb4051847a 0xfec15340fb909a 0x8f62d7805109c6 0x374092c69b0249)) (q (w 0xcee0cc8194866f 0x138c20e80a10515 0x8f41f783ab00a2 0x8f62718051054e) (w 0xf2c21983310849 0xda420083a10d4e 0x7542628166869b 0x72416c881482cf)))) (q (q (q (w 0xb242d341c9821a 0xcfc007831c8593 0x33c278400f868a 0x145c1aac295063b) (w 0xd43ba435787c2 0xd2c1a78400806b 0x9740b582fc8697 0x10402280d885fb)) (q (w 0x1160f985a68083 0x3662d883d50b65 0x6220cdc19b0b4d 0x67a06ec0b701ba) (w 0xeac30a419f8322 0x1f4178814a83e7 0xe24094434f80e6 0x5a60b488668253))) (q (q (w 0x16d418380e70af1 0x16e2073c0d90b4e 0x39c2d3857902ce 0x39c18680d90252) (w 0x138404140e78d36 0x16e424481f28107 0x134407e834d097e 0x2dc0fd800d02f2)) (q (w 0xfa412e80a1017a 0xbfc14583ef0696 0x1a6c20884d3053a 0x4a60b88083074a) (w 0x5c404187bb0829 0xd3a0b3c0d901ce 0x2dc19b41f382e2 0x68e0d182848517)))))) (q (q (q (q (q (w 0x13520b3c3ef02cd 0x7ec15881790866 0x9740a383c5078e 0x1f403981f305e2) (w 0x1a6c0d1800d01fa 0x7ce0b880830516 0x169414a848b0565 0x59c0f985ab0b72)) (q (w 0xac06c84110252 0x68c00683210142 0x16c4041828b0d36 0xa32094c0e702e2) (w 0x3f40948167839a 0x1a6c2d881a3001a 0x1c7c12f41298516 0x77411380290ea2))) (q (q (w 0xb7403a80708347 0x5c4003806100fa 0x843a281fc800f 0x3412b819f050a) (w 0x97417a81a3000e 0x10442d8812901c6 0x20c145869b01b2 0x16ba003c0e702e2)) (q (w 0x1e00385b107a2 0x8606c87ff0105 0x8601083ef059d 0xcec00680fd105d) (w 0x16d2030c28b0d36 0x12242db86f70276 0x28434d85af0b72 0x186208811100c2)))) (q (q (q (w 0x84030814f0f79 0x1e06c85b1000e 0x16c400383d70b75 0x8607f8228800f) (w 0xbaa030c0bf000d 0x16ea038c0070c5e 0x184038807587ba 0x169a003c0070162)) (q (w 0x1445d406180ca 0x1c60f785a680cb 0x16ca03ec22f0b19 0xf6c1994083861e) (w 0x5f435685548163 0x2fe0ee825304de 0x2c406cc1590b65 0x1437485cc81c7))) (q (q (w 0x3dc06580e30ba2 0x3d2071c0ff0b62 0x2c407180ff02b2 0x39c18185c681cf) (w 0x38e07f80f701c6 0x4b403380570b65 0x38c058814f017a 0x39e10a871e80cf)) (q (w 0x39a07ac0b10b65 0x1ab416b82270cce 0x130c0e4818b04e2 0x15c00681dd047e) (w 0x53c06080b70426 0x169a033c06701c6 0xa441098079017e 0x53c096804902c2))))) (q (q (q (q (w 0x36407180f500ce 0x18bc2d840678162 0x42c0c540798b6e 0x19c03e82ed0986) (w 0x2840d088d48163 0x77413882c3044e 0x1ab416c83cd0b5e 0x20c03e80b105da)) (q (w 0x1b42dd40b180ce 0x19e03380830162 0xee2036c4df065d 0x169a058c0a107f2) (w 0x9e401f40bf8d8e 0x36614785ae807f 0x16b2071c29b0615 0x77413e40e7800e))) (q (q (w 0x25e266809681eb 0x169a07bc4690b4d 0x96c2d340fd84b2 0x4a60aa85a68223) (w 0x169a09dc24d0b4d 0x9942d3415584c6 0x67e23385a682c3 0x169a0d1c4650b4d)) (q (w 0x99c2d341c988be 0x7ce12885a683df 0x169a035c06b0b4d 0x18c2d3406980d2) (w 0x6660cc85a680c7 0x169a0dec1bd0b4d 0x7042d341bf837e 0x71e0e385a68383)))) (q (q (q (w 0x169a0e2c1c50b4d 0x6742d34197832e 0x70e0e185a6833b 0x169a0f5c1eb0b4d) (w 0x7b42d341f183e2 0x7460ea81d083db 0x16a037c1d500dd 0x7340c5405b892e)) (q (w 0x7560b081f08317 0x7b60e281c903d9 0x7c10d421383de 0x856034821a803f) (w 0x86e002810f0b3d 0x8be08881f303f9 0x3b428b8003031d 0x52415b84fd03ee))) (q (q (w 0xa540db82810506 0x38a076c2930192 0x36e1dd80db002a 0x1b5a071c0af0961) (w 0x63e11b8423033a 0x2f605e81990329 0x1c20cec1c50429 0x7c20dbc045119e)) (q (w 0x2614f82a50012 0x7c210ac19b04a5 0xa0a0f8c1c50392 0x1c200bc019002e) (w 0x6f407a40098012 0x20ca00cc19103f2 0x4a402240f58612 0xe60df803903fa))))))) (q (q (q (q (q (q (w 0x1a6c0ca83b509a5 0x7e611e86028323 0x2ca11fc2b50c61 0x1102059c47d0002) (w 0x7aa126c1a30336 0x65c21d40398072 0x4a41134197890a 0x94e157860e84a3)) (q (w 0x70e0e1810d0551 0xd22128c21704a1 0x1bdc076412b8256 0x3a076c0c9036a) (w 0x82a053c0a7074e 0x5c1d6420b8406 0x67400440af815e 0x108c04a81c501fe))) (q (q (w 0x7ec0bc4009846e 0x18c0848046833b 0xb9a023c331038e 0x1cdc2a4806384d2) (w 0x1f22084c1590f66 0x8ac0e841b38366 0x4c6098828084af 0xdfc02783230685)) (q (w 0x4e4067808e84b3 0xbe4357408f8d6e 0x364192425b8e1e 0x9760ee810d0932) (w 0xc7408b85171089 0xf412b41178f52 0x14c27d8642807b 0x47409180d3019a)))) (q (q (q (w 0x34e3b58296819b 0x1ee02e807b0fa5 0x1e9c06784fb00c5 0x18e17d815f0db2) (w 0x33e20c833d0759 0x4b212bc11307cd 0x884173425f81fe 0x80413f42638a16)) (q (w 0xdf413182b705d2 0xa02100c7b30832 0xbfa131c2831092 0x13840458317011a) (w 0x16b403581ef02e2 0xdec1c5858d0af2 0x22e3de84190402 0x22c42680cf0245))) (q (q (w 0x204c26b408b8b5e 0x236a046c2b505c2 0x1524046812b0362 0x2044318280811b) (w 0xa4c01980c901da 0xae2064c29501ae 0x29c1408283040e 0x20413140cf8a72)) (q (w 0x37c071826281db 0x2042478293064e 0xc9c3fe40df852a 0x42c2c740e384c6) (w 0xc2418383568257 0x104c14a8119068a 0xebc35180f482e3 0x6f43a540f58266))))) (q (q (q (q (w 0x16e4245808c8363 0xb7c20884c509da 0x99615b8280811b 0x2342db81ef03e1) (w 0xfbc20983f10dfa 0x1044041805700d6 0x97c05082650756 0x20c02b85ab00d6)) (q (w 0x16d2046c14f0822 0x12242db800905e6 0x16342d687190b72 0x2342d5814f0986) (w 0x104426282570116 0x5640af80c88013 0x236004808b0776 0x37c02481690b49))) (q (q (w 0x2841d38819068a 0x16342d680ed019e 0x22c004808d0826 0xdf41c180e28193) (w 0x32404080cf882a 0x3d2046c009011a 0x1af40b882cb040e 0x24046884d0c62)) (q (w 0xa4a004c5af0116 0x12242db408b90ae 0x32612c8130811b 0x20641f880a70545) (w 0x206206fc48b10e6 0x1f4429685290192 0x3261c48415091a 0x158a076c0a70e2d)))) (q (q (q (w 0x16b4213838901be 0x7fc16f80c881bf 0x37c1f380ff09de 0x1fc2d58411098a) (w 0x16e400480930012 0x1bf407688188127 0x80420983f1091e 0x9a40d9832a8193)) (q (w 0x10541c185490a96 0x24206fc0c903d2 0x88c3e4885501de 0x4bc38b81e70a16) (w 0x143405382690a86 0x20642a485250a22 0x80420983f1034e 0x3bc097809081db))) (q (q (w 0x13c27e850f09ea 0xd0c29585290612 0x1c5c1b88493067e 0x29c43f833e809f) (w 0x104c076804f074e 0xbbc0d383f10402 0x13843e3404f8192 0x1a0c2da804f0b5a)) (q (w 0x24c1dd800907de 0xe0418083a8809f 0x16d423e80df0b6e 0x2402780930d3e) (w 0x53c38c85ac8123 0x13c04885ab082e 0x104c1a1404f8126 0x75c43482e710fe)))))) (q (q (q (q (q (w 0xa4c06b888303b2 0xfc41dd81090c6a 0xdf40ef409185de 0xfc413180e3074e) (w 0xc9c3b040938c6a 0x24a053c6351106 0x246004804f0122 0x4cc0538635019d)) (q (w 0x2402780910622 0x24607f812a809f 0x1e1a049c4bb017d 0x10442dc83d70106) (w 0x1322053c5bb0126 0x1ab434440c9833e 0x35e2068172819f 0x163206fc77b0b75))) (q (q (w 0x37c1eb88b30fba 0x16ec07980a70b76 0xf3c410804a814f 0x37e25d80bf07de) (w 0x16aa071c1530fa5 0x38c2d240ed8ff2 0x15e4238824481df 0x3b426e8573099e)) (q (w 0x141f785b90b6e 0x16b42d780ad01de 0x32405380df079e 0x29c2d684dd0976) (w 0x11c411f84d681bf 0x16bc2da83070856 0x16b426e83ef01be 0x16cc2c680a7079e)))) (q (q (q (w 0x63c00640a78b76 0x37e1ce84bf0fea 0x61a076c4bf0fe9 0x27c05340ef8612) (w 0x27c08785ba813f 0x7f403b86e0813f 0x34323803f068e 0x8dc211818f032e)) (q (w 0x6c417b407782aa 0x29e08582d3053e 0x6bc25a803d1029 0x3d60a5803d859a) (w 0x16d407d86a30b5d 0x12ec26e80c9079e 0x1a3c2dc41098b5a 0x27c08480830b66))) (q (q (w 0x16aa084c5bb07a6 0x15e426e87f90ae6 0x1436485b70b4a 0x2b434785ed01c6) (w 0x38e2c683cf0b5e 0x78a07ac10b01e9 0x16e2095c1ad0442 0x27c08480f301c6)) (q (w 0x27e2dd83d70b76 0x112071c5bb0126 0x1852084c1eb03a6 0x1fe400286290d06) (w 0x4c61e785ba825f 0xf3c09784bb027d 0x12c0a285aa825f 0x27c07183cf025e))))) (q (q (q (q (w 0x1f72071c5ad0b76 0x3cc1e78093109a 0x38c2dd809f0b1a 0x592049c5bb021e) (w 0x8dc226405b80b6 0x18e204fc423038a 0x3f40fe40e3838a 0x3f610587d081e7)) (q (w 0x16ec002809300f1 0x24e00585aa80f3 0x15e4024810300ed 0x1d6c06f80ed0c56) (w 0x10f418080d70e36 0x1dbc11b84230b4a 0xe742dc85ad0b6e 0x8dc211808a80ef))) (q (q (w 0xc7433c408b897e 0x34a06fc207052a 0x20d406f40d38c92 0x34c29440df8506) (w 0x574123833881a7 0x28c0dc88770eb6 0x14bc24585490502 0x14a4295852d03ee)) (q (w 0x130404f40ed891a 0x27e2db85b50b56 0xe24076820904fd 0x16e4246838901fa) (w 0x3b62c685b30d9a 0xafc163864705f9 0x1e4c42640fd8e26 0x21cc1f782630142)))) (q (q (q (w 0x123402e875b0602 0x3b403c80d10b62 0x1e402785ae8207 0x156c1fa8416809f) (w 0x55c43b80ad0036 0x16e2087c05d0fa6 0x1b7c03d41038206 0x1ee076810302be)) (q (w 0x122c17d820f03e9 0x40e188835481db 0x1ee2c6807b0b65 0x3e0f3800f0a89) (w 0x18c2097c3cd00f5 0x7e4056835701be 0x37e03d81f9015e 0x37c049c0930b59))) (q (q (w 0x20406940df80f6 0x18c405782cb056e 0xc1c04f4081815a 0x37c2d7808104aa) (w 0x16a040c5b1025e 0x40c06a80850a26 0x4e420884c5047a 0x1e40fc80ad0fa6)) (q (w 0x170407e858080b7 0x2c27180ed04b6 0x7e409c805b0b5a 0x2e03c807b079a) (w 0x204005823d0c09 0x1234378400b80f6 0x16bc09c8033011e 0x1eb40c1817f0d6e)))))))) (q (q (q (q (q (q (q (w 0x20400580eb0486 0x1e406d848900f6 0x4ec079400b8912 0x2e00585b88067) (w 0x163202dc2210199 0x1efc2d9400b8016 0x169427080fc80f7 0x2c3b7807b0af2)) (q (w 0x16b415585b280f7 0x574091407b80f6 0x1ec2d5405980b2 0xeba040c0eb00f7) (w 0x7e43468609026e 0x7bc008857a810b 0x7ac4638351045e 0xa4c0ad81a90112))) (q (q (w 0x137c0368107010a 0xad43b780510392 0x3ec141817d0502 0x2c2d880810b6e) (w 0x4f2008c5ab00f6 0x7ac00f80950966 0x7140e4816103aa 0x15ea036c5ad003f)) (q (w 0x7b4109811101c6 0x32c3ba821f02fa 0x474024804d00a6 0x72414880590246) (w 0x48401a83408093 0xd40dc854a806b 0xc0439b800f0706 0x12405480a30162)))) (q (q (q (w 0x1b42d9829102be 0x7240e28089073a 0x1cdc1198802801f 0xe943038153039e) (w 0x69c2d9401f803e 0x16dc007801f0093 0x16ca007c0110016 0x16c403c800f0012)) (q (w 0x16bc43885b4801f 0x22446384df0f8e 0xf3400581c9038a 0x16c4008800f0b6e) (w 0x460b78078801f 0x3e03c80db001d 0x1aa40d4831f0e59 0xe040be830103c2))) (q (q (w 0x7e02e847d020e 0x2162012c0250b49 0x9430485591126 0x1740878063029e) (w 0x16cc2d5876f0c6a 0x152012c00f0016 0x87c36e805d005a 0x14d4389402d830a)) (q (w 0x1b2427085a50af2 0x16d4016815302ba 0x16cc148800b003e 0x3c005801f004a) (w 0x12a012c5b10b6e 0x942d883cd003e 0x36c007800b0b6e 0x11f4252400f80f2))))) (q (q (q (q (w 0x6c1a440258346 0x6d439b830504c6 0x1ddc131401b8376 0x138401285b50036) (w 0x2c2d68161036a 0x16aa00dc5b3001e 0x16c40b084e1014e 0x6c2d6800b0b4a)) (q (w 0x11d439b87708037 0x9640183a502a6 0x9403c800904a5 0x16b4028801b0b66) (w 0x5c22283408013 0x81c29487990372 0xa0c14082930f06 0x9244354017836a))) (q (q (w 0x21aa00dc5270a62 0x56c00d40258442 0x6e012815f0782 0x6e408f850701e1) (w 0x12e07485b2805b 0xb400188d90dee 0x14ac29484fd0a32 0x3a001c009001e)) (q (w 0x6c00b80030922 0x3c004800b092e 0x16c43040038b62 0x101c0b6401782a2) (w 0xa00dc80700fa 0xe004801704ca 0xd940a4802f09f5 0x940af80a30152)))) (q (q (q (w 0x13ec1948162802f 0x12c2d840258a7e 0x240018017015a 0xe007862f001e) (w 0x1eb2004c7d10501 0x2200bc17f02ea 0x4ac00b87d302be 0x5c004402d80ba)) (q (w 0x1ada004c05d0256 0xa0400482e1088a 0x8d4099402f8fa6 0x4c27a81630722) (w 0x14fc2a785510366 0x56c0a482e10a52 0x1a4435483530012 0xb42a987d3005e))) (q (q (w 0x17400b812b0502 0xc007800b092e 0x14ac36e80248013 0x2a4056805d0eca) (w 0x2e02e812b0146 0x5fc3d6820304fd 0xc00780090016 0x9dc44d40038b1a)) (q (w 0x16ca004c4c3020a 0x1ab40e5400b879a 0x4e206821c801f 0x5e0a887090419) (w 0x42012c3d50005 0x5ba008c00307a2 0x69c2d2402d87a2 0xc1e8804e805f)))))) (q (q (q (q (q (w 0xe2d880250b66 0xc02f80110b5d 0x3fc160400380f2 0x9601680748023) (w 0x1632016c4e10321 0xa3c10a404b804a 0xedc0c9404d8386 0xb92027c00309aa)) (q (w 0xad41e682610106 0x68c3fb84b3009e 0xc0cd847d049a 0x146155800a809f) (w 0xb6c03b40538096 0x156001819b0822 0x16e31384890c49 0x8dc0e3803b00e1))) (q (q (w 0x654061800d00b6 0x1a6c0638287057a 0xee001819b0c0e 0xec02dc23d0b59) (w 0x12c012804f00aa 0xc026403b80a6 0x542d8803b0b56 0x8c043817a802b)) (q (w 0x4d403781d1044a 0x6bc07a803d0086 0x130c1ce831901ae 0x77400786ad0216) (w 0xc7c22340238006 0x8c3c983f9058a 0xe7404c800f0352 0x1b9a011c00303ba)))) (q (q (q (w 0x45a01dc1470816 0x57c3e986d90f1e 0xc4c2d6403d8006 0xf60018427007a) (w 0x104401280230b49 0x1f4c05082df003e 0x16dc00a804b02be 0x7c01e81a70b56)) (q (w 0xc4a00fc0150096 0x7c2d640238006 0x57c3dc401f8046 0x4c06582948047) (w 0xea009c79307f2 0xa8406c83cb00e6 0x45432380130176 0x1d6c0b5831f0602))) (q (q (w 0x16e42d285790d26 0x16dc25f84230f7e 0x1dbc01185ad05b6 0xc02e839d074a) (w 0x183436487868027 0x16ac12e81668047 0x1b34011869b0006 0x7c00183a50026)) (q (w 0x5bc00580150096 0x56001802c8027 0x16ea00fc0130261 0x81439140138026) (w 0x1942d840238006 0x102009c013003e 0x1a6c38281cd0236 0xf442c6401f8006))))) (q (q (q (q (w 0xc003858c804b 0x8b405a8058805b 0x16da01dc0030e36 0x304008403d908e) (w 0x1634008c0030986 0x3405b858c8083 0x81401381f30072 0x934143828904e2)) (q (w 0x68c0cd847d0fee 0x1a40db40278006 0x6740fe4039801a 0x1c413681bf04e2) (w 0x10e0018061008a 0x2f403881c104e1 0x10c006803900d2 0x1fa01cc00301ba))) (q (q (w 0x13b40cd8039046e 0xc20882df004e 0x2cc23640278b1a 0x16ac01cc0030026) (w 0x16ba021c5b1004e 0x82c15d40458026 0x21e40018389091a 0x9e02180270b72)) (q (w 0x9c021c00301cd 0x4c3b340278b1a 0xc1564027804e 0xb9c17287970097) (w 0x44c20883e6809b 0xc6a013c013004e 0x13e2dc80270026 0x232029c0030d35)))) (q (q (q (w 0x9e0278027000a 0x622027c00302f1 0xc0ca40558006 0x17e00180ba80b3) (w 0x772030c0030185 0xc0fd40638006 0x1b600181a080d3 0x89a037c003042d)) (q (w 0xc12740718006 0x1d6001827080e7 0x9d203bc0030451 0xc38240798006) (w 0x1f600182ba80f7 0xa203fc0030201 0xc15340298006 0x20e00182d08103))) (q (q (w 0x9ca042c00304f5 0xc0c640878006 0x23e001828e8113 0xaa2000c0030001) (w 0xc06c40958006 0x76001801c8133 0x66a04fc0030171 0xc00340a38006)) (q (w 0x29e001818a800f 0x662054c0030249 0xc03340ad8006 0x2be001812880cf) (w 0xb22010c0030041 0xc12840b18006 0x2d600181c28167 0x16ca001c0030031))))))) (q (q (q (q (q (q (w 0x163401380130666 0x9e01385b28033 0x4c18a40b787aa 0x231c1c980968173) (w 0x68c26f88b90e46 0xe601c8097804e 0xe405dc0130495 0x211c2d840bd8b76)) (q (w 0xe405e80050b6e 0x16b200cc0970032 0x8f42e14039813e 0x16e02d8026812f) (w 0x662d580190b71 0x7940d5820700f9 0x2dc2c6409f83c6 0x16dc2448018816f))) (q (q (w 0x17404f408b8116 0x2dc00c824310f2 0x2ec02dc05b0116 0x136c064408b8b76) (w 0x28c045819f0106 0x86a013c0270026 0xf400c808b0912 0x9c04580050b62)) (q (w 0x2c200cc5ab00b6 0x9e00c80670aca 0x130c01ec0030b59 0x2e401380190162) (w 0x16c25e803c80b7 0x9e00c80b1004e 0x18c03c8499010d 0x169201ec0190986)))) (q (q (q (w 0x1d4038806d019e 0x163400c84c30042 0x8600c80490122 0x84089801307cd) (w 0x15dc1cb84a88093 0xb9c26f82310482 0x11f400c802700ce 0x864294405b87aa)) (q (w 0x1c2402d80450cfe 0x116013801900ce 0x392036c4df0e45 0x5341bd809d00ba) (w 0x3c356822b0952 0x8c4036806f00ea 0x9c261806700c6 0x42c26f802308fa))) (q (q (w 0x169417384070032 0x64033805b008a 0xb9a011c0490b72 0x9c121801900ce) (w 0x1f6c09340238046 0x11601180190986 0xb7c01e80a10fa5 0x9c022801900ce)) (q (w 0x1dc3a481d0808b 0x4c0858073012a 0x6426180270002 0x9c0bb80448003) (w 0x1f742e440458042 0x11401081130002 0xb7c01e80a1004e 0x16bc070802307a6))))) (q (q (q (q (w 0x163402180018026 0x6426185b08043 0xf600085ac8047 0x47c00680a100f1) (w 0x29c02e80cb021a 0x64031801d0012 0x94c30d4009804e 0x8c01e80090b8e)) (q (w 0x16b200ec0210026 0x6426180010012 0x842dd80130496 0x741e985b08003) (w 0x6942d840098002 0x18c000803d0012 0x1c00f40098032 0x6400080090776))) (q (q (w 0x942d74001807a 0xaac2d540098b62 0x16cc2d680090027 0x214014800c8013) (w 0x2d404780868033 0x42c261804100fe 0x7601785af0002 0x7e03080ad00a9)) (q (w 0x1264006805f010d 0x2200fc0b5003e 0x7a00ec5b1003a 0x201200fc4c300c6) (w 0x604033870900fa 0x742d9402180ba 0x7c03f8594803b 0x180c30386050022)))) (q (q (q (w 0x260008009003a 0x16d2008c3ef0659 0x1f9c096401d8002 0x1340a7805700d6) (w 0x2401780f9003a 0xb8a00fc5ab0b1a 0xa4c1a282b503b6 0x13434f84130022)) (q (w 0x7c004801d060e 0xc1c00840098b56 0x2600485b28023 0x16b400480130b65) (w 0xb94110804a8013 0x26004806705ce 0x16b2009c219002d 0x8ea004c5b10012))) (q (q (w 0x191a00bc05302c2 0x5600a8017015e 0x7e00680ad00b1 0x130c05a80030031) (w 0x1dbc2d2400380c6 0x8e00185ab0033 0xb5432380af0211 0x55402382f508d6)) (q (w 0xac01d862b0af2 0x7a012c00105be 0x21400a80250132 0xb4011800300a6) (w 0xa437640038012 0x18c261807b0166 0x16ba00ac053000e 0xb2001c5b30006)))))) (q (q (q (q (q (w 0x8e004801f80fe 0xa012c07f0b19 0xe2d980010046 0x5a011c02d0011) (w 0x5e02984e10f16 0xd1407780ab0111 0x5c2dc83070712 0xc0118019003a)) (q (w 0x542d540178012 0x240018017074a 0x2a401480c48007 0x14c0038069007e) (w 0xe00185b2802b 0x242d98001003d 0x1b32001c5b10006 0x8c2d884bb017e))) (q (q (w 0x262d985ad0006 0x173200bc0f704d5 0x14244821b039e 0xd2c19a40198712) (w 0x12d43a480810796 0x50c057804f00b2 0xbdc17f86470282 0x1c00280150066)) (q (w 0xf3c26e80530976 0x1400c85b2800b 0xc25d80170b72 0x92002c5b10012) (w 0xc002800107ae 0x16ea001c5b10b66 0xa002c00301a2 0x16c2001c00500ca)))) (q (q (q (w 0x16001858d07aa 0x6a003c0370005 0x1c2d7804d0e7e 0x7400281130006) (w 0x260a88012800f 0xe8c10881c5106d 0x130c05a8029001a 0x16ac000c00100c6)) (q (w 0x1d2006c805056a 0x1694000800f037a 0x16ac007c0630166 0x360028007001a) (w 0xf3400480210be9 0x7400280070006 0x29401a4009801a 0x1e6c02e87d3060e))) (q (q (w 0x2407485ab00ce 0x740028003001a 0xe404b4007800e 0x1c00280030ede) (w 0x1c04980028013 0x1e2dc85b10012 0xc00383bb0135 0xea2004c08d000f)) (q (w 0x3618382b50022 0xc408c84b10531 0x1e0c077833f068a 0xb8c11c849b060e) (w 0x1442d7800d05ca 0x1400e80090886 0x16ba004c5ab000e 0x7443c800b001a))))) (q (q (w 0x2400380030822 0x41f5800e8013 0x19c0038675000a 0x8f42d685b10012) (w 0x16ec06880018006 0xc03280008007 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h14 h28 h31 h36 h44 h47 h52 h58 h59 h63 h64 h78 h92 h108 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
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
  have u61 := (R (R (R u63 (R (R (R Z3234 u31 31) u47 47) u59 59) 63) u64 64) u191 191)
  have u55 := (R (R (R u63 (R (R (R Z3236 u31 31) u47 47) u59 59) 63) u64 64) u191 191)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u119 := (R u55 Z2806 55)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u63 (R u61 (R u57 Z3106 57) 61) 63)
  have u45 := (R u63 (R u61 (R u57 Z3117 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3118 57) 61) 63)
  have u126 := (R (R (R Z3959 u14 14) u62 62) u78 78)
  have good : Claims4 f s2695527 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1077 21),(R Z2377 u78 78),Z4062⟩,⟨(R Z349 u69 69),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R u126 Z2794 126),(R Z349 u69 69)⟩,⟨Z550,Z1712,Z3328,Z550⟩,⟨Z896,Z2019,Z3902,Z896⟩⟩,⟨⟨(R u65 Z67 65),(R u55 (R u21 Z1133 21) 55),Z2485,Z4129⟩,⟨Z459,(R Z1389 u92 92),Z2898,Z459⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u36 Z1770 36),Z3505,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z927,(R u121 Z2102 121),Z3936,Z927⟩⟩,⟨⟨(R u65 Z128 65),Z1199,(R Z2593 u122 122),(R u65 Z128 65)⟩,⟨Z501,(R u126 Z1533 126),(R u121 Z3040 121),Z501⟩,⟨Z756,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3641,Z756⟩,⟨Z969,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3965,Z969⟩⟩,⟨⟨Z172,Z1224,Z2682,Z172⟩,⟨Z525,Z1620,(R u126 Z3305 126),Z525⟩,⟨Z797,(R u101 Z1935 101),Z3811,Z797⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u108 (R Z2270 u100 100) 108),Z4027,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1083 21),Z2417,Z4071⟩,⟨Z403,(R (R Z1337 u92 92) u122 122),(R u63 (R u55 Z2811 55) 63),Z403⟩,⟨Z556,(R u36 Z1727 36),Z3427,Z556⟩,⟨Z901,(R u36 Z2028 36),Z3911,Z901⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1166 85),Z2560,Z4141⟩,⟨Z473,Z1393,(R Z2909 u119 119),Z473⟩,⟨(R u108 Z604 108),(R u36 Z1775 36),Z3521,(R u108 Z604 108)⟩,⟨Z936,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R (R Z3944 u14 14) u78 78),Z936⟩⟩,⟨⟨Z141,Z1205,Z2630,Z141⟩,⟨(R Z511 u78 78),(R u126 Z1544 126),(R (R Z3100 u92 92) u122 122),(R Z511 u78 78)⟩,⟨Z772,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u45 45) u53 53),Z3663,Z772⟩,⟨Z979,(R u108 Z2205 108),Z3972,Z979⟩⟩,⟨⟨Z181,Z1228,Z2691,Z181⟩,⟨Z532,(R (R (R Z1632 u28 28) u64 64) u160 160),Z3309,Z532⟩,⟨Z809,(R u101 Z1939 101),Z3821,Z809⟩,⟨(R Z1036 u92 92),(R u101 Z2304 101),Z4035,(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1106 85),Z2435,Z4115⟩,⟨(R (R (R Z429 u25 25) u41 41) u137 137),Z1341,(R u63 (R u55 Z2824 55) 63),(R (R (R Z429 u25 25) u41 41) u137 137)⟩,⟨Z564,Z1732,Z3449,Z564⟩,⟨(R Z908 u17 17),Z2035,Z3922,(R Z908 u17 17)⟩⟩,⟨⟨(R u1 Z92 1),Z1182,(R (R (R Z2567 u52 52) u58 58) u178 178),(R u1 Z92 1)⟩,⟨(R Z480 u14 14),(R u85 Z1490 85),(R u121 Z2942 121),(R Z480 u14 14)⟩,⟨Z656,Z1811,Z3546,Z656⟩,⟨Z945,Z2152,(R (R Z3951 u14 14) u78 78),Z945⟩⟩,⟨⟨Z155,Z1215,Z2644,Z155⟩,⟨Z516,Z1584,(R u126 (R (R Z3206 u122 122) u125 125) 126),Z516⟩,⟨Z783,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3670,Z783⟩,⟨(R Z985 u81 81),(R u108 Z2253 108),Z3978,(R Z985 u81 81)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u121 Z1268 121),Z2753,(R (R Z298 u69 69) u78 78)⟩,⟨Z538,Z1641,Z3318,Z538⟩,⟨Z820,(R u55 (R u37 Z1970 37) 55),Z3854,Z820⟩,⟨(R Z1040 u92 92),Z2340,Z4046,(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1110 85),(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z4121⟩,⟨(R u65 Z447 65),(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R u55 Z2863 55),(R u65 Z447 65)⟩,⟨Z570,Z1758,Z3491,Z570⟩,⟨Z923,(R Z2058 u100 100),Z3930,Z923⟩⟩,⟨⟨(R u65 Z117 65),Z1191,(R Z2588 u122 122),(R u65 Z117 65)⟩,⟨Z489,(R (R (R Z1524 u14 14) u29 29) u62 62),(R u121 Z3027 121),Z489⟩,⟨(R (R Z666 u69 69) u78 78),(R u36 Z1822 36),Z3604,(R (R Z666 u69 69) u78 78)⟩,⟨(R Z959 u17 17),(R Z2168 u122 122),(R (R Z3957 u14 14) u78 78),(R Z959 u17 17)⟩⟩,⟨⟨(R u36 Z159 36),Z1219,Z2675,(R u36 Z159 36)⟩,⟨Z520,Z1596,(R u126 Z3301 126),Z520⟩,⟨Z787,(R u37 Z1910 37),Z3747,Z787⟩,⟨Z992,(R u108 Z2261 108),Z4023,Z992⟩⟩,⟨⟨Z335,(R u121 Z1280 121),(R (R Z2777 u53 53) u62 62),Z335⟩,⟨Z545,(R Z1655 u92 92),Z3323,Z545⟩,⟨(R Z826 u78 78),(R u101 Z1997 101),(R (R Z3896 u14 14) u78 78),(R Z826 u78 78)⟩,⟨(R u85 Z1060 85),(R u126 Z2361 126),Z4056,(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1078 21),Z2409,Z4068⟩,⟨Z400,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R u126 Z2796 126),Z400⟩,⟨Z551,(R u36 Z1723 36),Z3352,Z551⟩,⟨Z897,(R u36 Z2022 36),Z3907,Z897⟩⟩,⟨⟨(R u65 Z68 65),(R u55 (R u21 Z1142 21) 55),(R u121 Z2516 121),Z4133⟩,⟨Z462,(R Z1390 u92 92),(R Z2906 u119 119),Z462⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u36 Z1772 36),Z3506,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z929,(R u121 Z2106 121),Z3937,Z929⟩⟩,⟨⟨(R u65 Z129 65),Z1200,Z2594,(R u65 Z129 65)⟩,⟨Z505,Z1537,(R u121 Z3041 121),Z505⟩,⟨Z760,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3644,Z760⟩,⟨Z970,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3966,Z970⟩⟩,⟨⟨Z173,Z1225,Z2684,Z173⟩,⟨Z528,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R u126 Z3306 126),Z528⟩,⟨(R Z798 u14 14),(R u101 Z1936 101),Z3816,(R Z798 u14 14)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u108 (R Z2271 u100 100) 108),Z4030,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1085 21),Z2421,Z4072⟩,⟨Z404,(R (R Z1338 u92 92) u122 122),(R u63 (R u55 Z2814 55) 63),Z404⟩,⟨Z557,(R u36 Z1728 36),Z3428,Z557⟩,⟨Z903,(R u36 Z2029 36),Z3914,Z903⟩⟩,⟨⟨Z88,(R u85 Z1167 85),(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178),Z4144⟩,⟨Z474,(R u85 Z1475 85),(R Z2910 u119 119),Z474⟩,⟨(R u108 Z606 108),Z1782,Z3524,(R u108 Z606 108)⟩,⟨Z941,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R (R Z3945 u14 14) u78 78),Z941⟩⟩,⟨⟨Z149,Z1206,(R Z2641 u119 119),Z149⟩,⟨Z512,(R Z1547 u78 78),(R u126 Z3200 126),Z512⟩,⟨Z775,(R u101 Z1889 101),Z3665,Z775⟩,⟨Z980,Z2222,Z3973,Z980⟩⟩,⟨⟨Z184,Z1231,(R Z2694 u100 100),Z184⟩,⟨Z533,Z1635,Z3310,Z533⟩,⟨Z811,Z1958,Z3823,Z811⟩,⟨(R Z1037 u92 92),(R u101 Z2320 101),Z4041,(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1107 85),Z2450,Z4116⟩,⟨(R u65 Z434 65),(R (R (R (R (R Z1363 u25 25) u28 28) u31 31) u59 59) u155 155),(R u63 (R u55 Z2826 55) 63),(R u65 Z434 65)⟩,⟨Z565,(R Z1737 u33 33),Z3469,Z565⟩,⟨Z920,Z2045,Z3923,Z920⟩⟩,⟨⟨(R u1 Z102 1),Z1187,Z2574,(R u1 Z102 1)⟩,⟨(R Z481 u14 14),(R Z1496 u125 125),(R u121 Z2943 121),(R Z481 u14 14)⟩,⟨Z660,(R (R Z1813 u97 97) u100 100),Z3598,Z660⟩,⟨Z946,(R u108 Z2154 108),(R (R Z3952 u14 14) u78 78),Z946⟩⟩,⟨⟨(R u36 Z156 36),Z1216,(R Z2645 u119 119),(R u36 Z156 36)⟩,⟨Z517,Z1585,(R u126 (R (R Z3207 u122 122) u125 125) 126),Z517⟩,⟨Z784,(R u37 Z1906 37),Z3694,Z784⟩,⟨(R Z988 u81 81),(R u108 Z2255 108),Z4017,(R Z988 u81 81)⟩⟩,⟨⟨Z331,(R u121 Z1271 121),Z2765,Z331⟩,⟨Z541,Z1642,Z3319,Z541⟩,⟨Z822,(R u101 Z1985 101),Z3866,Z822⟩,⟨(R Z1041 u92 92),(R (R (R Z2353 u14 14) u45 45) u62 62),Z4050,(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1111 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4124⟩,⟨(R u65 Z449 65),Z1379,(R u55 Z2869 55),(R u65 Z449 65)⟩,⟨(R (R Z587 u44 44) u140 140),(R (R Z1760 u97 97) u100 100),Z3495,(R (R Z587 u44 44) u140 140)⟩,⟨Z924,(R Z2060 u100 100),Z3931,Z924⟩⟩,⟨⟨(R u65 Z118 65),Z1193,(R Z2589 u122 122),(R u65 Z118 65)⟩,⟨Z495,(R (R (R Z1525 u14 14) u29 29) u62 62),(R u121 Z3028 121),Z495⟩,⟨(R (R Z668 u69 69) u78 78),(R u36 Z1825 36),Z3613,(R (R Z668 u69 69) u78 78)⟩,⟨(R Z962 u17 17),Z2170,(R (R Z3958 u14 14) u78 78),(R Z962 u17 17)⟩⟩,⟨⟨(R u36 Z160 36),Z1221,Z2677,(R u36 Z160 36)⟩,⟨Z521,(R Z1603 u127 127),(R u126 Z3302 126),Z521⟩,⟨Z794,(R u37 Z1911 37),Z3749,Z794⟩,⟨Z995,(R u108 Z2262 108),Z4024,Z995⟩⟩,⟨⟨Z343,Z1288,(R (R Z2778 u53 53) u62 62),Z343⟩,⟨Z546,Z1656,Z3325,Z546⟩,⟨(R Z829 u78 78),Z2011,Z3897,(R Z829 u78 78)⟩,⟨(R u85 Z1062 85),(R u126 Z2367 126),Z4057,(R u85 Z1062 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1080 21),Z2412,Z4069⟩,⟨Z401,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u126 Z2797 126),Z401⟩,⟨Z554,(R u36 Z1724 36),Z3412,Z554⟩,⟨Z898,(R u36 Z2023 36),Z3908,Z898⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1156 85),(R (R (R Z2537 u81 81) u97 97) u117 117),Z4134⟩,⟨Z463,(R Z1391 u92 92),(R Z2907 u119 119),Z463⟩,⟨(R u108 Z598 108),(R u36 Z1773 36),Z3517,(R u108 Z598 108)⟩,⟨(R Z930 u81 81),Z2117,(R (R Z3940 u14 14) u78 78),(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),Z1201,(R u55 Z2613 55),(R u65 Z130 65)⟩,⟨(R Z507 u78 78),(R u126 Z1539 126),Z3052,(R Z507 u78 78)⟩,⟨Z768,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3651,Z768⟩,⟨Z971,(R u108 Z2197 108),Z3970,Z971⟩⟩,⟨⟨Z175,Z1226,Z2686,Z175⟩,⟨Z530,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),Z3307,Z530⟩,⟨(R Z801 u14 14),(R u101 Z1937 101),Z3817,(R Z801 u14 14)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u108 (R Z2274 u100 100) 108),Z4031,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1103 85),Z2426,Z4075⟩,⟨Z406,(R Z1339 u122 122),(R u63 (R u55 Z2815 55) 63),Z406⟩,⟨Z558,Z1729,Z3430,Z558⟩,⟨(R Z904 u17 17),(R u36 Z2030 36),(R (R Z3918 u14 14) u78 78),(R Z904 u17 17)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1169 85),(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),Z4162⟩,⟨Z475,(R u85 Z1481 85),(R u121 Z2936 121),Z475⟩,⟨(R Z612 u92 92),(R Z1791 u33 33),Z3525,(R Z612 u92 92)⟩,⟨Z943,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R (R Z3946 u14 14) u78 78),Z943⟩⟩,⟨⟨(R u36 Z150 36),Z1213,(R Z2642 u119 119),(R u36 Z150 36)⟩,⟨Z513,Z1580,(R u126 Z3204 126),Z513⟩,⟨Z776,(R u101 Z1891 101),Z3666,Z776⟩,⟨Z982,(R u108 Z2250 108),Z3974,Z982⟩⟩,⟨⟨(R Z189 u100 100),Z1232,(R Z2696 u100 100),(R Z189 u100 100)⟩,⟨Z534,Z1636,(R Z3315 u127 127),Z534⟩,⟨Z812,(R u37 Z1959 37),Z3824,Z812⟩,⟨Z1038,(R Z2325 u125 125),Z4042,Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1108 85),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z4117⟩,⟨(R u65 Z441 65),(R (R (R (R (R Z1364 u25 25) u28 28) u31 31) u59 59) u155 155),(R u55 (R Z2829 u53 53) 55),(R u65 Z441 65)⟩,⟨Z566,Z1755,Z3470,Z566⟩,⟨Z921,Z2047,Z3925,Z921⟩⟩,⟨⟨(R u1 Z103 1),Z1189,Z2580,(R u1 Z103 1)⟩,⟨(R Z484 u14 14),Z1500,(R u121 Z2944 121),(R Z484 u14 14)⟩,⟨Z663,(R (R Z1814 u97 97) u100 100),Z3601,Z663⟩,⟨Z954,(R u108 Z2156 108),(R (R Z3953 u14 14) u78 78),Z954⟩⟩,⟨⟨(R u36 Z157 36),Z1217,(R Z2646 u119 119),(R u36 Z157 36)⟩,⟨Z518,Z1587,(R u126 (R (R Z3209 u122 122) u125 125) 126),Z518⟩,⟨Z785,(R u37 Z1907 37),Z3742,Z785⟩,⟨Z989,(R u108 Z2256 108),Z4018,Z989⟩⟩,⟨⟨Z332,(R u121 Z1274 121),Z2766,Z332⟩,⟨Z543,(R Z1653 u92 92),Z3321,Z543⟩,⟨Z823,(R u101 Z1986 101),Z3868,Z823⟩,⟨(R u21 Z1044 21),(R (R (R Z2354 u14 14) u45 45) u62 62),Z4054,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1129,(R u108 Z2474 108),Z4125⟩,⟨(R u65 Z450 65),Z1384,(R (R (R Z2885 u52 52) u64 64) u184 184),(R u65 Z450 65)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R Z1761 u97 97) u100 100),Z3500,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z925,(R u121 Z2093 121),Z3932,Z925⟩⟩,⟨⟨(R u65 Z126 65),Z1195,(R Z2591 u122 122),(R u65 Z126 65)⟩,⟨Z499,Z1527,(R u121 Z3029 121),Z499⟩,⟨(R (R Z669 u69 69) u78 78),(R u36 Z1831 36),Z3632,(R (R Z669 u69 69) u78 78)⟩,⟨Z967,(R (R (R (R (R Z2191 u41 41) u44 44) u47 47) u59 59) u171 171),Z3963,Z967⟩⟩,⟨⟨(R u36 Z161 36),Z1222,Z2678,(R u36 Z161 36)⟩,⟨Z522,(R Z1605 u127 127),(R u126 Z3303 126),Z522⟩,⟨Z795,(R u37 Z1913 37),Z3756,Z795⟩,⟨Z1001,(R u108 Z2265 108),Z4025,Z1001⟩⟩,⟨⟨Z344,Z1305,(R u126 Z2790 126),Z344⟩,⟨Z547,(R Z1657 u92 92),Z3326,Z547⟩,⟨Z883,(R u36 Z2016 36),Z3900,Z883⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u126 Z2369 126),Z4058,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1081 21),Z2415,Z4070⟩,⟨Z402,(R (R Z1336 u92 92) u122 122),(R Z2802 u117 117),Z402⟩,⟨Z555,(R u36 Z1726 36),Z3417,Z555⟩,⟨Z899,Z2025,Z3910,Z899⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1157 85),Z2541,Z4137⟩,⟨Z469,(R Z1392 u92 92),(R Z2908 u119 119),Z469⟩,⟨(R u108 Z600 108),(R u36 Z1774 36),Z3519,(R u108 Z600 108)⟩,⟨(R Z932 u81 81),Z2135,(R (R Z3943 u14 14) u78 78),(R Z932 u81 81)⟩⟩,⟨⟨Z139,Z1203,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z139⟩,⟨(R Z508 u78 78),(R u126 Z1541 126),(R u108 Z3095 108),(R Z508 u78 78)⟩,⟨Z771,(R u37 Z1873 37),Z3661,Z771⟩,⟨Z972,(R u108 Z2202 108),Z3971,Z972⟩⟩,⟨⟨Z178,Z1227,Z2688,Z178⟩,⟨Z531,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z3308,Z531⟩,⟨Z808,(R u101 Z1938 101),Z3820,Z808⟩,⟨Z1031,(R u108 (R Z2275 u100 100) 108),Z4034,Z1031⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1104 85),(R Z2432 u127 127),Z4114⟩,⟨(R u1 Z408 1),(R (R Z1340 u92 92) u122 122),(R u63 (R u55 Z2823 55) 63),(R u1 Z408 1)⟩,⟨Z560,Z1730,Z3447,Z560⟩,⟨(R Z906 u17 17),Z2031,Z3919,(R Z906 u17 17)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1180 u119 119),(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178),(R u1 Z91 1)⟩,⟨Z479,(R u85 Z1487 85),(R u121 Z2938 121),Z479⟩,⟨(R (R (R (R Z642 u5 5) u14 14) u29 29) u45 45),Z1808,Z3545,(R (R (R (R Z642 u5 5) u14 14) u29 29) u45 45)⟩,⟨Z944,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3950 u14 14) u78 78),Z944⟩⟩,⟨⟨(R u36 Z151 36),Z1214,(R Z2643 u119 119),(R u36 Z151 36)⟩,⟨Z515,Z1582,(R u126 (R (R Z3205 u122 122) u125 125) 126),Z515⟩,⟨Z777,(R u101 Z1895 101),Z3668,Z777⟩,⟨(R Z983 u81 81),(R u108 Z2252 108),Z3977,(R Z983 u81 81)⟩⟩,⟨⟨(R Z191 u100 100),(R u121 Z1265 121),(R Z2698 u100 100),(R Z191 u100 100)⟩,⟨Z537,Z1640,Z3317,Z537⟩,⟨Z813,(R u55 (R u37 Z1961 37) 55),Z3825,Z813⟩,⟨(R Z1039 u92 92),Z2329,Z4043,(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1109 85),(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z4120⟩,⟨(R u65 Z443 65),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),Z2859,(R u65 Z443 65)⟩,⟨Z567,Z1757,Z3488,Z567⟩,⟨Z922,Z2057,Z3929,Z922⟩⟩,⟨⟨(R u1 Z104 1),Z1190,Z2586,(R u1 Z104 1)⟩,⟨Z488,Z1511,(R (R (R u121 Z2945 121) u122 122) u125 125),Z488⟩,⟨(R (R Z665 u69 69) u78 78),(R u36 Z1819 36),Z3602,(R (R Z665 u69 69) u78 78)⟩,⟨Z956,Z2161,(R (R Z3954 u14 14) u78 78),Z956⟩⟩,⟨⟨Z158,Z1218,Z2674,Z158⟩,⟨Z519,Z1591,(R u126 (R Z3210 u122 122) 126),Z519⟩,⟨Z786,(R u37 Z1908 37),Z3746,Z786⟩,⟨Z990,(R u108 Z2259 108),Z4019,Z990⟩⟩,⟨⟨Z334,(R u121 Z1277 121),Z2769,Z334⟩,⟨Z544,(R Z1654 u92 92),Z3322,Z544⟩,⟨(R Z825 u78 78),(R u101 Z1995 101),Z3895,(R Z825 u78 78)⟩,⟨(R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u29 29) u53 53),(R u126 Z2358 126),Z4055,(R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u29 29) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1130 21),(R u108 Z2480 108),Z4126⟩,⟨Z455,(R Z1388 u92 92),Z2897,Z455⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1765,Z3501,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z926,(R u121 Z2100 121),Z3933,Z926⟩⟩,⟨⟨(R u65 Z127 65),Z1197,(R Z2592 u122 122),(R u65 Z127 65)⟩,⟨Z500,(R u126 Z1530 126),(R u121 Z3039 121),Z500⟩,⟨Z724,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3639,Z724⟩,⟨Z968,(R (R (R (R (R Z2193 u41 41) u44 44) u47 47) u59 59) u171 171),Z3964,Z968⟩⟩,⟨⟨Z162,Z1223,Z2680,Z162⟩,⟨Z524,Z1606,(R u126 Z3304 126),Z524⟩,⟨Z796,(R u101 Z1932 101),Z3810,Z796⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u108 Z2268 108),Z4026,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z346,(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R u126 Z2793 126),Z346⟩,⟨Z548,(R Z1658 u92 92),Z3327,Z548⟩,⟨Z894,(R u36 Z2017 36),Z3901,Z894⟩,⟨Z1076,(R u126 Z2372 126),Z4061,Z1076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
