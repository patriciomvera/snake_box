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
private def s2696052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125355600674856) (lf 57349) (lf 57349)) (lf 10847144907794660253702) (lf 5436448837) (lf 62129856946225)) (node (lf 756688309946753158) (lf 909359) (lf 12470404365078758055954) (lf 139105067180253)) (node (lf 47830433718291) (lf 99517749035156) (lf 68725987057741) (lf 3162411)) (node (lf 88521357582479) (lf 1581121) (lf 127008828350631) (lf 3309935))) (node (node (node (lf 10000343173) (lf 123157516910646) (lf 10000343173) (lf 10000343173)) (lf 22542605918217) (lf 15906480269) (lf 1007715)) (node (lf 2951623176328392572936) (lf 35737416572945) (lf 14832804037) (lf 141303956250849)) (node (lf 87421443301523) (lf 499771) (lf 122610245099679) (lf 3309885)) (node (lf 53330676293649) (lf 1613893) (lf 136904835899561) (lf 126453501706256))) (node (node (node (lf 4764917767) (lf 125358553464916) (lf 4764917767) (lf 4764917767)) (lf 1044931881915941000) (lf 16040714383) (lf 1728691)) (node (lf 10134659219) (lf 132504104607917) (lf 14430036119) (lf 3318163)) (node (lf 6715326495144419672198) (lf 68723839311925) (lf 6913040483) (lf 3162443)) (node (lf 29140078370853) (lf 1630279) (lf 13429734148748914294828) (lf 138548666662936))) (node (node (node (lf 22541666164741) (lf 126459138850916) (lf 22541666164741) (lf 22541666164741)) (lf 12685025453) (lf 123709085573265) (lf 1007707)) (node (lf 10182981044251920580612) (lf 12148170899) (lf 136354475966616) (lf 3326235)) (node (lf 10805780617) (lf 4362559519) (lf 130307497435301) (lf 3318163)) (node (lf 125905424130181) (lf 5436399685) (lf 62129856897103) (lf 100066161770526)))) (node (node (node (node (lf 1106053) (lf 138549740404776) (lf 1106053) (lf 1106053)) (lf 127005338443943) (lf 7315497029) (lf 62129789599792)) (node (lf 112161729937549) (lf 11745419407) (lf 14698602707) (lf 1153060609606910140)) (node (lf 30238247673863) (lf 3691405351) (lf 12839492372788973043788) (lf 3309867)) (node (lf 999887088878043278) (lf 35738221944865) (lf 8781695141208057757862) (lf 3219847))) (node (node (node (lf 11074117765) (lf 136351656640566) (lf 11074117765) (lf 11074117765)) (lf 22542538801160) (lf 5302181903) (lf 811059)) (node (lf 6493974569610265067656) (lf 91882494582086001678942224) (lf 990909030104334484) (lf 1157563659344281824)) (node (lf 100615985504407) (lf 1007675) (lf 53332555735073) (lf 3244351)) (node (lf 88521357598865) (lf 6778691653) (lf 1117020816129425576) (lf 86871619387416))) (node (node (node (lf 13355786375) (lf 138552693194836) (lf 13355786375) (lf 13355786375)) (lf 1433773) (lf 62128917192783) (lf 16712130743)) (node (lf 12013756563) (lf 132503030800529) (lf 14430150809) (lf 3178765)) (node (lf 13745439023113) (lf 11658900736126696767532) (lf 1876069) (lf 3293515)) (node (lf 55528894308389) (lf 6912925767) (lf 132507057823917) (lf 1490998))) (node (node (node (lf 1677860873) (lf 131956831289446) (lf 1677860873) (lf 1677860873)) (lf 15906218149) (lf 132505178579089) (lf 16846119099)) (node (lf 117110136283283) (lf 837769598330101906) (lf 6241869851) (lf 3293473)) (node (lf 102815008776339) (lf 532535) (lf 1062975421309026468) (lf 3309923)) (node (lf 810742502202318980) (lf 5369282628) (lf 7449927759) (lf 123155906297886)))) (node (node (node (node (lf 1089541) (lf 125356405981236) (lf 1089541) (lf 1089541)) (lf 127005875364007) (lf 14832771277) (lf 132507057856721)) (node (lf 96217938927759) (lf 1450033) (lf 51132995625029) (lf 1007727)) (node (lf 47832446984211) (lf 30239925518358) (lf 139103322218701) (lf 3244337)) (node (lf 18144022437905) (lf 141300197728417) (lf 132506789404901) (lf 92368640737296))) (node (node (node (lf 13221798021) (lf 123158187999296) (lf 13221798021) (lf 13221798021)) (lf 92919941079177) (lf 14966989007) (lf 2023651)) (node (lf 7674638256168252833928) (lf 132503030849705) (lf 5839142934) (lf 1157561459784024256)) (node (lf 118209782161559) (lf 12550824091) (lf 53332488618016) (lf 3350935)) (node (lf 123705863954577) (lf 55531042021381) (lf 68727060930661) (lf 105563317338136))) (node (node (node (lf 13355901063) (lf 131955757547606) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 5436448785) (lf 1117028512710705334)) (node (lf 29138736029715) (lf 1466419) (lf 16711950549) (lf 3227925)) (node (lf 17593863946260) (lf 139100906021045) (lf 59930162274341) (lf 3162451)) (node (lf 10773132750418941878276) (lf 56630687883271) (lf 139104127590573) (lf 1835104))) (node (node (node (lf 84122371432583) (lf 138554572243056) (lf 84122371432583) (lf 84122371432583)) (lf 1433647) (lf 1080978823360118928) (lf 68727731888189)) (node (lf 117110136283269) (lf 32988906012708) (lf 16846119067) (lf 3227941)) (node (lf 102265185853586) (lf 3959873567) (lf 56631493189671) (lf 3244397)) (node (lf 1368103) (lf 647245) (lf 132507192058063) (lf 136350046027806)))) (node (node (node (node (lf 2483200005) (lf 138550545711156) (lf 2483200005) (lf 2483200005)) (lf 1035923583082487942) (lf 15906480325) (lf 8892402629997261095088)) (node (lf 113810124955783) (lf 62126769446959) (lf 50583239802900) (lf 141304224751809)) (node (lf 84022336846697872777953286) (lf 135252212596886) (lf 123710025195679) (lf 3227955)) (node (lf 53330676293663) (lf 140750441906336) (lf 132506789404841) (lf 116557896908816))) (node (node (node (lf 2617319431) (lf 136352327729216) (lf 2617319431) (lf 2617319431)) (lf 1044931881915957412) (lf 16040714439) (lf 2056403)) (node (lf 5570207763) (lf 106114751766697) (lf 14430134471) (lf 3227907)) (node (lf 100615985488007) (lf 35738222026805) (lf 15101206689) (lf 3342661)) (node (lf 123708011454609) (lf 125907840311429) (lf 68727060930605) (lf 125354526933016))) (node (node (node (lf 22541666164743) (lf 126458870415456) (lf 22541666164743) (lf 22541666164743)) (lf 4094009381) (lf 7583965201) (lf 2056315)) (node (lf 46730922074117) (lf 3691405331) (lf 136354475983060) (lf 3293463)) (node (lf 10805780631) (lf 139100905971885) (lf 59380406452260) (lf 3195229)) (node (lf 95119098552453) (lf 127007486173319) (lf 1135039063399170220) (lf 2031736))) (node (node (lf 92919001325701) (lf 385063) (lf 5704933395) (lf 68726725247036)) (node (lf 954862087250813060) (lf 103915996995749) (lf 68725987057755) (lf 3211559)) (node (lf 1302559) (lf 450607) (lf 56631426072614) (lf 3162479)) (node (lf 56628540153895) (lf 1794253) (lf 131957436039342) (lf 105564391079976))))) (node (node (node (node (node (lf 155653) (lf 126455112319016) (lf 155653) (lf 155653)) (lf 10847144912193109417990) (lf 6241787981) (lf 62129856716849)) (node (lf 756688309946753156) (lf 11879702695) (lf 14430150867) (lf 139105067180221)) (node (lf 17044108140551) (lf 846776247694688404) (lf 68725718556749) (lf 3195179)) (node (lf 122606218043535) (lf 4362575921) (lf 131407143297191) (lf 3342703))) (node (node (node (lf 11074084997) (lf 125356540198966) (lf 11074084997) (lf 11074084997)) (lf 26940786663433) (lf 5436465223) (lf 1007699)) (node (lf 2951695233922430500872) (lf 62126769446953) (lf 14832803989) (lf 141303956250817)) (node (lf 100615582834835) (lf 8254890043) (lf 122609976598687) (lf 3326269)) (node (lf 10625612834976808763408) (lf 5704884293) (lf 136905372803241) (lf 131951059927056))) (node (node (node (lf 4765048839) (lf 126458065109076) (lf 4765048839) (lf 4765048839)) (lf 385069) (lf 1712209) (lf 1126035161941164210)) (node (lf 10403094675) (lf 132503030833297) (lf 9076798001593970114710) (lf 3326211)) (node (lf 7895918115861830975622) (lf 68723839311917) (lf 194620404039779) (lf 3195211)) (node (lf 24741763391493) (lf 5839118407) (lf 13429788193594314162220) (lf 1294366))) (node (node (node (lf 1677795333) (lf 131956697071716) (lf 1677795333) (lf 1677795333)) (lf 15906250925) (lf 132505178595473) (lf 1007675)) (node (lf 10182981059645083369476) (lf 12550856883) (lf 1794139) (lf 3178785)) (node (lf 720660063086346376) (lf 532539) (lf 1062977070778040516) (lf 3162467)) (node (lf 125906229502117) (lf 4765294601) (lf 62129856897071) (lf 105563719991326)))) (node (node (node (node (lf 1204357) (lf 100067638165556) (lf 1204357) (lf 1204357)) (lf 100616656707719) (lf 7315628109) (lf 62129655382064)) (node (lf 112161729912964) (lf 16040452263) (lf 14430134419) (lf 1153060609606779068)) (node (lf 47830433718279) (lf 3691405335) (lf 139103322218715) (lf 3326251)) (node (lf 999887088878010510) (lf 35738154827808) (lf 9076843046387410583718) (lf 83572547584016))) (node (node (node (lf 13221601413) (lf 138550679928886) (lf 13221601413) (lf 13221601413)) (lf 26391030841352) (lf 7449731087) (lf 679987)) (node (lf 7674638247921714299016) (lf 91882494649641645491191824) (lf 1761367) (lf 1157563659344281792)) (node (lf 118208171548823) (lf 3959840795) (lf 6510313552) (lf 3277119)) (node (lf 106113677910169) (lf 5704818693) (lf 1117024664621465768) (lf 92369177608216))) (node (node (node (lf 11208351879) (lf 123159664394326) (lf 11208351879) (lf 11208351879)) (lf 1532077) (lf 53331750412305) (lf 16577781975)) (node (lf 14161240211) (lf 132504104607889) (lf 16711950551) (lf 3260685)) (node (lf 18143619768329) (lf 11658900734477227950124) (lf 59930162520133) (lf 3342667)) (node (lf 55528088969221) (lf 5839052807) (lf 139104396091597) (lf 1572928))) (node (node (node (lf 2751602697) (lf 136354877866086) (lf 2751602697) (lf 2751602697)) (lf 12684992653) (lf 132506252353681) (lf 138555311210682)) (node (lf 99516071190661) (lf 1482805) (lf 549489738181656602) (lf 3326241)) (node (lf 120407194820755) (lf 4362461215) (lf 1062977070777794724) (lf 3342691)) (node (lf 1026919682631073957) (lf 4698177544) (lf 7449927727) (lf 125354929586206)))) (node (node (node (node (lf 1409359877) (lf 126455917625396) (lf 1409359877) (lf 1409359877)) (lf 127005338427527) (lf 15906513101) (lf 132507057856689)) (node (lf 113810124972175) (lf 35737416622121) (lf 51132995624981) (lf 999534)) (node (lf 47830836371463) (lf 100617327796375) (lf 139103053717709) (lf 3260721)) (node (lf 35736342749209) (lf 141300197630113) (lf 136904835916005) (lf 98965710602256))) (node (node (node (lf 7231862348606289805445) (lf 125357211287616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318121808009) (lf 16040730831) (lf 2023635)) (node (lf 1204243) (lf 106114751783057) (lf 47834259308566) (lf 3162371)) (node (lf 100615985488019) (lf 16845856923) (lf 17248821471) (lf 3178821)) (node (lf 123708011454623) (lf 11953940565911115702276) (lf 62129722662989) (lf 116558433779736))) (node (node (node (lf 13356032135) (lf 136353804124246) (lf 13356032135) (lf 13356032135)) (lf 3288703013) (lf 62128917192781) (lf 2039929)) (node (lf 46730922074131) (lf 3691421747) (lf 15101239449) (lf 3277077)) (node (lf 13745371906056) (lf 106115557138605) (lf 59380406698052) (lf 3227987)) (node (lf 10773348923201055662084) (lf 12027736550504854511622) (lf 130307497500845) (lf 1867876))) (node (node (lf 92918464454791) (lf 3288719399) (lf 1728595) (lf 68727664902236)) (node (lf 954846693886673028) (lf 32988906012692) (lf 9224371956933029675162) (lf 3309861)) (node (lf 119857371898002) (lf 483383) (lf 61029808136231) (lf 3260781)) (node (lf 30239724216359) (lf 745551) (lf 132507192058031) (lf 138549069316126)))) (node (node (node (node (lf 4630683653) (lf 105565330604086) (lf 4630683653) (lf 4630683653)) (lf 1035927981531652230) (lf 13758931085) (lf 9445818464107209818288)) (node (lf 113811198828687) (lf 35737416605737) (lf 46734747664404) (lf 141304224686305)) (node (lf 84023517438318590189256710) (lf 1107986125593821334) (lf 123710025162959) (lf 3309875)) (node (lf 35736342700049) (lf 1153027620096835744) (lf 136904835915945) (lf 117657408552976))) (node (node (node (lf 4764803079) (lf 138551351017536) (lf 4764803079) (lf 4764803079)) (lf 8560081976655523119240) (lf 13893165199) (lf 2056371)) (node (lf 3422740499) (lf 97318390276241) (lf 14430134423) (lf 3252619)) (node (lf 118208171532423) (lf 68723839311931) (lf 17248821409) (lf 3211591)) (node (lf 1008894837821472912) (lf 125908377182341) (lf 62129722466349) (lf 126454038577176))) (node (node (node (lf 1677795335) (lf 131956428636256) (lf 1677795335) (lf 1677795335)) (lf 7315234853) (lf 62128917192721) (lf 1024123)) (node (lf 46732801155093) (lf 11289668611578937106450) (lf 123159665344664) (lf 3326231)) (node (lf 10268893321) (lf 864795044787683500) (lf 130307497681061) (lf 3277149)) (node (lf 125905692598437) (lf 127008023044231) (lf 1135037413527748780) (lf 2064508))) (node (node (lf 92919001391241) (lf 3154436111) (lf 6107619411) (lf 141304224768237)) (node (lf 1237015) (lf 103915996881045) (lf 68725718605909) (lf 3227943)) (node (lf 2214846491) (lf 450591) (lf 60480052314150) (lf 3211631)) (node (lf 56627600613383) (lf 1794255) (lf 131407076245678) (lf 116559507521576))))) (node (node (node (node (node (lf 155655) (lf 131952670539816) (lf 155655) (lf 155655)) (lf 100617059377319) (lf 7315529805) (lf 62129789829200)) (node (lf 1207006484530044932) (lf 11879702671) (lf 14698586323) (lf 139104127525053)) (node (lf 30238650343447) (lf 103366241058964) (lf 12839366271999406669900) (lf 3244331)) (node (lf 720663361889681550) (lf 4362575905) (lf 9076870068535266394310) (lf 3252619))) (node (node (node (lf 13221568645) (lf 126456051843126) (lf 13221568645) (lf 13221568645)) (lf 26940786647049) (lf 7449747535) (lf 1007667)) (node (lf 2951695242168969052172) (lf 62125695639569) (lf 14295802005) (lf 141303956119745)) (node (lf 118207768879251) (lf 483379) (lf 1008928926708973774) (lf 3162431)) (node (lf 10625756967207516225560) (lf 6778626117) (lf 1117024664621465828) (lf 138548129792016))) (node (node (node (lf 10134560903) (lf 131955623329876) (lf 10134560903) (lf 10134560903)) (lf 483373) (lf 6510223439) (lf 16712130791)) (node (lf 10403111059) (lf 106114751733905) (lf 15101255893) (lf 3350935)) (node (lf 1253401) (lf 68723570810925) (lf 15504023779) (lf 3244363)) (node (lf 55528357437477) (lf 6912860231) (lf 13429788191944442740780) (lf 1376296))) (node (node (node (lf 2751537157) (lf 136354743648356) (lf 2751537157) (lf 2751537157)) (lf 12684992677) (lf 132506252353741) (lf 16980599003)) (node (lf 99516071190675) (lf 12282388627) (lf 6241869907) (lf 3211553)) (node (lf 1270046982769172498) (lf 4362526767) (lf 1062977070778040484) (lf 3195235)) (node (lf 125905692565637) (lf 5436399625) (lf 7584211023) (lf 116558836432926)))) (node (node (node (node (lf 1204359) (lf 105565196386356) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 6241755149) (lf 132507192107241)) (node (lf 9961593105864873598982) (lf 16040452239) (lf 981902380739747986) (lf 1139548160517701820)) (node (lf 47832447000599) (lf 30239992635415) (lf 139103053766869) (lf 3178801)) (node (lf 999886538786652302) (lf 106115557105825) (lf 9076870068535266164902) (lf 1179664))) (node (node (node (lf 11074183301) (lf 116561118134336) (lf 11074183301) (lf 11074183301)) (lf 26391030824968) (lf 495439944778039310) (lf 67076786634802)) (node (lf 7674638256168252850316) (lf 106114751783081) (lf 47834326425623) (lf 1157563659344150720)) (node (lf 100615582834823) (lf 12685107355) (lf 6510313504) (lf 3309887)) (node (lf 123705863954585) (lf 6778560517) (lf 1117024664621449384) (lf 98966247473176))) (node (node (node (lf 13355835527) (lf 125358687682646) (lf 13355835527) (lf 13355835527)) (lf 1532079) (lf 6510223437) (lf 16577781943)) (node (lf 7748434236364146507923) (lf 8855301943827497320616) (lf 15101255833) (lf 3244303)) (node (lf 18143619751945) (lf 106115557187765) (lf 59930162520101) (lf 3211601)) (node (lf 55528894341157) (lf 6912794631) (lf 139104396091565) (lf 1736788))) (node (node (node (lf 2751668233) (lf 138553901154406) (lf 2751668233) (lf 2751668233)) (lf 15906349229) (lf 1080987069898670284) (lf 2072701)) (node (lf 117108257235077) (lf 29140480991253) (lf 14832853147) (lf 3178789)) (node (lf 120409073901723) (lf 532527) (lf 1892455) (lf 3178861)) (node (lf 1026915284316102788) (lf 5369282568) (lf 7449731119) (lf 126454441230366)))) (node (node (node (node (lf 2483101701) (lf 131953475846196) (lf 2483101701) (lf 2483101701)) (lf 127005875298439) (lf 14027432077) (lf 141303419314385)) (node (lf 113811198713999) (lf 26941189333009) (lf 51132995510293) (lf 141304224751857)) (node (lf 47832447049751) (lf 100617260679318) (lf 1135030266232520908) (lf 3309873)) (node (lf 53328528793625) (lf 106115489988768) (lf 128108608659625) (lf 100065222246416))) (node (node (node (lf 1105927) (lf 126456722931776) (lf 1105927) (lf 1105927)) (lf 128104447385737) (lf 14027448463) (lf 2023603)) (node (lf 1543675923) (lf 132504104607919) (lf 5839044630) (lf 3187075)) (node (lf 118208171532435) (lf 1126003273486450842) (lf 15101321377) (lf 3227973)) (node (lf 106113677861009) (lf 125908377247941) (lf 62129722662957) (lf 117657945423896))) (node (node (node (lf 1122313) (lf 138552827412566) (lf 1122313) (lf 1122313)) (lf 4094042157) (lf 7584096337) (lf 17249018089)) (node (lf 46732801122323) (lf 3959857203) (lf 16711852185) (lf 3326229)) (node (lf 17593863946248) (lf 139101174472885) (lf 59380406698020) (lf 3277139)) (node (lf 10773348927599370608644) (lf 127008023109831) (lf 139104127393965) (lf 1884262))) (node (node (lf 92919001325703) (lf 401455) (lf 5839167571) (lf 68727664902204)) (node (lf 954862087250813074) (lf 29140413874196) (lf 1810525) (lf 3326245)) (node (lf 119859250970779) (lf 483359) (lf 60480052543558) (lf 3309933)) (node (lf 56628003282983) (lf 181425459019852) (lf 132507191861423) (lf 98967321215016)))) (node (node (node (node (lf 4630814725) (lf 116560447045686) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 15906611405) (lf 9445818464106941382832)) (node (lf 927837190414786694) (lf 62125695672361) (lf 50583239688212) (lf 141304224686273)) (node (lf 84023517546408279848181766) (lf 135252212498582) (lf 123710025162911) (lf 3178813)) (node (lf 53328528744465) (lf 140750441808032) (lf 136905372803301) (lf 123154966773776))) (node (node (node (lf 1543626759) (lf 117661971955796) (lf 1543626759) (lf 1543626759)) (lf 1044928033423917192) (lf 16040845519) (lf 1859795)) (node (lf 5570224147) (lf 132503030833321) (lf 14967038151) (lf 3260675)) (node (lf 118209782210711) (lf 68723570860085) (lf 9445746397716005126304) (lf 3293511)) (node (lf 1008911880453030032) (lf 116561924366468) (lf 68726792429645) (lf 131951596797976))) (node (node (node (lf 2751537159) (lf 136354475212896) (lf 2751537159) (lf 2751537159)) (lf 7315365933) (lf 101553901350691461298487312) (lf 8389615707)) (node (lf 46732801122309) (lf 12282405043) (lf 1117015867253227672) (lf 3244315)) (node (lf 10805780629) (lf 1135012671898730668) (lf 130307766132901) (lf 3293533)) (node (lf 99517145063557) (lf 117661570228358) (lf 1957999) (lf 92369580261406))) (node (node (lf 684626317392527492) (lf 7449468967) (lf 5839151123) (lf 141304224768221)) (node (lf 17044108140563) (lf 103366241173668) (lf 53332555767885) (lf 3309863)) (node (lf 2214846487) (lf 385055) (lf 131407277777063) (lf 3244399)) (node (lf 56628540137479) (lf 14631420108) (lf 1974385) (lf 117659019165736))))) (node (node (node (node (node (lf 141838207991812) (lf 136350717116456) (lf 141838207991812) (lf 141838207991812)) (lf 96218610196615) (lf 6241755205) (lf 62129789829168)) (node (lf 95117487743109) (lf 16040468655) (lf 14295916691) (lf 1153060609606910172)) (node (lf 47830836387863) (lf 1499191) (lf 12839492374438441861196) (lf 3260715)) (node (lf 999887088878043286) (lf 4362477601) (lf 9076870068535266394278) (lf 3187075))) (node (node (node (lf 10000375941) (lf 131953610063926) (lf 10000375941) (lf 10000375941)) (lf 26391030841380) (lf 7449731143) (lf 811091)) (node (lf 97317584773263) (lf 91880723694654925561987088) (lf 121510330671253) (lf 141303419248833)) (node (lf 87421443301511) (lf 483355) (lf 1843297) (lf 3211583)) (node (lf 10625756967207516225552) (lf 5167947781) (lf 1080992019110461608) (lf 1245208))) (node (node (node (lf 11208302727) (lf 136353669906516) (lf 11208302727) (lf 11208302727)) (lf 163831125229612) (lf 7583965263) (lf 16712130775)) (node (lf 14161207443) (lf 132504104607913) (lf 16711868629) (lf 3178761)) (node (lf 18143619768341) (lf 11658630518499585720364) (lf 15436906723) (lf 3260747)) (node (lf 29139809902597) (lf 5302181895) (lf 139104396091621) (lf 1474612))) (node (node (node (lf 22541666230281) (lf 138553766936676) (lf 22541666230281) (lf 22541666230281)) (lf 11611185293) (lf 123709085556881) (lf 16980598971)) (node (lf 117108257235091) (lf 12550824083) (lf 8255152219) (lf 3244321)) (node (lf 1270064576834289691) (lf 4362526751) (lf 1044961022799544484) (lf 3228003)) (node (lf 125906229436549) (lf 5436383241) (lf 7584210991) (lf 117658348077086)))) (node (node (node (node (lf 9798992004) (lf 123157382692916) (lf 9798992004) (lf 9798992004)) (lf 127004935774343) (lf 14027432133) (lf 141303419363505)) (node (lf 87420906365063) (lf 1071953480082833550) (lf 1744981) (lf 1153060608667254972)) (node (lf 47830836371475) (lf 3691307031) (lf 139103322218709) (lf 3211569)) (node (lf 1318945) (lf 141300197728433) (lf 9076870067985174806694) (lf 86871082516496))) (node (node (node (lf 13221666949) (lf 117660629778496) (lf 13221666949) (lf 13221666949)) (lf 97318121824421) (lf 14027448519) (lf 2056439)) (node (lf 7674638256168252850312) (lf 97318524493969) (lf 5839142982) (lf 1157563658807279808)) (node (lf 118207768879239) (lf 16845873339) (lf 6510215200) (lf 3326271)) (node (lf 106113677910161) (lf 55531042086981) (lf 1941613) (lf 100065759117336))) (node (node (node (lf 11208417415) (lf 126458199326806) (lf 11208417415) (lf 11208417415)) (lf 12483674284) (lf 7583965261) (lf 16577650871)) (node (lf 1220629) (lf 8855234388183685070992) (lf 16711868569) (lf 3178773)) (node (lf 144128933447761928) (lf 139101174472891) (lf 55531981545509) (lf 3293521)) (node (lf 55528894275589) (lf 56630687948871) (lf 139104127590605) (lf 1753174))) (node (node (node (lf 79790579942186610048679940) (lf 136355548954736) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906218125) (lf 1008921229322190992) (lf 68727732019293)) (node (lf 117110136316053) (lf 33538661720085) (lf 14698569883) (lf 3195173)) (node (lf 120409073868947) (lf 532511) (lf 61029808365639) (lf 3195245)) (node (lf 1026919682631049348) (lf 5369266184) (lf 13503521126143398363182) (lf 131951999451166)))) (node (node (node (node (lf 4630585349) (lf 136351522422836) (lf 4630585349) (lf 4630585349)) (lf 819750800968704134) (lf 14832738501) (lf 9445818464107210014896)) (node (lf 96217938911367) (lf 62125695688745) (lf 50583239802948) (lf 141304224751841)) (node (lf 47832446984199) (lf 135252212596902) (lf 123710025195735) (lf 3326257)) (node (lf 53328528793617) (lf 140750441906352) (lf 136905372803303) (lf 105562780467216))) (node (node (node (lf 1543577607) (lf 131954281152576) (lf 1543577607) (lf 1543577607)) (lf 792726454291169416) (lf 14966972615) (lf 2056419)) (node (lf 1812111379) (lf 132503030849681) (lf 14967038163) (lf 3195139)) (node (lf 118209782145171) (lf 1548349) (lf 15101304993) (lf 3293509)) (node (lf 123708011454617) (lf 117111747289221) (lf 68727060930637) (lf 123155503644696))) (node (node (node (lf 1140924423) (lf 125359358771296) (lf 1140924423) (lf 1140924423)) (lf 7315267629) (lf 6510223377) (lf 140754200477928)) (node (lf 29138736029701) (lf 3557187603) (lf 16711950489) (lf 3277079)) (node (lf 17593863929864) (lf 139101174472877) (lf 55531914428452) (lf 3178845)) (node (lf 99517413531813) (lf 118211393151111) (lf 1080994217999302828) (lf 1966192))) (node (node (lf 92918464454789) (lf 7449485359) (lf 6107603027) (lf 68727664771132)) (node (lf 954862087049461892) (lf 32988905898004) (lf 53332555817045) (lf 3162407)) (node (lf 119859250946194) (lf 3691372575) (lf 60480052543526) (lf 3342701)) (node (lf 30239321546759) (lf 1695949) (lf 131407143362735) (lf 100066832859176)))) (node (node (node (node (lf 9463472261) (lf 117659958689846) (lf 9463472261) (lf 9463472261)) (lf 26940786663461) (lf 14832738445) (lf 9445818463007429755056)) (node (lf 44533509529617) (lf 62126769446957) (lf 117112149942421) (lf 141304224555201)) (node (lf 84023517546408279781031942) (lf 1107986125593821334) (lf 123710025097375) (lf 3244349)) (node (lf 53330676293657) (lf 1153027620096835744) (lf 132506789388457) (lf 125353990062096))) (node (node (node (lf 2617434119) (lf 123159530176596) (lf 2617434119) (lf 2617434119)) (lf 1044931881915957384) (lf 14966972559) (lf 1859763)) (node (lf 3025491222364862709779) (lf 106114751766673) (lf 16577716439) (lf 3293443)) (node (lf 118209782145159) (lf 35738221977645) (lf 1859683) (lf 3342663)) (node (lf 1351717) (lf 125358017388676) (lf 68726792429613) (lf 136349643374616))) (node (node (node (lf 1140924421) (lf 138553498501216) (lf 1140924421) (lf 1140924421)) (lf 11879686309) (lf 132506252353743) (lf 8389615675)) (node (lf 10182836929063844724740) (lf 12550840499) (lf 136354475983000) (lf 3293467)) (node (lf 10268876937) (lf 4362559543) (lf 128108474179749) (lf 3342685)) (node (lf 125906229469349) (lf 126457663250566) (lf 7584211047) (lf 98966650126366))) (node (node (lf 756688309476966532) (lf 385039) (lf 6107586579) (lf 141304224768189)) (node (lf 30238247673875) (lf 103366241173652) (lf 68725987057749) (lf 3326247)) (node (lf 2080595991) (lf 11732417493144888000542) (lf 128108608413863) (lf 3285391)) (node (lf 10846928735012546469894) (lf 1679437) (lf 62129856946257) (lf 123156577386536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12ba439c3c9095d 0x18d418e4875879e 0xb7418c4315862a 0x21de23a84b0863b) (w 0x16c443cc3a90ab1 0x21f606d82f290f7 0x36c0a8487f85a6 0x1c141bc82469103)) (q (w 0x1c35c86bb1107 0x221e146809c910b 0x222631a863f0b0d 0x552445c10d02a1) (w 0x18ac258488d80d2 0x224623a8498911f 0x224e07280eb001d 0x3a44ac65b0ced))) (q (q (w 0x12c244bc121024e 0x5da44cc475022a 0x12d244dc2e505c6 0x171c408489d820e) (w 0x1a1a44fc8151032 0x6cc3f948a18c5e 0x1d0a451c85f1076 0x1dfc3b948a58f12)) (q (w 0x6dc0d587e88ee7 0x22a63c48702914f 0xc62455c6270aad 0x196c34948ad8c9e) (w 0x22c63118692915f 0x199c19a48b3895e 0x22de0eb824e916b 0x22e63e380ef0f99)))) (q (q (q (w 0x93a45dc63505fd 0xb4c17a48bd8572 0x230600a8013117f 0x2072461c2c7073d) (w 0x1a3a462c80b01de 0x1b0436c48c78b8e 0x1b6631d86888d83 0x1d22464c5df0c11)) (q (w 0x91c1fa87090ec2 0x3a417082fe9197 0x233e074800e919b 0x10a6214842b1165) (w 0x1c2a215c3550d15 0xc52385c2470d8a 0x18a42ab48d18416 0x2356333824e91a7))) (q (q (w 0x1b6a46bc2dd05fd 0x236608c86db8d8a 0x181246dc2050629 0xb1c12048dd8bbe) (w 0x23862a0855691bf 0x13ca471c5af0d1d 0x18ac24d44f38cca 0x1c26384824691cb)) (q (w 0x3a473c64f0635 0x23ae09688e98246 0xbda467c0f1119d 0xb4c17948ed8392) (w 0xa440c7838a91df 0x23ce32d867491e3 0x190a47ac3411129 0x18ac17946698cd2))))) (q (q (q (q (w 0xfd4452877a91ef 0x1ac3c548a58bde 0x23ee3c286b891f3 0x158c2b382690bb1) (w 0x98c134824091fb 0xd6412748ff8bb2 0x240e01681e89203 0x2402482c4f50951)) (q (w 0x242617f890786a2 0xfd400388fb0e89 0x242e2d7867491f7 0xc02486c2e50631) (w 0xeec47e490f916e 0x244e16982f09223 0xc0248ac6210aa9 0xb7c127491785ba))) (q (q (w 0xb9c33386429233 0x24760e485569237 0x332361c6c50d85 0x189c2a946c585c2) (w 0x190a490c497123f 0x13c4335492385c6 0x72411344f18c86 0x249e171824e924b)) (q (w 0x19ca494c475095d 0x1994321492b8cb6 0x24be0e48558925b 0xe6a498c3a91065) (w 0x11542984933866e 0x24de03683ec926b 0x43425a493988aa 0x24f608381549277)))) (q (q (q (w 0x8aa49fc2910715 0x3ec0aa49418546 0x251622d852e9287 0x15fc4a3c6450cad) (w 0x252e1d484969293 0x15944a6c5af0ce5 0x25461a08676929f 0x91a4a9c65b09fe)) (q (w 0x1ae435d87058e0a 0xea424e4955800e 0x256627f80db12af 0x1aec35cc6b9000d) (w 0x256e4ac87d28d77 0x136a4aec62b0931 0xa0c1cb495f8a4e 0x25764ae82f492c3))) (q (q (w 0x185c30e84130bb5 0x2596036894092c7 0x259e400883310c6 0x18724b4c3a907d5) (w 0x1b44b4496b8886 0x25b6033815492d3 0x1864018840f0779 0x1224334496f8aca)) (q (w 0x25c601881e88cd3 0x20424b9c06d07d5 0x1c2c3c149758752 0x1dec3c486b692ef) (w 0x208a4bcc5ef000e 0x1024339497b8752 0x25fe03687c492fb 0x260630c84430a61)))))) (q (q (q (q (q (w 0x844493c9270631 0x26164a685629307 0xe8427f85810afe 0x25ec260831c930f) (w 0x25441b4898712ea 0x261e27f865b0c8a 0x158a4c4c5c91305 0x8bc10b496f92de)) (q (w 0x16bc2b2896f0506 0x160c2bf80530ce6 0x13fc247865b0b02 0x149c33683810d5e) (w 0xc4486800e845f 0x26244b7c5630aca 0x14c32284c1045e 0xe0435785810afe))) (q (q (w 0x2602117c5270cda 0xc740f5498189fe 0xb7417e41eb84be 0x262e27f849c9313) (w 0x1fd44c6c06d0455 0x9844c4898b01b6 0x26040f589830522 0x15fc0f886450982)) (q (w 0x7ae106819f0b06 0x1f224c0c2e1001d 0x1abc0f5898b86d2 0x261c293866d0702) (w 0x82412741eb845e 0x1e9c4a681ea845f 0x7ae27f865b1292 0x20342d886a31029)))) (q (q (q (w 0x36c24e49879022 0x25be260896e931f 0x22fa4c8c45507d9 0x196c4c2499381b6) (w 0x263c3e3498589fe 0x26141d084ff131f 0x256c4c38672930b 0x196c2c0857f130a)) (q (w 0x7ac4a487a709fe 0x261e20c83bc930b 0x19ac126896f042d 0x122c17083f90c86) (w 0x1594018800f077a 0x25324b7c0530ac6 0x25ba4a6c65b09fe 0x26144a6856503be))) (q (q (w 0x123c2c0857f0c8a 0x1894179494d8cda 0x25441a080db12df 0x261622a83e892a3) (w 0x265624c86230ce5 0x1f2a4cbc6210aa5 0x1d141fa49998d46 0x26761a6824e9337)) (q (w 0x11544cfc3a907d1 0x26641e087d30fae 0x7ae4a6894903d6 0xc1417f81dd1301) (w 0x18ec197890e929b 0x26063118676921f 0x122c48d49a1892e 0x7840ed800f049e))))) (q (q (q (q (w 0x268e01883bc9237 0x20da4d2c2a31249 0xbd24d3c7f91272 0xb417f49a981b6) (w 0x25964b287c49357 0x1a640f883c1134e 0x269e3d389490d2a 0x259a4d6c26505fd)) (q (w 0x269c3eb496792d2 0x209a4b4c9490d2a 0x8344d3c83706d2 0x267c1b48822935f) (w 0x26c44cf88329363 0xf044d7891b08aa 0x8342c080530c8a 0x1a6434a89690412))) (q (q (w 0x414440491b9292 0x25a634a86569103 0x190a4d7c6990cad 0x1e5a33fc2fd0cfe) (w 0x262c034824f0576 0x26c60ab80550482 0x24044d880cf1299 0x67c3e5490180a6)) (q (w 0x19fc16f89011363 0x63405381868cff 0x93c33386430662 0x1a412087970576) (w 0x36c3f1815700aa 0x29e40d880d1102 0xba20c3c0db0f8d 0x8344c548818192)))) (q (q (q (w 0x82433f89b1014e 0x12e42bf8581041a 0x15fc4d784bd0982 0x67c29740a78c8a) (w 0x1e9c48d80a68cff 0x29e2bf86450cae 0x1f2a480c2d10605 0x29c3d381f112ca)) (q (w 0x1b4034879092cb 0x19144d789649367 0x17442b249658afe 0x20144c18967136b) (w 0xf0432b86990d2a 0x16042bf81f10c8a 0x1a544d349678982 0x259c32286570d32))) (q (q (w 0x1e9c48d80a712ca 0x1acc00340a78afe 0x1ad608486b38d6a 0x1f6a48dc06d0451) (w 0x2242053c1eb014e 0x12d20f5c4ff01b6 0x3ec18e496581f6 0x269e1e084ae92cf)) (q (w 0x29e05387cf08ea 0xe524dbc10902a9 0x1a643e549b9835e 0x24f60ca893c9377) (w 0x25da4dec1070fc1 0x1a4c14085ef06c6 0x270605387cc937f 0xc424e1c4c70f9d))))))) (q (q (q (q (q (q (w 0x259c25a49c585a6 0x144c28683fc92cf 0x19fe22a867e938f 0x1a543e589c98fae) (w 0x272e3d389490d32 0x242610b82dd1211 0xb842548025001d 0x98418082410c82)) (q (w 0x2736467894d03ae 0x190c0ee8487001d 0x273448c88cf0602 0xf741fb83fb0a2a) (w 0x8244a6890f098e 0x233c2c0857f0c8a 0x149c3e2890f80a6 0xeec2b349199396))) (q (q (w 0xe841e08972929b 0xc0432085150952 0xfec1fb88cf0a4e 0x269c3e749cd87ba) (w 0x273417c864308e6 0x16043d389cb1232 0x272c335864500a6 0x14c1ee83fb049a)) (q (w 0xc400742f9898e 0x190417084a91233 0x14c46782ff060a 0x149c4e5851505f2) (w 0x131c1ee83fb07ee 0x145425442f980a6 0x269e1c5882e8a2b 0x269a4e6c06d02a9)))) (q (q (q (w 0x176c30c829112ce 0x1abc243800f03ce 0xd3419789b10c86 0xf741fb842f049e) (w 0xbfc13284c7066e 0x85c16e89170cae 0xf04467890f05f2 0x15fc02985270c8a)) (q (w 0x272c3d385810b06 0x19ca053c0a70f9a 0x35c0ab42f98b62 0x243e0e482288b03) (w 0x1f3a4b3c4c71381 0xf043d389671276 0x189433b49a78f92 0xf044b249c185e6))) (q (q (w 0x1f5c49c87c492cb 0x8343d383c10d46 0x1f6a4d3c7cb134e 0x242c30c49cf9396) (w 0x67c1a0838b0522 0x272c1c086af0cb6 0x160c3d3842f0a4e 0x243a485c9cf0afe)) (q (w 0xb9432149cb80da 0x42c35c49cf890e 0x1d140aa87850202 0x13e429646b987ea) (w 0x29c48587c68e8b 0x8343fc40a7934e 0x29c4a4490b9036 0x29c4b383dc814f))))) (q (q (q (q (w 0xa8c3eb40a780a6 0x259e4b885629293 0x2bc054841508d9 0x27461b487ca934f) (w 0x19da4e9c1990a59 0x1c0c12349d589fe 0x25dc2f747038f12 0x276621285ff13af)) (q (w 0x1f3a4edc4ff0f99 0x24a405389dd899e 0x13543e649df8782 0x29e4ef80a713c3) (w 0x277e19983310c85 0x278e2dc83450ce9 0x279607d805502c5 0x5da04ec2890139))) (q (q (w 0xd4c4ce49e793be 0x924126835c933b 0x27ae2f3869293d3 0x15524f6c9a30ac9) (w 0x27c617a89ef8c52 0x12d24f9c3d509b5 0x189c2ba49f58792 0xacc4ce49f78966)) (q (w 0x3ca4fcc39d0732 0x97c17e49fb8182 0x27f613186890c76 0x1a4a4ffc45907d9) (w 0x22a437c4a018bbe 0x280e10188a9848e 0x19142cb86a10cad 0x164c2a2858a940b)))) (q (q (q (w 0x240a14a078c8a 0x26ac4c44a098016 0x22ac24d49ab85ba 0x4dc0074a0b8752) (w 0x14d629a84c2941b 0x154c507c6210ce5 0xf242ef857a9423 0x28562a085769427)) (q (w 0x92c16f81ed05f9 0x144029831a942f 0x286e0df83049433 0x232a50ec4390bf1) (w 0x15e250fc5e90bd6 0x15142c34a218c4e 0x289632083189447 0x181a513c5df0ae9))) (q (q (w 0x16bc3444a298bbe 0x28b64ba849a9457 0x163a517c5b10ce9 0x1562518c5dd0782) (w 0x3ec18d4a338b62 0x11641f74a3583e2 0xe7251cc06b146f 0x18ec17f4a3b8506)) (q (w 0x18ec5158558947b 0x28ae18282ff037e 0x28fe0f883c10b15 0x12ca520c211062d) (w 0x143c0794a439442 0x155a522c69f0d16 0x8c1824a478742 0x33c50d4a498042)))))) (q (q (q (q (q (w 0x29362e386889497 0xc12527c3c90965 0x1242c54a51819e 0x295631f82fc94a7) (w 0xc0252bc3a107dd 0x1b0c0034a598c7e 0x1644325858a8d87 0x1ac1f74a5b8a8a)) (q (w 0x297e15a899c94bb 0xc6a530ca3b062d 0x21dc42a4a63842a 0x1fba532c0fb0262) (w 0x15ea533c827022a 0xdec3f84a698792 0x29b60f3830094d7 0x2322537c28b062d))) (q (q (w 0x19345204a7188b2 0x29ce326831c9483 0xc524d6c9ad0601 0xcdc50d4a7583e2) (w 0x29de14183149437 0x15e253cc4590c15 0x29f61e48a7b8a82 0x29fe2d786590d19)) (q (w 0x1a3a166c25f0599 0xa943de4a8184d2 0xa944224a838f16 0x6cc1ce4a858f32) (w 0x2a260278316950f 0x93a545c4590f15 0x1612546c357069e 0x29dc1ce4a8f8a8a)))) (q (q (q (w 0x1fcc08a882a94ef 0xe7452f83989523 0x1a1c31b85689527 0x2a5e1aa8398952b) (w 0x219a54cc8d50d15 0x99c0f64a9b8752 0x11044434a9d8052 0x276025809c910f)) (q (w 0x220254fc6490639 0x192432b43318662 0x2a8609c88d09103 0x27f2551c10713e9) (w 0x19344c149fd86b2 0x2a960d783989307 0x1a512c6331449 0x1adc00346bf8d7e))) (q (q (w 0x1e35e80068d6f 0x91a35ec701048d 0x1c6416d42478e0e 0xb6e38d82da8e03) (w 0xfd2383c74107e9 0x1d1c1fa47198e86 0x1d063a483f48e37 0x12021fac74b07e9)) (q (w 0x1d5424047438ea6 0x12063a884808e8f 0x150a3a4c7670a85 0x1d942a1474b8ed6) (w 0x1d4e3b485428ea3 0x1c922a1c7630a85 0x1e1c37b47258f0e 0x1d563c387788def))))) (q (q (q (q (w 0x1c1a35ec7870d79 0x1e1c24047078f0e 0x150e3c385428903 0x1d62377c7890ddd) (w 0x1e243b747598f12 0x1ade3c486b68ec7 0x1d4238cc7890e31 0x1e1436847518f12)) (q (w 0x1bc63c286f08da3 0x1cd237dc7850df5 0x1e1438047358f0a 0x1d0e3c287428e03) (w 0x1b2a3a4c7850e91 0x1dfc38946cb8efe 0x1e3bf80068e27 0x1c6a123c77f048d))) (q (q (w 0x1d8436f471b8efe 0x1ba63b086e88dbf 0x1cf239bc7610e6d 0x1d843a7473d8ec2) (w 0x1d763b0875c8e9f 0x1d0235fc7610d7d 0x1cc439747418ec2 0x1bd639886f48e5f)) (q (w 0x1bfa370c7310dc1 0x1cc436a46ff8e62 0x1c8e39887228dab 0x1c5a375c7310dd5) (w 0x260c18a47178e62 0x1d860e489f08e63 0x1d960e488d305e1 0x1d9e16b82d512a9)))) (q (q (q (w 0x1da617b82f3038e 0xc044d6802303d9 0x1dbe4f782f08ed7 0x8343bcc64d0b15) (w 0x175c136868a8eff 0x77c17083008f0b 0x95c20488ca8f0f 0x204a3c4c5550aae)) (q (w 0xf2c35d49838792 0x12c425a847d13df 0x20542ef881293e3 0x2aa60ee8300954f) (w 0x1e143434aab85ba 0x2ab60e482f08f0b 0xe6454682b30739 0x2ac61d084a8955f))) (q (q (w 0x2ace51786251559 0xbf255ac19f1269 0x285c16f8ab7805a 0x2ae6151838a942f) (w 0x23ea507ca0f0aa9 0xfba55dc47908ee 0x2a6c0368abd88aa 0xd543e54abf9092)) (q (w 0x25fc1d48abc9583 0x6fc2ab4ac38f9a 0x125c0678627060a 0x9a42eb4ac5893a) (w 0xbf4564c41d158f 0x18bc31a86890d16 0x239647282f29597 0x1a3c345826311a9)))))))) (q (q (q (q (q (q (q (w 0x7d40fd895491ab 0x2b3e2ee8606959b 0xbfc016826903d9 0x1a3c345863b05fa) (w 0x6fc0f8822695a3 0xb744c48ad3862e 0x2b5e1c086b095ab 0x285e16f8a1705fd)) (q (w 0x2b6615f82b3049d 0xfd256dc0ff0d75 0x14bc56ec44908a6 0x2b7433084ea95bf) (w 0x1a443164ae18a52 0x182c304854d0d23 0x1afc05b80b915c2 0xb441b9870b0e12))) (q (q (w 0x72c0fb81f30606 0x8b411581bf038a 0x54a570c0cf029a 0x2fa571c22b061e) (w 0x1afc27284e905b2 0x1640a5852b07ea 0x2b8c385870900c2 0x198434944e986e6)) (q (w 0x2b9e3018add15cb 0x14aa574c63b0d19 0x2bae1b9870b15ce 0x2bb60aa830f0455) (w 0xd2a577c6590d15 0x13a21a5c6bd0e3a 0x193c56a44e98bca 0x1fac0d7879e95ab)))) (q (q (q (w 0x47c00386d695e3 0x2b5656a87c895e7 0x2bd63a087750b89 0x2bde07f80d302a1) (w 0xb7457cc13d0631 0x40c3614afb8c9e 0x18b257ec0d901a6 0x1154297454b8a96)) (q (w 0x2c0627b849695ff 0x14b2581c18f0731 0x28d40a84b0589ee 0x13d44714b07844e) (w 0x34c07e81509613 0x2c3608281509617 0xc7a587cabb0935 0x2c1456f4b1183e2))) (q (q (w 0x2c5656c83949627 0x13a258bc135001d 0x16d42d9828115c2 0x1f4c22a860b0c12) (w 0x1b4a274c7cf15aa 0x1b45764ad5800e 0x2bb620d808a95c3 0xbfc0df80cf160d)) (q (w 0x1d5c2844b079312 0xb745834b198e0e 0x2b843e44b078c9e 0xefa274c4e9160e) (w 0x3c40074ae18062 0x2b8620c8ae09637 0xff2274c4e90f9d 0x289a58ec5230a42))))) (q (q (q (q (w 0x15443054a278a82 0x1b422a83ef045a 0xcdc1c587ca963f 0x13a627483551362) (w 0x1a4a590c52915d5 0xfd42f2860514fe 0x1c2c27a84fd09ee 0xa5c590837315d6)) (q (w 0xea41f74a7f853a 0x7dc1884b2180da 0x1f0c57d87c89647 0x1f3c53f8b25832a) (w 0x26c253fc7cd09d2 0x2c4a53fca7f06aa 0x180c34986630e16 0x2c4e14e82970a5e))) (q (q (w 0x2c9e02c810302a9 0x29fc3e68b1309d1 0x2b6e0848ada94ff 0x38c0a94b138622) (w 0x72c589830b05b2 0x26c216cc6d10452 0x13a4148818f072a 0x1a4c194870a9653)) (q (w 0xa5c297860315ce 0x33c4824329853a 0xfbc0ab85310742 0x13a2482c06d08aa) (w 0x2412573cb290652 0xd5441789b10906 0x13a41518a7f15ce 0x29fe27f892a89d3)))) (q (q (q (w 0x1aa4148818f073d 0xe5a573c5270bfa 0x149c2fe86a90522 0x2cae27f85309653) (w 0x28ba194cb250651 0x21244208b2d8cb6 0x1f6c27f8aea965f 0x2ca419b8b2f0652)) (q (w 0x29fa194c29d052e 0x20cc4168a7f8b62 0xca615183291076 0x1af4575c71d068d) (w 0xc8c3858adc9653 0x19e433985310cba 0x16c427f8a0e95bb 0x87c16c87049663))) (q (q (w 0x188432f8555044a 0xca627483289667 0x1974191870715d5 0x19e4339844908a6) (w 0x2cc42d881c50c16 0xbac3e9832389fe 0xca427487db0702 0x2bac58f884095d7)) (q (w 0xc8c4194aeb8652 0xa0456e4323833e 0x2cc42d881c50c0e 0x1f6c19187d309fe) (w 0x13e456f432385d6 0xd0c140870b15ba 0x67c1c586070676 0x2124420882d0b62)))))) (q (q (q (q (q (w 0x13a41948aeb0646 0x28bc19b8ae68647 0x16c4592848f1666 0x1f6c1758297053a) (w 0x1f4c24189051362 0x19da191c32309d2 0x2c7c3e943298cbe 0x24aa191c7cf0646)) (q (w 0x4fc506433b8b62 0x1c3c1b9870289d3 0x283612b89058556 0x1640aa803f0451) (w 0x2b7e38c874c95bb 0xaac2e187630e1d 0x2b9e12b84050ec7 0x2bae383876d0b85))) (q (q (w 0x1f5c58fc69d0735 0x26c40c7829106aa 0x2cce12b8aea9663 0x150459ac5ef0d25) (w 0x91412987890c42 0x1c64387877b0556 0x2ce635e870c966f 0x6c2ac4b3b8556)) (q (w 0x1dec05b86b7167b 0x189c2f7815309d6 0x15540fc81f7061e 0xdcc59d82530452) (w 0x2b9c59b86610d26 0x9d4295844d088a 0x1fcc0368afb1056 0x67c0ca819d1662)))) (q (q (q (w 0x95c2e140b78646 0x55411183109663 0x2cfe00d8156966f 0x1c12480c1bf1201) (w 0x14b25a0c3250e02 0x1c5c1fa40b7816e 0x17bc2a0862c9687 0x16fc12a8678968b)) (q (w 0x16f41d78920968f 0x16f42008a109693 0x1c5639b87149423 0x2cea56acad501c5) (w 0x67444a82750642 0x2dc5a3852d033e 0x1042bc40b78646 0x9dc1398a14968f))) (q (q (w 0x18406c815684ef 0x2d362a085549697 0x1f6a59fc061167d 0xd5446b4b4f86aa) (w 0x2d1e01f8b4696a3 0x1c425a9c01b0aad 0x2b9c2aa4b558d76 0x2cdc13a82250c52)) (q (w 0x15042a94b3782aa 0x246e101891a96af 0xc0a59ec1cb1679 0x26225acc83b120e) (w 0x102c2ac4b5b86aa 0x2e42404b5d880e 0x1d8a05cc49309ca 0x10945a2476384ae))))) (q (q (q (q (w 0x1d5405c86931682 0x55c3868663016a 0x8941558b3b02aa 0x2d0613a82eb04a6) (w 0x17bc3c186ff1235 0x15543108693084a 0x2b9c5a08add169a 0x1ada48dc52f04ea)) (q (w 0x1c3c5a0c10901fe 0x8940e582ab02aa 0x28342a94b4584a6 0xc4416c8629092a) (w 0x1c4410f822502a6 0x1c3c5a082530556 0xb6612981cb0556 0x1e0439e83d307d9))) (q (q (w 0x109c1f647118bde 0xc4411181f70e22 0x52c18782288e23 0x18a431086930e22) (w 0x2d743b18b4d0aaa 0x9d40ce852905b2 0x1df421285ee85b3 0x188459f86bb0d26)) (q (w 0x15542ac8add01fe 0x2b9c5a28b37169a 0xb64592471184ea 0xb6605b832305d6) (w 0x1c4629787111235 0x1cf6181863b0d15 0x115c388476386aa 0xb6405b83230a5e)))) (q (q (q (w 0x1c461b188ca85b3 0x1c2c3bb491b96ba 0x13dc0714a0d9662 0x2cc622288ca95cf) (w 0xd8c12386d315ce 0x72c0aa8157016a 0xa6c14982eb044a 0x91e0cf852f0806)) (q (w 0x26fa573c3631419 0x15545a68b378c42 0x28342aa4ae795ce 0x109434983630c42) (w 0x14bc123840315ce 0xa4c0cf80b70646 0x154a123c2d90536 0x15045a342d98816))) (q (q (w 0x2b9e24184a8941b 0x120405c80bd02a5 0xc8433a854d0c5a 0xaac3868b3b064a) (w 0x9d427c84ff033a 0x2cd25a0c2530cb6 0x21415580a10896 0x1b4c3aa86cb0e26)) (q (w 0x38c01e8a0d0d9e 0x5540ab80b515aa 0x94c11281cb1682 0x196c13a850109fe) (w 0x1b041ba811e807b 0x80c37c86fd0e06 0x2cf42ab82570a82 0x55c05a8ad5167e))))))) (q (q (q (q (q (q (w 0x2b7413a822902aa 0x14bc21286928143 0x16fc12a86748897 0x6744828b248d97) (w 0xc3c05046d384ea 0xaac033822902aa 0x1b4c22587070e1a 0x140427f82eb007a)) (q (w 0x196c365827509f2 0x38c38386ce807b 0x72c0aa8157016a 0x67c225891b044a) (w 0x140427f82eb007a 0x196c365827509f2 0x19bc2a6862c807b 0x15364cb86748143))) (q (q (w 0x2b52369c44507d9 0x115c1f7470d816a 0x16fc48a86ca8e27 0x2dc01e82468d97) (w 0xc7a01ec7d30646 0x17340f640b78422 0x1d5602c89b6848f 0x232a48ac0190451)) (q (w 0xe2c190891b8896 0x19c41c5834306da 0x19c61c5850109f2 0x2b760e580610459) (w 0x71459ac06d0459 0xdb41c583210696 0xc42338c2eb0ce2 0xf43384b3d8442)))) (q (q (q (w 0x55c01f870c8ce3 0xc7259fc22b02aa 0x1b459f4b418c9e 0x112a59fc2eb15ba) (w 0x2d1634e899b15de 0x1f2259fc03d167d 0xf43e58b4f160e 0x2c1e59f84ff0ce2)) (q (w 0x2d3c3ed8b450fad 0x2d2c57b87550d76 0x13f427b8b070f96 0xc8c3388b3f09fe) (w 0x33c571467189ea 0x2c943e684830952 0x14a403683ef0742 0x2b8e338803d09ea))) (q (q (w 0x1a741658b4f0735 0x6743ed87d70f1a 0x2b8c27f89b1031e 0xc7a338c3230ce2) (w 0x6fc2ac4ae3827a 0x2c1e19b889495ef 0x25da59fc6710a59 0xa042b985ef0642)) (q (w 0xfac1f784450d26 0x225432d86730aa2 0x1b411681c50456 0x2d163be85ee92ef) (w 0x2d7e2ee82c30c35 0x2d3a5b0c9b1167d 0x1f6a5b1c337112a 0x1e340c782cb163e))))) (q (q (q (q (w 0x2d8c4bb87d7033a 0xc8c3388b3f16c2 0x1dd42e0403d807a 0xf43e943238e82) (w 0x19c627f852c807b 0xa4e149829b0e11 0x25de2f982110b0d 0xd1a01ec03d0f9d)) (q (w 0x11dc24b434786e6 0x2cfe1d683ea963f 0x17ba5b0c1f90451 0x4140aa4b638f02) (w 0x2d9e33283fc96cb 0xe6a5b4c3730e11 0x1a4a5b5c2cb035e 0x6040554b6d8bba))) (q (q (w 0x199c34441818162 0x2dc64a1831c96df 0x7b25b9c943153d 0x1a225bac9891356) (w 0x2dde12789070b9a 0x2c9c5858b4b0d75 0x2de61d083ea964f 0xf40368b730f91)) (q (w 0x2df622683ee96f7 0x20b25bfc4450a5d 0x11dc5804b81898e 0x13f422685309603) (w 0x2dee4e88b7a9707 0x21025c2c4f50a59 0x6bc4fc4b87898e 0x2e2e26387cc9713)))) (q (q (q (w 0x93a5c6c06d16e1 0x1f22160c2c1056a 0x55a5c6c647171a 0x1fb447081bf14a2) (w 0x2c82528c06d0752 0x2e3e5c4878d08ae 0x29425c8c1f90fa9 0x1f4c0368b8f16ca)) (q (w 0x115c3cc4a518f9a 0x2d3c27f889496cb 0x2e3452887cd066e 0x1a8c32b8597098e) (w 0x294601e864716f6 0x3ec5c6c3c10985 0x2e4e1d48ac4971f 0x2e4c27f8abf10e1))) (q (q (w 0x2e56185862c957f 0x219c595c4551655 0x1f5a55fcabf10c6 0x2afc595cb4f1656) (w 0xf434c84c70f9a 0xf25cbca5116f6 0x24d44314b999716 0x2afc56884f51726)) (q (w 0x131c5cc8b2b043a 0x294401e8b7b172e 0x2afe22a87d694a3 0x2b243444b2b8a5e) (w 0xcdc4d04ac98c76 0x1c8c1a34ac5958a 0x125c2df847707ea 0xd1e4d08921088a)))))) (q (q (q (q (q (w 0x248658d813b0f85 0x131c3eb8ac30fa5 0xf410e89b10d46 0x2d241a349a194a2) (w 0xea40cf84ff0a56 0x1f945c48798868f 0x2c941a387d29587 0x63c1758399169e)) (q (w 0x268426389b11586 0xf45288195033a 0x16141458216807b 0x2adc17f42178b16) (w 0x285410f8606868f 0xf43e7421f8aaa 0x268604780a8807b 0xbf2528c4a70605))) (q (q (w 0x18d43448347048e 0x177c10f42478c5e 0x10cc2fc421f8a82 0x2b0e39f83d2956f) (w 0x154a389c0690e25 0xefa58dc3a50b7a 0x7f41884b258832 0x1c1435f8adb16f7)) (q (w 0x108c2ba4b978e12 0x2e6e2978b99884a 0x7425cec3c107d1 0xd0433a41d184b6) (w 0x1af43b685c0973f 0x1c36b81189743 0x2e9622b852e9747 0x7c0454ba7833a)))) (q (q (q (w 0xc5200fc0ad015e 0x177c4574ba981f6 0x2eb62d886069757 0x1a1a5d7c69f152d) (w 0x171c3434bb18d36 0x2ed613182ce9767 0x29dc5dbca8d0731 0xe7c5da868e9773)) (q (w 0x2eee160839c976b 0x2b125dec399069e 0x19345314ac58752 0x2f062d7856a977f) (w 0x154a529c04714a5 0x160c10c4bc38b5e 0x2ef25e2c0530516 0x116c3054bbd8d3a))) (q (q (w 0x2f2622d8530978f 0x17862f083c50ae9 0x2b2a5e5c0e5001d 0x157c0f64247848e) (w 0x26b40f6455f8062 0xafc1ca4acb8602 0x28865108872857f 0x27d407d831503e2)) (q (w 0x78c2b24bcd8792 0x165c32b4bcf8b92 0x29c2c34bd18c8a 0x15142b240a78b0a) (w 0x2f562ce865697a7 0x2f5e2c985450ac5 0x2f660998139001d 0x2a7a5edc215140d))))) (q (q (q (q (w 0x2a2616e86491512 0x8625eec69517a9 0x15140534bdf809e 0x195a5f0c6450b26) (w 0x2f963228be38b26 0x1b0a5f3c5e50d25 0x27c45f4c1010216 0x10b25f5c99b07ea)) (q (w 0x17941e184298852 0x171c4508bdc885b 0x2fb6378899a9143 0x15045f7c3a90aad) (w 0x2fce0d78b1497e3 0x21da5fac069146d 0x143c3474bf7820e 0x27fe03489fe97f3))) (q (q (w 0x12ca5fdc1b9155d 0x15143214bfd821a 0xbfc170891897ff 0x67c0a84c01860a) (w 0x300660084a89807 0x14f2602c28d0315 0xc12603c69b08d6 0x110c1f44c0983be)) (q (w 0x303613481e89817 0x14b22b0c5610951 0x1ec0b14c0f833e 0x4ec2614c118352) (w 0x30562e385649827 0x130a60bc075047d 0x63c29643d787ae 0x14b260dc4f51833)))) (q (q (q (w 0xb1c30f4c1d832a 0x2dbe2e38b6e983f 0x159a137c26f0bb1 0x145c2794c218a8a) (w 0x309634f842a9847 0x1762613c4590c11 0xa8c3044c2984da 0x30b62fa86169857)) (q (w 0x18f42b38c0d0ac5 0x30be2d7860a981b 0x15e2618c69b118d 0xbb43164c3383e2) (w 0x30de106831a986b 0xbca61cc0ef0601 0x25a261dc31905a2 0x3941804c3d8b2e))) (q (q (w 0x1bec1014c3f83be 0x99e13381e89883 0x245a621c1690669 0x12942b34c4583be) (w 0x31264478310988f 0xbf2625c2870bf1 0x22f2626c1df05be 0xac411f48bd855a)) (q (w 0x193418b4c4f8412 0x248e326892298a3 0x314e1b983791195 0x25c62b1826512e1) (w 0x1a1c31b8c558aca 0x315e34a85c7118e 0x15d42bc827d03fd 0x316e2a2877e98b3))))))))) (q (q (q (q (q (q (q (q (w 0x113c339840707d1 0x52c2974c5d8b6e 0x3743614c5f87da 0x3a43624c6181aa) (w 0xd042e246c5890e 0x12246114c638392 0x1d9c1794c238a16 0x319634c8a968ecf)) (q (w 0x14ba633c3450ced 0x12c2634c457032e 0x174c2b44c6b820e 0x316e2ca8c5a8ba7) (w 0x1bc408b8b2303a5 0x31b638487050d7e 0xd14178825b0cf1 0xc4402184b298df))) (q (q (w 0x11d45274c71822e 0x24f6036893c98e7 0x12a463ac4f51129 0x31de07782ff066e) (w 0x8f263cc0f11551 0x12a2010c1dd0042 0x8445114a47948e 0x31ee2d785549447)) (q (w 0x55a458c8b10961 0x175c3444c7d80ce 0x6ac1cc4c7f8a22 0x320e19b868c9903) (w 0xfa2642c4410bf1 0x1c6c3a34c878812 0x322627f88908e8f 0xe52645c0fb0985)))) (q (q (q (w 0xd346264c8d8356 0x161c21c83dc991f 0x324e03a81629923 0xcdc4714c95825a) (w 0x5a60b480cc992f 0x142264cc6610c59 0x188c2574c9b8806 0x288a64ec44b0846)) (q (w 0x28c44584a238c9a 0xc5c07d863f096a 0x23ca518c64d062a 0x2c2264fc5b10682) (w 0x119430f4b09866e 0x10841374ca18b96 0x29e32280a684df 0x2282210c64517fd))) (q (q (w 0x166462748a18d2a 0x2d262818b4897ff 0x2fea490c0c11241 0x9646314bfb8d3e) (w 0x1b2e12986ca989f 0x20604080090105 0x20e07a800b01f1 0x3d62c486310b19)) (q (w 0x315a07cc2e1187d 0x100c50845898b3a 0x10b6223842c8b1b 0x2d6a508c1c9117d) (w 0x13f41fa4c3f83ae 0x150448e4c5789ee 0x1cf431c8560923b 0x23e22b0c68b0d1e))))) (q (q (q (q (w 0x2c2449748f980da 0x18b2584c7651296 0x44418586c30e96 0x12bc25883cb0792) (w 0x125c23a83a90756 0x73c17a430b88ea 0x328e23a894a98c7 0x32960fd80590451)) (q (w 0x25a2653c10d10ed 0x151c32149698b46 0x32a620c868e8a8f 0x54a4b5c5dd12d5) (w 0x32b60868cab80da 0x315a657c4171345 0x32c64a5849b18c2 0xf2423e81010965))) (q (q (w 0x32d62d188809967 0x15d265bc075001d 0x32ee2a08cb98792 0x12bc1f484731561) (w 0x32fe0868152997b 0x33062e683590d1d 0x23ea661c1010961 0x21dc2578101079e)) (q (w 0xe942d98552998b 0x25f424b4cc78c4e 0x1b3c06f4cc98a06 0x94c0ea40df8d66) (w 0x33360868c489997 0x1284019841f0111 0x1f541e483e8883f 0x169430d84430f9e)))) (q (q (q (w 0x176c4ce82090516 0x12a41d083bb076e 0xe4411b8241083e 0xd4c03c81b5071a) (w 0x3bc0ee830506aa 0x13542648c790c82 0x107e45e839c876f 0x176e3e78a7d0fa9)) (q (w 0x176c42689f510c1 0x9040f886a90b32 0x77420f838f046e 0x8da1c7c0fb06aa) (w 0x176e4ce88bd0516 0xc1463c82df071d 0x167c137438f83ba 0xeec4a685690066))) (q (q (w 0xedc1c7816284df 0xd5426484d504de 0x1e40ee830514b2 0xb1c2d2426f81de) (w 0x1442c78237047a 0xb842ed800f009e 0xd341808a590c6a 0xede1df84a8871f)) (q (w 0x16c42aa86270961 0x1f6c3e987cf0fae 0x27d45ff87d48bb7 0x176c667c7cf133a) (w 0x6fc07d83550992 0x9bc26a815b071e 0x22f411b438f81de 0x3e40ef800f009e)))))) (q (q (q (q (q (w 0xd34137815b071e 0x8dc103899c809f 0x3c03a8163071a 0x3bc07c81df071f) (w 0xe3a668c04f04de 0x9bc077830105c2 0x1f2408a8cce871f 0xc542d287cf0f86)) (q (w 0x2bfc5334ccf840e 0x333c5ff85db0f9e 0x3c1038315182e 0x6fc1aa84d50992) (w 0xd3413788bd133a 0x6ac0c78cd1071e 0x176e077804f02c6 0x5d41fc84ed076d))) (q (q (w 0x176c0bac4870d8a 0x9bc07781630356 0xede668804f069a 0x1aa2276c3bf0a29) (w 0x1494602451586aa 0x104428a85258c32 0x10461fb839d083a 0x106420785250d51)) (q (w 0x13b41fb84110952 0x1b140ba816b073a 0x8d403a800f090e 0x267445e83b702c2) (w 0xd340278cd1071e 0x132413780ef06aa 0x1a34354404f89aa 0x13d425483bf0832)))) (q (q (q (w 0xab41ca818f0a5a 0x18ec60484d504de 0x3bc02782ff0c82 0x75c17f82df049e) (w 0x586077804f060a 0xb7c0bac8bd072d 0x584077804f05fe 0xe3e163839482c3)) (q (w 0x63c0da8ba50f19 0x13e0278161071e 0x32340b0c37b0fd1 0x235c16f8821117a) (w 0xe3e02780ef05fe 0xc520b0c04f02c1 0x20841ce820502b2 0xd3445e899d02c2))) (q (q (w 0xc520b0c04f071e 0x20821dbcc9511d2 0xede1db841186f6 0x3e41e48a7b10ad) (w 0x81c104800f10b2 0x5841c883b703e2 0x212c13780ef0fd2 0x13c1c7899d0992)) (q (w 0x30e4118816282c3 0x81c00782e10242 0x149442d412181de 0x155422184590b5e) (w 0x212c1e4854107da 0x3d42f986a88463 0xfdc1ee823110b2 0x5ac0df823509da))))) (q (q (q (q (w 0x3e43628c3910ae 0x1e7400782e1090e 0x1540ad807b00ea 0x13541aa84c901de) (w 0x4841a688bd073a 0xe3c4ce81610356 0x58a027c26f009e 0x5840d5804f112e)) (q (w 0x1e32027c26f01de 0x14aa090c7c3032e 0x188c5f3415b89ca 0x5ae06d876082c3) (w 0x21f20cbc1071161 0x11841fe423185aa 0x18f4254423588ce 0x14bc201852c84df))) (q (q (w 0x1efc2648852871f 0x131c26a87b4876f 0x133c3d943b7876e 0x1354422441d907a) (w 0x1afc37e820088cf 0x326c38d875a890f 0x109c1e5897889db 0x107228ac873095e)) (q (w 0xc6a1dbc653076e 0x16542c3441d9112 0x1e92292c545041a 0x17ec30c45db88ae) (w 0x1b16102824e8c7b 0x18bc31d86670636 0x74c35f86f290fb 0x1c1437d81fe91d3)))) (q (q (q (w 0x299e22a860892f3 0x2ffe22283c307d1 0xbd220bc4171951 0x8c11c4c058392) (w 0x18ec3434c17847e 0x2a2e54587bc992b 0x1f32654c1910f85 0x13bc0bb4ccf81b6)) (q (w 0x1d5c28240cb8196 0x6447444ef8e0e 0x12ba668c2f105e6 0x31843a54cd38786) (w 0x54266ac3c90796 0xd6a66bc193020e 0xbc266cc249049a 0x2d406f4cdb839a))) (q (q (w 0x33760758a6c81bf 0x30da66fc3a311f5 0x72443d4c378c9a 0x338e0e4895c99c3) (w 0xf72672c64d0a49 0x7241164ce78092 0x304e1ed8c1299d3 0x299a185c65b0615)) (q (w 0x6440aa4ceb8bbe 0x33be06d815299db 0x3332678c5b91195 0x7e41154cf383f2) (w 0xc5c5ef831899eb 0x33de23e8ad497bf 0xc7a52bc06d14ad 0x19342c7896592ca))))))) (q (q (q (q (q (q (w 0x33ee0df856499f3 0x33f6188862b17f9 0x12c24b3c9670ac9 0x1ac1154cff8222) (w 0x340e26583dc9a03 0x341637c82590e05 0xc5a683c1290629 0x9742aa4d0985ba)) (q (w 0x4ac0b14d0b84b2 0x343e0fc89249a1b 0x344616a82d71599 0x2472689c4ff12a1) (w 0x71c1164d158752 0x28861e48a209a2f 0x290e1e881171485 0xc5268cc6f10e09))) (q (q (w 0x18d417e4d1b8262 0x14e02983de9a3b 0x2d3268fc2ef0715 0x11d424d4d218392) (w 0x36c692c3a91a47 0x34a635f86fc9a4f 0x6fc17b4d2b98b2 0x34be1e48a269a5b)) (q (w 0x32e2698c1f91425 0x14aa699c8730c4e 0x36c4724d3588aa 0x34e631588729a6f) (w 0xf7a69dc1bf0459 0xea424d4d3d809a 0x35c0688b969a7f 0x350e56d87049a83)))) (q (q (q (w 0x154a6a2c4ff1589 0x23ea0e8c55703a2 0xb541784d4781a2 0x352e2f486929a93) (w 0x2392386c01b0e19 0x25526a6c0db0752 0x13ec58f46cb8d96 0x11ec2574b1f8752)) (q (w 0x2bca6a8c3c91a9f 0xa6c1164d5385ae 0x2b7c22e4d55838a 0x355e069815295bf) (w 0x35660e583b10aad 0x11341f784070a61 0xe9416c85309ab7 0x16c5aa4d5d889a))) (q (q (w 0x8c2154c2a900c6 0x1ba40d34b55867a 0x35862f286089abf 0x8aa6b1c06d07dd) (w 0x7dc35d4d6584f2 0x1b469d4d678e0a 0x197c19e86749a77 0x1c126b5c8cb1ad3)) (q (w 0x1441ee4d6d8bce 0x182412b86049adf 0x1c6c3ad85069ae3 0xec01c8cfc9ae7) (w 0xc9c0b34d75821a 0x35e61c386089aef 0x8026bdc5b709dd 0xd8c38448a99152))))) (q (q (q (q (w 0x11d46644d7d86da 0x360612982f09aff 0x58a6c1c4f51a69 0x18842bb4d858ed6) (w 0x36262ef8a011b0f 0x362e35e871d0691 0x290a6c6c1f91441 0xa042bb4a4383fa)) (q (w 0x941de4d8f84f2 0x364e12e860a9b23 0x1aea455c3a91155 0x42c0a94d9581ba) (w 0x10406f4d9780b2 0x11d443b84af1b33 0x367600e822c9b37 0x9e419082590e11))) (q (q (w 0xe2c115822d0d7e 0x367e0a381490216 0x2fa436183d10965 0xcae19584ea9b43) (w 0xb661d782d9092d 0x33126d1c4e70c59 0x109c4574cc588ea 0x141a6d3c4af1b4b)) (q (w 0xc943164da987e6 0x36b607d88769b57 0x13ec6d7c65d0ced 0x36ce1b182929b63) (w 0x367e08586bf1b3e 0x349406980d910ee 0x1b0c58f83f49b6b 0x36e62df86749b6f)))) (q (q (q (w 0xb6a6dacdb50f89 0x1264273862d064a 0x150443b810105d6 0x24043164dbb88ea) (w 0x33c24a84e70aae 0x189419582da9203 0x2b044808c990657 0x18b2480c47505d6)) (q (w 0x1f6c27d865d0656 0x1afc6628dbb1202 0x11d42a08d5905b2 0x42c0808db505d6) (w 0x29cc41542d990ee 0x9cc101432b90da 0xc12480c229045a 0x6fc0678db51582))) (q (q (w 0x36435b86f91202 0xb6469281490202 0x36da662c8770216 0x33141958b491b4a) (w 0x42c16c8d2501b2 0x21dc25780fb0202 0xb407942d988ea 0x8a2662cb5116b6)) (q (w 0x329c16c4d598086 0x1a7c56842d98f8a 0x91416d4db586aa 0x139c480862d03aa) (w 0xf0c5f586f90de6 0x1adc35f874b00da 0x42c080810d17d2 0xeac6dbc407095e)))))) (q (q (q (q (q (w 0x19643494dbb88ea 0x36ea6dfc68d1b7b 0x12bc43b82eb0792 0x36ee23a84990936) (w 0x80a6e0c65f0ce9 0x332c0ea822b0486 0x4046cf4dc39202 0x37161aa83949b3f)) (q (w 0x36da6e3c47510e5 0x1f6a6dbc4af0792 0xc544154dc9915e 0x1bcc1e48dc29b97) (w 0x52435b86bf0df2 0x4040858dbb01b2 0x11d443b84af021a 0x3a16cc2d905d6))) (q (q (w 0x1bcc6e14dbb83ce 0x373635b86bf0df2 0x8aa6e7c8d70f91 0x8b2665c2291996) (w 0xb643e24dd184b2 0x374e6d283f485b3 0x35f43e54dd589f6 0xf8c1e489010382)) (q (w 0x1afc37c8d251b6e 0x42c080810d0d6e 0x126424d84af10ee 0x9546c54dd788ea) (w 0x26a417b82d51bb3 0xe1c18a881a9bb7 0x2d2c114822d03e2 0x126c6eb8017003a)))) (q (q (q (w 0x21dc08680fb08ea 0x3646cf880c9baf 0xb6443b8dd701b6 0x97416a83489b3f) (w 0x5ac0e489a905ee 0x1afc39083810f8e 0x5ae43b810b0202 0xa54115827b0145)) (q (w 0x139c31682d50e12 0x7042838085034e 0xf241f087531202 0x5ac6db83e302ae) (w 0x1afc1c08107021a 0x1be43728be90ebe 0x40435986c90d6e 0x101c43b810b095e))) (q (q (w 0x21623a84990936 0x21427d84071ba5 0x21dc5f484990936 0xdfa042c475095e) (w 0x225445783210502 0x2160c380848147 0x5ae1c08ddb0f8d 0x9ee45785731201)) (q (w 0x12bc14acdd50dfe 0x232a364c22908ea 0x5aa390c8af084e 0x8a411682730d92) (w 0x126424d8407003a 0x367c04280d900c2 0x11d443b810d0216 0x1afc16d408585b2))))) (q (q (q (q (w 0x2fa41e183f482d7 0x9541398d8a85b7 0xbdc114822d05aa 0x67c16d801d1352) (w 0x13f427f83e302ae 0x36c24c849b09ee 0x11d443b84af0f8e 0xbda042c2d9010a)) (q (w 0x35f216cc33f039a 0x2143e242db8d7e 0x22bc1408720810b 0x1c8627d83450d93) (w 0x370a6cfc3431b71 0x1c1c4cd86ed0df6 0x18b41868cca9b6f 0x1bb437f8dc29b73))) (q (q (w 0x36da6e1c5430e96 0x2ec6e1862d09ce 0x139c6dc4db79b9a 0x23ea6dcc74b0de6) (w 0x36da47dc3ab0786 0x101c23a83ab0786 0x12bc6e383e30082 0x36e26dbc87708ea)) (q (w 0xeac47d86c30d7e 0x4441e483e308ea 0x12bc6db84070082 0xe7a6dbc87708ea) (w 0x126a6dcc3550d3e 0x349423a84991b6e 0x370e04287a69b6f 0x1f526cec0171b39)))) (q (q (q (w 0x36226e6c7c914e6 0x8542c54dd394ea 0x375e31783189bab 0x1a3c39e85af15ed) (w 0x245600989148e7b 0x2bde00980190459 0xa4c360836f0231 0x37c02080b515ee)) (q (w 0x2143e5836306d2 0x11d425780411b6e 0xc3c3e440df90ee 0x1be44804ddb96a2) (w 0x1f6c28182949bbb 0x4c00c82290082 0x12bc1758db71b36 0xc3c042887708ea))) (q (q (w 0x4c00c82291bb6 0x36dc06780851b36 0xa5617580df10ee 0x366e21184270c09) (w 0x125c257801b1b31 0x36dc042847510ee 0xbda14ac29505d6 0x8b26ccc1c1067e)) (q (w 0x5c00e82f70706 0x3541b78ba29b6f 0x36dc16d4ddb81ba 0xbda6dbc49b1b32) (w 0x1c126efc1c104aa 0xfd26f0cddf04ea 0xf8c1164de38cc2 0x37841be87050382)))))))) (q (q (q (q (q (q (q (w 0x95c1164de186ea 0x1aec6f0849a9bcb 0x21dc23a84af0082 0x11d425780411746) (w 0x17443984de190ee 0xf2441a85450ad2 0x379e1d0881b1066 0xf8c1e482030455)) (q (w 0xe0c1b687050df6 0x7046f38de986c6 0xbd417981bf0392 0x10407d8de105ae) (w 0x11d424d8877095e 0x7041b988849bcf 0x12bc0208111117e 0x379c6f5c47510ee))) (q (q (w 0x1bec50089009bcf 0x9cc6188705106e 0x189416a833704aa 0x8b411488311066) (w 0x36dc45f82f505ee 0xc0e383b1002e 0x126424d84f51bce 0x21dc23a84af0082)) (q (w 0x379e1be87048763 0x1f2a6f6c5f30b1d 0x11d425780411bb6 0x32621d8c3b110ee) (w 0xea41d188fb19aa 0xec26f7c0d508ea 0x37e04280df13a2 0x170a14ac2950f8d)))) (q (q (q (w 0x7243b082f704ba 0x22fc0e38dea8763 0x18bc31d83189bd7 0x1a7c0db83989be3) (w 0xb5c1798df3866e 0x37cc17b4df59bc2 0x37ce6f58df5038e 0xfd26fac1b702c5)) (q (w 0x8a41e7857315ca 0xebc6fa80551202 0x1a7c23a81c91612 0x37d65de8862875f) (w 0x171c5d98c951bad 0x1a7c6fa87c90fae 0xdd46f34dd7836e 0x35406e86bb0382))) (q (q (w 0x21dc23a84af0082 0x37de1e489009beb 0x37435b86f907c6 0x11d4257804101aa) (w 0x102c2834df990ee 0x80c2b98a2915ca 0x379c121829d044e 0x125c27a8dd706ea)) (q (w 0x2e8c1d78df51bf2 0x1aec067866d01f6 0x1adc37c8c610ebe 0x11d4257804101ba) (w 0xebe6f980d510ee 0x37ba584c3a91611 0x7044424dd785a6 0x1d2c577862c910b))))) (q (q (q (q (w 0xd2412a822703f2 0xdcc44282f1066e 0x2c246eb849709ea 0x1aec38f83af05a6) (w 0x37cc06e80d518c2 0x104042869f1b86 0x19b443b8475095e 0x37e14a80df0702)) (q (w 0x1f421d7c5d10ad1 0x37a441d40df81be 0x126c43b84af0082 0x1b22577c2f308ea) (w 0x2bbc6e1c4fb067a 0x7046f082d705e6 0x126c20384af038e 0x20ea577c4750932))) (q (q (w 0xb5c16a8db70e42 0x10457782f505ee 0x126c2038877095e 0x8aa390c4750932) (w 0xc5414881f107c6 0xe0441588a3072a 0x43c17983371b86 0x12bc43b80fb05ae)) (q (w 0x11d424c849b080e 0x22bc1a443e38e42 0x1bec38e89010ae6 0x9cc6ef87050d7a) (w 0xbdc114822d05aa 0x1040e3801705ea 0x11d424d8877095e 0xbd40e083e295df)))) (q (q (q (w 0xe045778de105ae 0x13ec27543e38e42 0x33240bf84271336 0x20ec0bfc65b115e) (w 0x3545d186bb1bb6 0x266a390c04101ba 0xfbc31684030cc2 0xf0c6f78cd5092e)) (q (w 0x1f040db816300aa 0x1aec067847510be 0x1b2266ac0dd01aa 0x196c6d883751992) (w 0x70417682ef19aa 0x3545d180fb0392 0xf8c390804101ba 0x1b2623a8877095e))) (q (q (w 0x6dc0b180551bed 0x1b240bf885f0f82 0x1adc5d186f90e42 0x33c06e80d50d76) (w 0x12bc02080fb07c6 0x220a0bfc87708ea 0xbc43ed83e3868a 0x37435d8373110a)) (q (w 0x5fc16981111bd6 0x12bc02080df052a 0x37e042847510ee 0x5fe3d68b510f5d) (w 0x1b26211817d0a5d 0x1d043918d7d0691 0x13fc27e84f718ae 0xb5c17983c30642)))))) (q (q (q (q (q (w 0x12bc0e381c11bc2 0x3782390c4750932 0xbd416b8db715de 0x11d425780410e42) (w 0x1b2462b472190ee 0x1b240be852c8d93 0x37406a8c611746 0x11d425780410e42)) (q (w 0x95411346c990ee 0xf8c1b4830f0692 0x1c7c1b9888505e2 0x4446f580dd0d76) (w 0x21414a86c905a6 0x21dc23a84af0082 0x1d043a9408581be 0x1c1206fc3c30792))) (q (q (w 0x171214ac29d052e 0x13ec4cd43e38816 0xcf46a446c98a06 0xd841b587048e3f) (w 0x1c861f88da886c3 0xf241fa86ff0405 0x8841f747238786 0x3740e388be8443)) (q (w 0x23613f808c9107 0x2a5213fcb591019 0x171c46383371a5a 0xe8c1e588fa95df) (w 0x2d6601d8d5891f7 0x12cc01f80370451 0x1a744184b5996b2 0xa41334cc98d36)))) (q (q (q (w 0x99e2e88ae88053 0xfaa574c111017d 0x203a66ac3cb00ba 0x217c410883116b6) (w 0x356639b86f29a93 0x158a6d4c6370ac5 0x17440f44db18b22 0x36c62a28db09b6f)) (q (w 0x17026e1c0b51745 0x6cc3d44dd784ba 0x1f42453c8a70f6e 0x1a9c5494ddb836e) (w 0x378653a82289bbf 0x1c226f3c2a30c15 0x8740424de986ca 0x283c50d8678810b))) (q (q (w 0x152e337854a8cf3 0x1e32337c5cd0d61 0x19e2507c7cb035e 0xb4c63846798b62) (w 0x2a1a638cc611437 0x1f0a6f5c6a7058e 0x15926f9c7d10366 0x37d62cf81db0b92)) (q (w 0xfb202bc05707d9 0x6ac3e14df7806e 0x323c3338c7e9bf3 0xab44fe88bd11aa) (w 0x230e1aa8db91186 0xe6420fc34f083d 0x49c04c818a93fb 0x31c623a8c708133))))) (q (q (q (q (w 0xbc263fcb4718b1 0x16546104db98c4a 0xce419f87089843 0x37f6099800e9bf7) (w 0x37fe3db80db101d 0x12ca700c19b0f19 0x36c40a4e038796 0x61c3d34e058f7a)) (q (w 0x380e08b8e029c0f 0x2a2610c1df1841 0x4b44684e098122 0xac415e824e91a3) (w 0x1aec6bb8ae89c17 0x31c417a849b003a 0x1b8423a8a1b05a6 0x1fcc550800e95d3))) (q (q (w 0x6cc3f048099012 0x38360ef89889aef 0x1362707c54118b1 0x384632984ab091e) (w 0x9943474e138a4e 0x197632e84ea9c2b 0x296443685950acd 0xe8454d81df0792)) (q (w 0x336e19f8cda9c2f 0x30da2f1c5e30c11 0x18fc3bf4e1985ba 0x2143e24e1b986e) (w 0x387e13c82009c3b 0x1f02710c3ab07d5 0x13720bfc7b102fe 0x123c32984ab0a4e)))) (q (q (q (w 0x388e65387a689bb 0x222c6bbcd771041 0x229c4518b511c4b 0x1a7c4614e27831e) (w 0x38a63db87c11187 0x38ae4108b5110bd 0xb7418c81331011 0x7745d787f31056)) (q (w 0x2022716c3051176 0xb746e581331552 0x26743f9882b040a 0x38ac404ce2d06aa) (w 0x2147138e29194e 0xc5419a86c49553 0x331406080c310fa 0xd5424782dd187e))) (q (q (w 0x63c45388a31c4a 0x22f406188b48d8b 0x37141aa81dd001e 0x217c6a48aa105ba) (w 0x20aa45ac7e91042 0x2f6418a4d499186 0x2aac46b8907040a 0x1ca436480a29557)) (q (w 0x2d43d380d90d76 0x1a4c21388770082 0x28e23a84af0cb6 0xc74102899d1175) (w 0x28c08387af062a 0x388c43b80fb019e 0x38ac6f988088147 0x33c042817f17ee))))))) (q (q (q (q (q (q (w 0x38a444c88a68e53 0x28c3948809994e 0x1d4a051ce1d09ba 0xc942a5862d0ade) (w 0x196c34983211b82 0xdfc08788fa864b 0x109c3a0872d0502 0x152e23a84af0d26)) (q (w 0xc942a5811111f5 0x12bc34984270e82 0x21dc28184fb0936 0xc9623a865b1122) (w 0xcaa2a5c1f11b11 0x21c443b80fb1ba6 0x22d46a48ddf1186 0x387426e8aa90d8a))) (q (q (w 0x10aa195c0a3064a 0x5fa362c355147a 0x150463d417f97ee 0x386443e87bb0d12) (w 0x38340df80c10f72 0x1a7c5ad8c3f198a 0x1edc3e087af06aa 0xcac0bf8bf7091e)) (q (w 0x28c19284dd1c3a 0x387405183251012 0xcd412740a389ba 0xc5400782050186) (w 0xd1c0eb887d1542 0x30e55582dd1312 0x30e06188db120d 0x27f2051c0a30f95)))) (q (q (q (w 0x1f7a0bfc69f0366 0xc9440c817f17ee 0x203c40687ad1c0e 0x28e70e84dd0146) (w 0x18b2195c8c30fb5 0x49c0b144dd81be 0x22f4543472980ea 0x1cb634f8c81069e)) (q (w 0x20260518e131bb5 0x8ce18282330729 0xf243a08a3716c5 0x22543c684fb092a) (w 0x109c1408233066e 0x12bc457805500f6 0x21dc07d8d7f02c6 0x202423a865b064a))) (q (q (w 0x58a407ce1d0146 0x8ce43b80fb0466 0x28da43eca6511b5 0x15443887a51c2e) (w 0x58c6f58c11095e 0x11d443b80fb1522 0xd544ce885f10fa 0x2024709880f0466)) (q (w 0x3842051ce1d0146 0x28c06783250656 0x1f1c3e58e1d1012 0x8fc2cf81ee8147) (w 0x241c4c44233846e 0xcae1d58cde864b 0x202606980d90d85 0xe2a407ce190fa9))))) (q (q (q (q (w 0x23743dd487d84a6 0x100c1f748998f7a 0x196c27d84dc916b 0x203c3e444dd88ea) (w 0x12bc43b83c901f6 0x1d2c64c48dd88ea 0xda446e8e1c947b 0x1492051c7c70146)) (q (w 0x14963268c5b143a 0x381a46ec53f0b1d 0x96c1784a6585d6 0x196c4f18d7c9523) (w 0x1a6c22f853c9553 0x1a9c34d883a9557 0xf0462d87ec96c7 0x137261fc4b3149e))) (q (q (w 0x13761d488fb05ae 0x1b2264cc5e70c0d 0x125c06a80dd0d76 0x13ec26e4cdf8936) (w 0x109c66f865b1afe 0x8343ea44dd915e 0x3ec25783150792 0x386a66fc47510ee)) (q (w 0x337c3e44d498b32 0x37065de87d699bf 0x2ecc2cf85c71b51 0xbdc12d860a9b53) (w 0x372e34e83969b8b 0x11d426e4ddb858e 0x2ed65468bb489bb 0x74a708ccdf1c39)))) (q (q (q (w 0x100c1f44e1384b2 0x16d40e685589c2f 0x18b42f787050e96 0x1984572837906e6) (w 0x1d2e3c182d31ae6 0x1c1405282551b01 0x1bc1bc8373011a 0x1d2c201840d07de)) (q (w 0x1b3437386c7034a 0x37463886bb0d66 0xdec16980850936 0x13741e48cd306d2) (w 0x44423a8a1b1252 0x1be70880a310ee 0xea419586c31479 0x334c1e4806f0756))) (q (q (w 0x24a423a8a1b05a6 0x384405188770222 0x13dc574899a80df 0x334c0378c5709fa) (w 0x28c653837b08ea 0x37bc494406f9c22 0xb4c03784970932 0x384405184751436)) (q (w 0x166c648858a80df 0x23650e8586810b 0x12ba051c06f0fb1 0x6c55e40a59306) (w 0x97459441a58026 0x2a7a26ec281081b 0x1b3605186c79b5a 0x1f1a3a5cce7047d)))))) (q (q (q (q (q (w 0x166c4a346cd8d9a 0x286e0ed89b49253 0x2aaa51ec5f30b0d 0x104c29e4ae98a3e) (w 0x32462fa861a98e3 0x2eca6c0c40507d1 0x26d41274def8d36 0xa0c4838c4d14aa)) (q (w 0x28a626c23d0482 0x265c17c4e1189ae 0x386e36687c885f3 0x1f44185c4ff0615) (w 0x32da70dce1b1c22 0x386c3ed4cb780f2 0x38764c385649c37 0x21cc3ea4e238ace))) (q (q (w 0x166c713c4751c4b 0x8f403a80849c53 0x18d47148e270412 0xc1452c8301120e) (w 0x25ec24d4e298956 0x38b6107800e9c57 0x389c2cd815f047a 0x38a671480eb01ca)) (q (w 0x1f425f8cbf10fa9 0xda45604e2f89ae 0x17dc3a5858a9c63 0x29c127822f050e) (w 0x38c417f863f05be 0x12ac2cd81d71c5e 0x386c71487c91c4e 0x2fc2718c6cd0146)))) (q (q (q (w 0x38c40518645037e 0x2fc60518e1b1c52 0x1f4c5f880cf1a49 0x32dc0ef8c4c97e3) (w 0x2fc42d080f9189b 0x27d25f8ce1b0146 0x9d464c4cb7821a 0x386e63987d49933)) (q (w 0x1e9a714c10d18e5 0xbc4c34bf197e2 0x32e24c3c5670aca 0x261c1804cb98bbe) (w 0x22da718c6310c6a 0x22de17f830505be 0x1b34719cca70f91 0x16dc67846cd97e2))) (q (q (w 0x1b3636687c697e3 0x2e72678c3bd11f9 0x167c6264b9d8886 0x14441fe40f981f2) (w 0x305c0074c4d8a16 0x10e4705874a9c6b 0x30dc6a482e31112 0x265c517474b841a)) (q (w 0x1f5a4cbc5b10752 0x196c3668341145e 0x352602d8152945f 0x161a71bc6a1145d) (w 0x38dc3ed4acf959e 0x177407a4e378146 0x38ee10683149c73 0x2f0271bce370fa5))))) (q (q (q (q (w 0xd0469b8b9f0742 0x21610680849783 0x1eea71ec6490a8a 0x1ea409c8e3d149e) (w 0x38f607d836f0956 0x4436182d70c59 0x4cc09c83f5001e 0x30fc1e183cb01be)) (q (w 0xdbc32d85490966 0x13ec281847501f6 0x135c71e86cd12a2 0x126a06fc98b08ea) (w 0x239261fc5670742 0x28043dd4e3d803a 0xbac06d8e051c76 0x2f0271fc65b0d9a))) (q (q (w 0x38fc3d38d2d0cb6 0x135c36683410b42 0x38dc06f898b0d42 0x1f4206fc7db0146) (w 0x1f6c06f86cd12a6 0xfac01c857881bf 0x1f4435287ca9783 0x27da696c0df0146)) (q (w 0x232a71bc5df0792 0x37c3e54e3f8bca 0x140c27d88ca81bf 0x390e2a7849a9c83) (w 0x36c23a862d1326 0x126a722c65b05a6 0x1af437681d3003a 0xcdc1ca4e4786f2)))) (q (q (q (w 0x392e35187d69c93 0x34b4726c4ff1a69 0x1f6c05180df1c96 0x2f260ce8bc881bf) (w 0x20a2696c6bb06c1 0x391c4c94e4b94d6 0x212723c33d068a 0x32d405140858c92)) (q (w 0x135c3d34cb581be 0x1f2c65a898a9c9f 0x394654d849a996b 0x1f4a729c5a11101) (w 0x394c65a87cb145e 0x1eba517c0df0146 0x1ec265ace1106d2 0x28c5178cb509ae))) (q (q (w 0x391440d4cb58fb6 0x1b345178cb51316 0x3844723887e9c23 0x11d4517898b1036) (w 0x1b3465a80db043a 0x11d47298e509c23 0x21fc1c2888a9c8b 0x384441d8e451056)) (q (w 0x37c3668cb501b6 0x13fc4a54cb58146 0x39161b488209c23 0x28bc65a86cd12a6) (w 0x28bc185881a9c8f 0x1f6c65a8e471062 0x32d672787d0945f 0x384623a8e110146)))))))))) (q (q (q (q (q (w 0x391e05385dd115d 0x38463668d271c21 0x2092728ce530fa5 0x24a423a830b10e6) (w 0x28c06f8cb51ca2 0x37cc1cc4e519c22 0x21fc19b837b1cab 0x37c3e98e530f92)) (q (w 0x394470880a3145e 0x1b3472881eb0d9a 0x7f44aa40df8fb6 0x28be1e08e3883d7) (w 0x74a708c6611401 0x38e617982f5067e 0x1ac2728c091049d 0x34640e94e538bfa))) (q (q (w 0x395e1ee858e9a33 0x32026f4c35f1bd1 0x93a20fc1ab083e 0xc7c31f82e3147a) (w 0x9646c54e598c9a 0x337a72ec3211cb7 0x37c34c87cb06d2 0x113c6b940df8146)) (q (w 0x35ce4948e2699bf 0x182a72fc0df0146 0x37c6b94e618712 0x35ce43987ba81bf) (w 0x8024afc14512bd 0x71c4424d059a0a 0xbcc19b8398910b 0x21645f288569cc7)))) (q (q (q (w 0xb4c0db8e629ccb 0x1ee45f287ba9cc7 0x11d469f8e651cc6 0x398c7178e069cc7) (w 0x380c6584e2f85d6 0x200440283a9085a 0x200c4a385930b2e 0x23ec2574e6388ea)) (q (w 0x44424c849b09ee 0x1f4a088c87708ea 0x399e3ea88fb97ca 0xcdc1cf82910459) (w 0x37e40b1805505e2 0x399c0e480cf05a6 0x149c26d80fb022a 0x44443b848f0956))) (q (q (w 0x371c06f8e2f1cc6 0x3ec6e941118f96 0x192441241158962 0x1f524a3c657128e) (w 0xf2c6584e2f8b2e 0xea423a842d095e 0x399c4a38e2f0fae 0x1e9c26b87d10222)) (q (w 0x32c622b8a5c8223 0x38be2cb859d10c1 0x2642088cdc70221 0xd543e34e6380d6) (w 0xc1456482fe9ccf 0x28aa564c7c70d8a 0x165c71788130752 0x28ae32b8ac91b8e))))) (q (q (q (w 0xc1417f855d0db1 0x11d45158593014a 0x328c40840a58cae 0x29673380a49457) (w 0x28ac2a48a13113d 0x204c40584f503f2 0x22ec344868b0fea 0x1924322862f0cda)) (q (w 0x371c409489f814a 0x294322889f06aa 0x2a5c29b8ad0814b 0x164c6b9489f86aa) (w 0x12ac32b84db113e 0x7e450987bc9457 0x91c3dd87af149a 0x28ac31786450c92))) (q (w 0x91e3d587ad06aa 0x574515ce670731 0x11d424780a5048e 0x26ec3e5811101be) (w 0x14b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(15,62871669684270893737582734),(16,8560104494653659848837),(20,98967322140813),(30,8412530502476195242009),(39,8265100717857529208985),(41,126457663250599),(43,43985162870791),(55,8120885333),(64,92369178460297),(65,116560313385109),(66,75264155684703895750516870),(70,609139043437913678974176051366),(76,8191286701821508395143),(78,113260906021007),(80,37782953708079925550268453),(81,16643711061),(82,9335173945438708957208),(83,9187550532977523703905),(91,9076838516396282732694),(92,1751951388109856789),(97,9334876759545986932886),(101,14161494171),(111,136900539768917),(122,1071984270166769830),(124,9335137994713458876569),(138,824220861128695890),(144,86871083065377),(173,53332421533776),(176,7583981647),(180,63475505413779753958277267),(181,17531416866987303042596868),(186,1153027620096917673),(191,1139534413736255647),(192,62870636590030026458628232),(195,98961750958101),(203,60478978252825),(210,62128916701189),(232,88255311515560969450618884),(245,255033179546521786635035754500),(267,609136625549358428175966994566),(271,508966138433806377),(272,360325356336767013),(279,1040433780048076967),(280,382838957635182617),(281,596741507091464576815783280772),(282,123709689569425),(307,9335083946570597949613),(311,1022438075987951764),(315,56631627227183),(317,5963337929943838180897872756670470),(319,475422778704764485921533329460),(329,1819489987478298665),(330,1783487578738401321),(340,2271751207637107473953484406128649),(351,869298093786661009),(352,132504104681649),(358,8855301943827497287845),(364,454899300049461268),(365,292758166242902020),(380,4612194984565687418948),(389,563003285574426679),(394,12282282134),(398,135252212621462),(401,33853944789827131569438764),(402,1139511323186806948),(404,68725651243067),(405,3320796782121629925382),(408,100067639189659),(413,68727060865116),(419,103366241173637),(421,4575067281746565644332),(432,217707664736287),(455,6510190624),(471,9335083949869669654692),(472,901257829432690471489281269780),(475,136894969708568),(491,74357129229057803783684231),(497,13429788191944442880044),(506,224306412503116),(518,4021678471983831351342),(520,123157516910623),(523,1153060606586691772),(526,74357719601440899416244374),(527,9445872482559229943961),(528,9224493560170953719986),(532,495443793135919174),(533,9445872513898734166197),(534,7584014415),(549,67076719501344),(563,1121528258879160404),(576,14351972260597132320786),(579,30829305680793252013326340),(622,4095668111911370047540),(628,118209782145156),(630,37480131907821365780660300),(631,3542193746401240399948),(632,76171403451734880096239771),(633,9335052421375286984858),(650,33854018518252231057358852),(658,8855477612800871088297),(666,74357239909522245437104278),(673,213861857525859),(675,9224480048822248685746),(677,11208106087),(678,563009333827764284),(687,1049447026616762533),(688,633901773121805020831254225044),(704,238708374114467845),(708,76473745654667421699965096),(710,68726255394893),(745,8449626711987856973988),(749,1134986279256858705),(752,62129319985231),(753,508963388110798895),(798,596758434119235748101247860910),(814,563000537063768090),(820,9076816018191838306482),(823,77682819079764236257722541),(824,68725986992160),(828,6678387956154769383516),(831,62128917061657),(840,61029472682034),(857,213856219611140),(858,14351814601070975533060),(859,216055242866692),(860,222855504085979434330626260996),(861,218254266122244),(862,213858904293420),(863,222652312633348),(864,3318039),(865,224851335888900),(866,9445872497404247711892),(867,1121496924676612181),(868,1783494178157273166),(869,309515537338333352333466976260),(870,92914571714612),(872,3252501),(873,53331616120840),(874,3350805),(876,1153060608666992819),(877,3350807),(879,3318043),(880,3350811),(884,3318049),(885,3350817),(887,3219749),(888,3252517),(890,3350821),(891,3186983),(893,3252519),(895,3350823),(896,14646976032994075500562),(897,216057927548972),(898,217707194990636),(899,213861052039244),(900,222105241501740),(901,224854020571180),(902,3099363781346339233798),(904,3320765255824458498092),(905,53330877554705),(906,2662705),(907,3350833),(908,216060075294796),(909,220458121805900),(911,68723436593188),(912,1567320846489067599),(913,222855504012169952133688647686),(914,3187007),(916,6235720160275651002503),(918,9335065917327406260377),(919,3350847),(920,127005875339414),(922,3252549),(923,3318085),(926,633901772789619494721535385668),(928,222657145061452),(929,14647120165776485146642),(930,68725987041312),(931,27204004159657838140555282),(932,218259904036963),(933,72846340961480782957060246),(935,3318097),(936,216060880781411),(937,222108194734179),(938,247720521641435143),(940,3219805),(942,3318109),(944,486444288650321940),(945,77380587498735597255950484),(946,454900949786730537),(947,18135842856281024290144260),(948,18135842856281025699545094),(949,8412530547011919970441),(951,486444289120182308),(953,3285357),(956,8560329705973257527462),(959,8560329705973257527465),(962,77380587633869427754893516),(963,1031423831812767891),(964,250093509938992619872183500836),(1028,1842018978516606982),(1031,824258248953741414),(1081,6912925778),(1082,56630687973455),(1083,5839167510),(1084,59380406591524),(1085,563012082606972964),(1086,292766964148117536),(1087,382838957366747161),(1088,140754200363191),(1089,382836208453361669),(1090,17531453764973553806098438),(1091,131401304367238),(1092,1071984270166614182),(1093,391843406298685460),(1094,17593863946257),(1095,5838888982),(1096,50583374045204),(1097,99516071190662),(1098,8389361724),(1099,87421443301508),(1100,8855473066865012113432),(1101,119859049816219),(1102,47833453682713),(1103,77380587534781987266404520),(1104,1139547611097506012),(1105,9297884160865784561694),(1106,33854018585810625662386222),(1107,869283245211238424),(1108,30829748429675369062522886),(1109,55531042136100),(1110,118209782366358),(1111,1024110),(1112,7382687766),(1113,7382687814),(1114,51132458631176),(1115,846776247426293908),(1116,84122639433780),(1117,135802303979668),(1118,106115355779241),(1119,30240126828564),(1120,30240126607365),(1121,9335065917328211648672),(1122,6715303975492518330420),(1123,9445872508951536042172),(1124,62129319837744),(1125,3320765255823988736044),(1126,117110606307475),(1127,117110136283270),(1128,100616656593031),(1129,55529901023268),(1130,9445872497403912134830),(1131,103366375415956),(1132,123614657439076978249580550),(1133,100617059377302),(1134,9076870067983295496291),(1135,8892375584755768656008),(1136,56631627382820),(1137,1153060607593250925),(1138,382843355748802580),(1139,968374537145335958),(1140,30224768984008543076139012),(1141,100615582834820),(1142,454896551270359060),(1143,32989040254996),(1144,97317584117820),(1145,8389492796),(1146,68725651284021),(1147,45633759518740),(1148,83572547723273),(1149,140754200354916),(1150,76171182117838041390874820),(1151,76171182140357687318487176),(1152,88859811120683203371794438),(1153,810742502202318997),(1154,33852284380175972342005776),(1155,139100905971886),(1156,76471236595698683505442950),(1157,8523260544995784310824),(1158,135252212367507),(1159,454892702174330888),(1160,623994323909329235074650570885),(1161,32989040255012),(1162,22542538678277),(1163,100617461989524),(1164,108312969494662),(1165,302086689357514680561196957728),(1166,463926291520200745),(1167,59380406575172),(1168,7933059317931674083358),(1169,9224412492627606724791),(1170,454892702644117542),(1171,1107986125325435030),(1172,140754200354985),(1173,8389492828),(1174,9335160511064878760114),(1175,486444289657053225),(1176,1026926273861558336),(1177,1153027619291398205),(1178,62128917282848),(1179,43985163067417),(1180,508960088904769561),(1181,47833453879321),(1182,436896995362463769),(1183,97311141625888),(1184,508942494772543496),(1185,83015275585544),(1186,62128916791313),(1187,1153058409374597174),(1188,131945757810729),(1189,55531511914578),(1190,8560320698775009263749),(1191,70126147164337935236415580),(1192,4612100396326712680473),(1193,563003285440045109),(1194,2140029502323630850052),(1195,55531511914516),(1196,4612140935321770958873),(1197,8412278300896995483673),(1198,414377898519330836),(1199,117661972045849),(1200,1153027620096827559),(1201,633901471333153050184327233708),(1202,9076694401208206803031),(1203,71335183677961894102401192),(1204,1139547611433148585),(1205,9445818460804647608401),(1206,184665178586136593),(1207,67623992074260),(1208,584377824689863841435209760933),(1209,38487470710809),(1210,1026919676791791668),(1211,74357830281905344559374511),(1212,17531416839961858464342022),(1213,1026920776303419446),(1214,563017029805252677),(1215,11274493961),(1216,68725651431484),(1217,1035926876180766772),(1218,62128917102660),(1219,8560320698774942154901),(1220,103366375415972),(1221,1491009),(1222,26391030841369),(1223,810698516166377497),(1224,62128917102600),(1225,382836208453320729),(1226,563009333223923732),(1227,563012082606972988),(1228,141303956250688),(1229,217709342736460),(1230,106115557138606),(1231,55531042111558),(1232,53198639737299335484866695),(1233,116561924366501),(1234,4169419059958408093734),(1235,594278926303732231058777817224),(1236,382835108740366361),(1237,103366375415941),(1238,99517749108884),(1239,1139547611433074881),(1240,105559626096665),(1241,92368640614409),(1242,9335097462319832473764),(1243,247715573369208839),(1244,869298093987979409),(1245,141304224751680),(1246,6715326459403781218327),(1247,4501510013223724130348),(1248,563000534983155732),(1249,16711852118),(1250,30240126844950),(1251,139103053717710),(1252,131947905425433),(1253,454892702174330905),(1254,22542136057878),(1255,9224480046622218576019),(1256,1572919),(1257,53332488495135),(1258,563017030140862524),(1259,33854018585804027250196524),(1260,33551713343925724385755180),(1261,116556621946973),(1262,16711360598),(1263,1108009767241474203),(1264,16711360596),(1265,563017031214342189),(1266,720660062951104521),(1267,9076816017641746686098),(1268,138551351550127),(1269,8188207151),(1270,71335183677961896250147013),(1271,1787976885586771972),(1272,218258896764932),(1273,8523404684932469547160),(1274,6912925718),(1275,495452589698629654),(1276,1153027619626942609),(1277,954846694020915332),(1278,1153060605781156000),(1279,62127104794641),(1280,8188207207),(1281,30829748465705265861550086),(1282,136905372786913),(1283,1121523316177813670),(1284,963857191877664901),(1285,55531041751060),(1286,56631627014151),(1287,88521356869648),(1288,454893802491289620),(1289,62129319895078),(1290,60480052568102),(1291,1026924081684324520),(1292,1107994922022486151),(1293,9335097462319832473769),(1294,131957435981998),(1295,4095641104608263618604),(1296,6912925734),(1297,8781695141208258961583),(1298,14161469590),(1299,62129320009798),(1300,62129655570480),(1301,1153060605781082164),(1302,8412525992279229759508),(1303,1044962118283944007),(1304,127005875290199),(1305,563012082606833700),(1306,1107986125592780823),(1307,62126970511368),(1308,62126970707985),(1309,1153027619224346784),(1310,74357830281905344559308966),(1311,9076843046387409543207),(1312,127005875388591),(1313,56630687752199),(1314,5132068667752713950691749931401348),(1315,66498779337617297264885796),(1316,103366240837765),(1317,103366240018453),(1318,9445872513900143747260),(1319,56630687973398),(1320,66801010733996155004666020),(1321,9076843046387410083975),(1322,124807187701924),(1323,108307264380953),(1324,124806717800596),(1325,8892371100950437871782),(1326,43985028849681),(1327,1085473625753428145),(1328,77380329122715877623849120),(1329,9076838516396282527879),(1330,83568588398613),(1331,62129789739056),(1332,60480052453414),(1333,136350046027831),(1334,1031423832416747653),(1335,1108016912255041711),(1336,62129319575569),(1337,127005875413142),(1338,12282150951),(1339,9445602261084432236694),(1340,62129655119889),(1341,56631627399206),(1342,56631627538470),(1343,563012082607071317),(1344,9445872497403912102053),(1345,8855121781692070961176),(1346,8855391997672062066729),(1347,1153045212618424479),(1348,136901480063111),(1349,1080947483116970008),(1350,139101174472878),(1351,9076870068535266418886),(1352,490925348289396781),(1353,1153054008711487648),(1354,77380587570812985120686244),(1355,1153060605781254304),(1356,9445872497403912110252),(1357,1135032458745126981),(1358,125355601207437),(1359,136901480063126),(1360,100616656642183),(1361,56630687555609),(1362,1153027620096696465),(1363,1080990366486618164),(1364,1819522976518250549),(1365,76473450434700800018735264),(1366,454896551270432809),(1367,1153060605781082257),(1368,990909030103941189),(1369,4612194980714644938793),(1370,508960090381361177),(1371,131957436063918),(1372,508942496047636512),(1373,3136320334185749331972),(1374,62128917086216),(1375,16106922065),(1376,139100905971776),(1377,15053002578593220976646),(1378,815220258809544789),(1379,1080994217999302821),(1381,8412530547011919970436),(1382,31131979875570177766735876),(1383,609136625549358410579149946928),(1384,77380587534779238151790760),(1385,9076622340864516423721),(1386,3099287203109908037636),(1387,1157561459784024129),(1388,106115355779217),(1389,1787959290313760772),(1390,454889953395154949),(1391,33853465129440271045066768),(1392,130307430326437),(1393,9076766458802244731039),(1394,901211),(1395,990910129817288852),(1396,76473450434699699634307231),(1397,37480832969667857997201452),(1398,108313439215748),(1399,633901773564567414845756317716),(1400,8412584580857035210768),(1401,25993897505195122300600324),(1402,37480722248671019093557292),(1403,26391030702085),(1404,1108003718115508383),(1405,118209782390943),(1406,15089819475306847854613),(1407,7584096288),(1408,53332421550148),(1409,140750441906209),(1410,53332421550112),(1411,12684599388),(1412,77380586962747861326274601),(1413,382823562593116179),(1414,247715573772001300),(1415,25692551701197325070286852),(1416,1107986125593690151),(1417,14646962519995230396420),(1418,869298094659076241),(1419,968361341193601156),(1420,4575211414528975290444),(1421,68726255534157),(1422,122609976574111),(1423,68726255476821),(1424,454910296977645593),(1425,247725470047715335),(1426,130307430326404),(1427,14647097623035846582297),(1428,2361457992901419450412),(1429,16106922016),(1430,68727060865084),(1431,9298185950420471021628),(1432,29319771904421380357472300),(1433,37480832969667857997201457),(1434,26391030824985),(1435,4132530094103991951404),(1436,167679415926828),(1437,33852284393686771224117264),(1438,2029367050631890780169),(1439,55530034888709),(1440,118209782390934),(1441,167681563672652),(1442,14610325770565971460142),(1443,56631425687559),(1444,68726255427661),(1445,382828510462550021),(1446,59380540940324),(1447,106115557138556),(1448,1139516820879220884),(1449,454917440850272261),(1450,562996686625349657),(1451,59380540940356),(1452,391858250309730311),(1453,1139516820879220900),(1454,55531578957860),(1455,77380144848943668064821359),(1456,463901000940683272),(1457,1157557610485874752),(1458,954842292349993041),(1459,139105066926284),(1460,222105040175148),(1461,9445818439364976566417),(1462,1958010),(1463,9445872508951535780027),(1464,9076622342504858198024),(1465,9187302806947115507720),(1466,8412562074958963245224),(1467,77380587633869974691815598),(1468,13221019656),(1469,463901001544548359),(1470,53331481886728),(1471,6510207008),(1472,1121514517600829504),(1473,53332018831392),(1474,14831853600),(1475,1121521665970045012),(1476,1153027619626934417),(1477,16711868500),(1478,9076798001593969721415),(1479,9076798001593969074199),(1480,126447528517671),(1481,846776242526715989),(1482,549493036112338967),(1483,2089231806845254059076751080964100),(1484,56631426162767),(1485,463924644199129120),(1486,14027382852),(1487,563017030878896181),(1488,33853944789819433645621292),(1489,16321605477540953080250372),(1490,6509821969),(1491,6509764625),(1492,12282282007),(1493,8389533799),(1494,563012083211083824),(1495,1139534413736353952),(1496,9335178533710866424028),(1497,9445872513900143747292),(1498,5192923328738372644510174840881296),(1499,1153060605781196960),(1500,9445872482560169476246),(1501,1153054008711528608),(1502,139104395731104),(1503,1040432131183132807),(1504,463924642387099655),(1505,130298906689604),(1506,131404995559591),(1507,508966138030718993),(1508,508960090381033489),(1509,815235655193903236),(1510,12281765975),(1511,8892375604550803300525),(1512,140754200436967),(1513,1062977070912282788),(1514,1153058410315260133),(1515,1121526065091354820),(1516,100615985488004),(1517,9187519006128649724039),(1518,1139547611433148645),(1519,9076834012796655354024),(1520,1121527164602982497),(1521,1153058410315178213),(1522,140754200355045),(1523,8188207183),(1524,1842020078028251140),(1525,3320805789321354485764),(1526,161084493905996),(1527,55531914567716),(1528,37783101318059662709833774),(1529,869298094659068049),(1530,62126970576913),(1531,47834460315673),(1532,9445872506202488479932),(1533,139103321989265),(1534,391858252256043033),(1535,53332153065540),(1536,66498779337639292866560134),(1537,436884899660742676),(1538,454892702778335252),(1539,76473450434700800018350225),(1540,1031427680908943508),(1541,14026326084),(1542,70126147096801536703266948),(1543,53332488495129),(1544,6235715653377287422097),(1545,74357461301979076927676551),(1546,9335137996365948010660),(1547,1044931881915957381),(1548,10805321820),(1549,14832377953),(1550,53332488216601),(1551,77380144848956864553558185),(1552,1040457421158785193),(1553,1139534415481462938),(1554,9335178524913699397813),(1555,62129789337617),(1556,1135039063399170237),(1557,508967236401635369),(1558,77380144848956864486310063),(1559,130299711848496),(1560,9335137994716412084412),(1561,91816133935174),(1562,4501446951832146714645),(1563,1040432131183288470),(1564,959366238378950809),(1565,9076622325464307245076),(1566,1139547611433148647),(1567,70126147164337932551733268),(1568,14647174191377277050886),(1569,9224218816401005338771),(1570,1031424932129874068),(1571,8560320698775009263765),(1572,47832447107094),(1573,131957436039345),(1574,139103322218702),(1575,901253294632539205489865859109),(1576,127005875388582),(1577,405366852517552172),(1578,71335183677961894706446504),(1579,1837521980522930254),(1580,88859848212345678522023942),(1581,1040457421293019305),(1582,563017031214538822),(1583,436893149017874455),(1584,1842018980395655174),(1585,454892702778163205),(1586,1139547607875887264),(1587,563017029805056045),(1588,6509813777),(1589,47834258989081),(1590,16617114660564635238629881849370001412),(1591,563000534513369133),(1592,77379997225459182223335584),(1593,56630687997974),(1594,14832083004),(1595,64383048409795006278344829),(1596,959366238378991749),(1597,130298906689572),(1598,184665178586120209),(1599,88859848212345678522023959),(1600,1153027620096696473),(1601,1139548160517701693),(1602,131957435777167),(1603,59928753053766),(1604,563003285574426644),(1605,9076798001593970114583),(1606,869298093987979417),(1607,1031430430090764457),(1608,77380144848943670346776751),(1609,6235720156976914792583),(1610,1153060608667254963),(1611,1153060607592603709),(1612,7584186415),(1613,12839492372788973043793),(1614,436896998047211552),(1615,563012082606809141),(1616,77380587593332632860598448),(1617,55531511930965),(1618,463893304023654407),(1619,47834460512281),(1620,86863633391633),(1621,22541666271252),(1622,391843406902665236),(1623,121510263562405),(1624,53330877685777),(1625,56630687506451),(1626,16710893592),(1627,56630687752217),(1628,62129319985239),(1629,60480052568151),(1630,8117526740522532208710),(1631,391843405828882440),(1632,9445872508950931742893),(1633,47834258939923),(1634,76472380379407893694447762),(1635,62129185644621),(1636,1157564208629153856),(1637,88255274414892394825711620),(1638,47832447107097),(1639,116551789518869),(1640,247606143699950350403966746630),(1641,5839142991),(1642,47833319546887),(1643,391848903789715476),(1644,105565801316527),(1645,454899300049502253),(1646,1031423832416788613),(1647,37480869804610860333277262),(1648,4612194980716322660393),(1649,3726656680787848798228),(1650,1071983720276615337),(1651,117661570228361),(1652,454892702644117512),(1653,62129319977008),(1654,139625333820366856),(1655,382835107062530056),(1656,623994323909329235074583462020),(1657,463918594066292761),(1658,463901001410486280),(1659,26297236003449925537939460),(1660,71939609680746622754275415),(1661,1062977070778040357),(1662,3210048751038498021398),(1663,47834259185683),(1664,26391030841361),(1665,1121520016099434630),(1666,252558206272996199300352745478),(1667,100616455315609),(1668,135252212621478),(1669,55531914371117),(1670,7932820615056929751176),(1671,3800484172986658979881),(1672,31131795439656287464644612),(1673,4612122914324849532953),(1674,463926292661051433),(1675,238717171281231877),(1676,30225285519868054475153412),(1677,118209782268057),(1678,135802303979684),(1679,2398315446753254703125),(1680,486445391383273513),(1681,47834460618772),(1682,55531176370196),(1683,454911396824915993),(1684,162179173105668),(1685,255045269358156281734655688708),(1686,2398274905009484251140),(1687,62129320009815),(1688,508963388580618281),(1689,7382818903),(1690,7584096348),(1691,382843355748802585),(1692,6912925747),(1693,90712930852889),(1694,126457663250575),(1695,55531042127892),(1696,2089231806845364757556692634509333),(1697,17531453733450004876681220),(1698,815220258809585749),(1699,222852783928994738480156295172),(1700,13745371906055),(1701,8188125263),(1702,454910295635566617),(1703,6107619398),(1704,6912958551),(1705,212942009211234776664934236164),(1706,454899299512557576),(1707,382819713698390024),(1708,2662693),(1709,53331481591816),(1710,454917444944371744),(1711,14942295080455551303696),(1712,62127776325680),(1713,43985028849689),(1714,26391433519112),(1715,143617668984422448746939432964),(1716,68726724976693),(1717,309517654139239919536151314476),(1718,1783487582295244844),(1719,117661570228375),(1720,62129789599789),(1722,391843405828792327),(1723,7121262956101197283358),(1724,508967236401635361),(1725,309519165997571786765207502926),(1726,27112513580),(1727,563017029469773901),(1728,59928551669828),(1729,14831984737),(1730,564555368375268550273353826452),(1731,67627347927078),(1732,7584145446),(1733,4575080794195117850668),(1734,56630687752233),(1735,6913015855),(1736,116561924366473),(1737,508950742452011053),(1738,14647097629632178044934),(1739,391835709247488007),(1740,292763115857453076),(1741,62129655373895),(1742,37936372719621),(1743,563017030409134125),(1744,123616465476733266517180420),(1745,441403896880578610),(1746,8389255239),(1747,68725315878991),(1748,77380587593330983257538729),(1749,67076786634811),(1750,10134151253),(1751,68725651497020),(1752,1085497268072390852),(1753,222105711288361),(1754,76472970819353782246613160),(1755,76473302878739515617616004),(1756,67623992074276),(1757,1031423831544316038),(1758,2056302),(1759,1139540462862303342),(1760,139101174235248),(1761,16321605477540953281576964),(1762,34155106153410185635667988),(1763,6912925781),(1764,2064494),(1765,1139543209829433520),(1766,99515869478966),(1767,103366240927798),(1768,274745968568901640),(1769,100615381196903),(1770,74357498236005667501957255),(1771,13429734148748914294845),(1772,4575080794195117875246),(1773,1139543209829433513),(1774,118478493701241618152095750),(1775,1085491218207908000),(1776,824241197932642312),(1777,224308627095628),(1778,490917101146767368),(1779,508966136890007593),(1780,222105711337516),(1781,1085491218207809695),(1782,74357830277398994273820838),(1783,9335178533710396661980),(1784,16845824150),(1785,106113677393950),(1786,1085493419445690537),(1787,43985162919943),(1788,106113677860894),(1789,1819489987679658030),(1790,824246153117745284),(1791,8264952076524132671509),(1792,79169199546393),(1793,47834259185671),(1794,8855247886883912065045),(1795,98966247743509),(1796,53199193144132843315757192),(1797,132503634845865),(1798,1031427681043259561),(1799,88859848225856477404135430),(1800,7584145499),(1801,10773348932546904498180),(1802,9445872506202152607909),(1803,51132458647620),(1804,1040432131384615062),(1805,126449676361750),(1806,70126147164364328347664516),(1807,1324114368224616454),(1808,46733941866501),(1809,8560320698774942154884),(1810,15435751506),(1811,15435751509),(1812,463918596079673369),(1813,8412534999478484516884),(1814,1040424433863508100),(1816,9113736533434378395812),(1817,100061397295129),(1818,8560081976655522971782),(1819,62129319895062),(1820,722987208486467894123423760388),(1821,127005875314838),(1822,3136216737647807332357),(1823,34156249986663389503799340),(1824,37782363340203724858834988),(1825,3726688205987186515988),(1826,123157516910657),(1827,9187523510829667295329),(1828,106114684551229),(1829,136351656951928),(1830,68727060832341),(1831,16711950360),(1832,837764099362398351),(1833,1157561458710020209),(1834,1153027620096180254),(1835,609138438938087858917432672390),(1836,72846340961463739788607638),(1837,4575080794195117850661),(1838,558481542260047909),(1839,11342110805),(1840,4169450593402942365729),(1841,508960088904769553),(1842,9445854485198653915232),(1843,139101174472756)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696052,get4 s2696052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a2a088c19d12d9 0x123c26d42479b7a 0x149c05281450956 0x2b260ce8c7c92db) (w 0xc6a63ece330149 0x329c7154d738182 0x268a6dec0db08ea 0x16245eb85650a22)) (q (w 0x32b2717c5450b8e 0x11d47158e3381b6 0x136c7178e2b81b6 0xbac0a284ab091e) (w 0x33ec4c94e2f8b2e 0x349c40085450b8e 0x33ee2cb8e2f0fee 0x240411686fb0529))) (q (q (w 0x15b44d482d51c5f 0x1b443b810b194e 0x39a40df8c3e9cd3 0x36f42a28ca7104e) (w 0x30fe67d80db08ea 0x30fe61f85931c55 0xdcc1bc82591a31 0x349c677899300c6)) (q (w 0x30fc3fb810d10fe 0xe641ab8730987f 0x34fc3f54ca78366 0x11d407d8107194e) (w 0x36c036815301b6 0x329c69f8800994f 0x30fc32b859309b6 0x51423a84ab091e)))) (q (q (q (w 0x209261fc0db0d32 0x30fc7198ca79b8e 0x1fdc0868a4e99f7 0x30fc23a8cfb1006) (w 0x2abe0d78aae99f7 0x21cc3f681b31771 0x2fdc23a887701f6 0x514255848f09b6)) (q (w 0x21de34c8cfb187e 0x61a61fca97030d 0x1a6461f85371b6a 0x202a5f1c69917c6) (w 0x164c44f4c3f995a 0x1a645f18c3f0cae 0x319429b86c499f7 0x36f634c80cf030e))) (q (q (w 0x38ae1aa81b30731 0x1fb43f08d310fdd 0x227c5ee8bf71c56 0x136c67d8dbd187e) (w 0x1a640a284ab091e 0x293c4014c3f90ee 0x195c086889f0b26 0x30fc3fa87ff0fee)) (q (w 0x30fe43b869908ea 0x2f8c2c9889f1459 0x1f1a516c6990cae 0x3ec5dc4be396a2) (w 0x204c3ef8a4f0366 0x27ee4fd83189773 0xd5416e8b511356 0x123c5168bf71772))))) (q (q (q (q (w 0x136c34c814508ea 0x123c4b68877187e 0x2940a280df0956 0x2943248c7c814b) (w 0x325c3b040a58f96 0xb4418b40df85ee 0x28e05280a290ef 0x159a052c215001d)) (q (w 0xe6a4b6c5631b6e 0x22f411f4a2d951a 0x6ac0948a769773 0x2fde1438a2294ef) (w 0x3142046c08d0b15 0x31f616e8c3f841a 0x62c0c285191135 0x325e2e583fc9137))) (q (q (w 0x21fa67dc04500f9 0x2a326dbc9931c26 0xb026dec6170be6 0x17341274e1396de) (w 0x199c4bb868f1c57 0xbda719c68b0c6e 0x193420e4e6981b6 0x39ae34a87d8883b)) (q (w 0x18bc3188c551499 0x31562ce86950b8e 0x7c45174e6d97ba 0x39c61d487649cdf) (w 0x39ce34784f51295 0x39ca73ac3a9125d 0x1a5423a8e750b5e 0x39c43e94e738fa6)))) (q (q (q (w 0x3d2738ce73066e 0x1f1a739c5dd03e2 0x25dc1274e719ce2 0x195a73ac6370cce) (w 0x1a54738859d18aa 0x16445e94c558f8a 0x315662a87d897a7 0x55a738c33705e1)) (q (w 0x38fa73bc0670336 0xce431086930bce 0x13dc3b28557067e 0x155e0e4849509fa) (w 0x2e8a71fc7411af9 0x18dc4b34e798082 0x22141784e7b8d0e 0x39fe2028af49cfb))) (q (q (w 0x55a740c05902a9 0x3a160cf8e8380da 0x389423a8d3f11f5 0x39fc6154e2588ea) (w 0x3a1e43988589cff 0x24744c3bd12d9 0x174470a89b49d17 0x99613285689c2b)) (q (w 0x31822abc5571945 0x13dc21683f519aa 0x328e69a849509fa 0x1f443eb85570fa5) (w 0x155e0518e2517ca 0x155c3eb8ca31d0d 0x38922abce2508ea 0x1f142ab84d71c0e)))))) (q (q (q (q (q (w 0x264602e89908aaf 0x38fa712c2a314cd 0x13dc71285e51b32 0x1f44051889109fa) (w 0x328c3e84e258d2e 0x155c34b87d71c4a 0x155e62a87c70f8a 0xd9c1b58c4106c1)) (q (w 0xd9e0e082f086c3 0x8aa1b5c64d016d 0x704384469780ba 0x25c1468e569883) (w 0xac57640978136 0x315616e8c7895db 0x328263cc2dd19b9 0x19344bb4ca18d36))) (q (q (w 0x328e23d8c6a92ef 0x227a04bc289012d 0x16643a5489f8d3e 0x1c8e1e587228e97) (w 0x288261ec6451879 0x10bc2c24cdd83e2 0x1a3c3338e2a9c4b 0x1a40ab4e2b8d16)) (q (w 0xc7a743c19b1caf 0x35ba746c62f0c76 0x339462d874b0872 0x35be12e86068e97) (w 0x1e9a747c1c705e9 0x1b1c2ab4e91833e 0x28e4c580a28aaf 0x28a363c3690fed)))) (q (q (q (w 0x285a051c7d90aae 0x4a46c2455786a2 0x6dc54b4d8585ba 0x28e72f80a29d27) (w 0x1c2a72fc2510e09 0x25ba14cc29f0532 0x1bc051496f870a 0x18c431f83188147)) (q (w 0x15144b88bd29d2b 0x162c31f831e92e3 0x12bc25883c101f6 0x39e42584e978c9a) (w 0x2a6273cc369095e 0x18dc3454a99920e 0x3a6e4bf81569d33 0x3a6a74ec3e50a5d))) (q (q (w 0x35544df4e9f833e 0x1f4426887d89d43 0x3a7c05187cd1d47 0x37e0e480de9d3f) (w 0x1f3274fce9f0f4d 0xb5c17a4ea58146 0xbdc0e787669d4f 0x42c2584ea985b2)) (q (w 0x2114268885a9d57 0xe41014ead90de 0x1be44d2822d1d5f 0xce419f836d0e06) (w 0x23b615181c911da 0x1f344d2c4d10fa1 0x171c4b88c309d63 0x2abc3e14eb38b22))))) (q (q (q (q (w 0x26c434c8eb58f1a 0x3a0c0ca819d1d6f 0x3ae40518eb09d73 0x1f7455787909d63) (w 0x11542978195033a 0x30f426888050ffe 0x28c3fd87f90d32 0x1f643d38e9f1d62)) (q (w 0xe6c15988d49d3f 0xf946a78bea9d63 0x14bc75cc063088a 0x26c275dc157071e) (w 0x3aec0ce81951d6a 0x149c329866e9d6b 0xbcc16d880c8cdf 0x18ec337868d066e))) (q (q (w 0x944326831905a2 0x365c75a8b850e62 0x3ec080815700c2 0x19be3e28e9f02a2) (w 0x201274fcc9d0a5d 0x19bc34e8e8315fe 0x38ba337c7c91d6a 0xeca75dc2f70642)) (q (w 0x3af669a8abd080e 0x3af275fc2d1063d 0x71c0e48be90e72 0x32ac051814b1d76) (w 0x1a746cb87d70f8e 0x19bc75a856d1362 0x84475f466f8f8a 0x193419b8a8d05e6)))) (q (q (q (w 0x3af6108824e9d6b 0x36fc38e82810d79 0x16bc2da83210692 0x19b40e4876105ee) (w 0x19be33787a68ec3 0x36fe2878df10d15 0x36fc75fc3371875 0x36fe3e6864d0fa2)) (q (w 0x7c43e982670635 0xa8c116822b0392 0x99e32687310fae 0xbdc0e3836d0ecd) (w 0x143c34d8267066e 0x2402133cd990fa2 0x37c43464901838e 0x3ec0e488330ba2))) (q (q (w 0x20dc75d8ebf0a1e 0x99c4188cc90e62 0x365c3378dbf0f9a 0x3a6c0a580a30ada) (w 0x32ac3e3864d01f6 0x62a133c7c90f8a 0x3a6e28f8dbf8126 0x24c0c58431015d)) (q (w 0x173c1da85689d77 0x23541088e8c9d7f 0x1f42760c39b0d16 0x3ad4760466f8cde) (w 0x32ac34f850f01f6 0x18fc04b889a9d6b 0x25e7608a8d06d6 0x12ac07d81070fbe))))))) (q (q (q (q (q (q (w 0x32ac34f850f0c9a 0x94c30547df9d6a 0x1f7c3e2489b84b6 0x1f74033878e8fbf) (w 0x6e40ab8151020e 0x19bc3ef818f0366 0x1e9c3e482671d4a 0x214028877e84cf)) (q (w 0x9a40f740858b36 0x18120f7c239182e 0x1a64494466f889e 0x3a964d8852c8fbf) (w 0x253275ac29f1af9 0x2592760c54503c2 0x1a4c2ee80f51112 0x25963268e970c46))) (q (q (w 0x143c3e64e97841a 0x3b1625584de9d87 0xe147544ec78ca6 0x3ad41c54ec986da) (w 0xfd42d9866e9d6b 0xeb446945b395ca 0x2fa337c1cf18c6 0x331c4cd4ecb85ae)) (q (w 0x3b3625889f108f6 0x8345184ecf885a 0x37ea133c2671da3 0x1afc6be8eb50486) (w 0x99e13387c88487 0xbca769c13906d5 0x18fc6284ed585aa 0x22c41e085dd0b1e)))) (q (q (q (w 0x341276bc64d096a 0x23bc1bc83731aea 0xb4c45f8311197e 0x15b43e38d05821a) (w 0x121a76cc267043a 0x39bc4584edb88fa 0x39be086893b1892 0xb4c45f8b3d1a09)) (q (w 0x32b43fa4b3d821a 0x15b476c8cbf167a 0xde476d426784ce 0x2cf60868c490962) (w 0xbda517ca2f1161 0x1f3243ec33f10fa 0x99c3d34ed989a2 0x1c741bc86bc84cf))) (q (q (w 0x12d276dc3210692 0x45c1888edd8086 0x3b8610687c89dbf 0x1a2c3e48cd90a49) (w 0x161c21c83fc8a4b 0x12a411783b50b16 0x18bc31c86670cca 0x385429285950a8a)) (q (w 0x143c3e985450b2a 0x19645b68cf88a4b 0x33e25b6c6370c76 0xd6c2fc826f05c6) (w 0x9b466c83f70832 0x2db434586870f0a 0x33c2a487c9041a 0x17744594cd98a1e))))) (q (q (q (q (w 0x339662d8ce50782 0x99c0678cd90a49 0x3ec51784b48a4b 0x2db434385cd1cb2) (w 0x14942cc8ee10f92 0x301a292c7d10a1e 0xa843c68a2f8362 0x1f4c0e4806d045a)) (q (w 0x301e3e287cb0f86 0x22223b7c1c90edd 0xe2a66ccc950c22 0x7c41778ed7028e) (w 0xa8c036898d045a 0x33e63e287cb0fae 0x3ec76b4e158f92 0xed41fe4ee18422))) (q (q (w 0x172c5b686869dc7 0x146448783fd03e2 0x1f14603806d0a3e 0x1f2c1b787c30fa6) (w 0x38542878eb30f92 0x164121451984ce 0x2db606880d7029a 0x1f3429285190fa1)) (q (w 0x3a5c3e445198146 0x301e2938ec48a4b 0x166474b45198a32 0x42c0a382429c2b) (w 0x1f4a121c0d101ae 0x10b41218ce51d9a 0x3a5e06b87cb0fae 0x22c44f884271689)))) (q (q (q (w 0x14418a4b45896a 0x99c74b87c89d9b 0x3b9602d81549d2f 0x1c1267cccf904cd) (w 0x7041b6836313e2 0x90c1518b6d045a 0x33e440d88270fee 0x2db674b826701ae)) (q (w 0x14645b6869b0fa1 0x2b941b6851496db 0x14562228beb08f6 0x1f2c4d8852f071e) (w 0x1ac42fe80d101ae 0x99c28c8b6d0a4e 0x37cc0838ed68a33 0x2db63e4820d13fa))) (q (q (w 0x266c254844f14ad 0x12c44f8847308f6 0x1f0c6f9809694af 0x10b452b80fb020e) (w 0x1f143e887d71d86 0x2db432680a30956 0x99c06b80cf0f92 0x1adc6ee40978a32)) (q (w 0x9cc5a2810b19f3 0x1b40e4890f045a 0x1f447618eb30fa6 0x17f42b680a30f8a) (w 0x25c5b680d101ae 0x1f2204bc2670a32 0x13d452b4b6d9da2 0x2bfc2168d35028e)))))) (q (q (q (q (q (w 0x35c3e287d7019e 0x301c04b4b6d96da 0x1f4204bc0a30f9a 0x301e28c80970d3e) (w 0x2db20a6c14d07dd 0x1ccc1d94b6d8d3a 0x1acc76784071bbb 0x34d41e581471ac6)) (q (w 0x35c49c8aff08aa 0x2db43e64e9781a2 0x25c13380a3180e 0x3a0204bc7c70a32) (w 0x42c77245198216 0x2d1414088b096db 0x301e4e88096968b 0xc4410e8edd090d))) (q (q (w 0x3a061bc82d3021a 0x31b60e481c118d9 0xb4c19b82f10f8a 0x149c34f8e549d87) (w 0x3a5c5a24e558fa2 0x3b0c72a8edf167a 0xdec1bc83731d02 0x35c169810d0146)) (q (w 0x25c603856d01a2 0x3b7459e409784ce 0x1f1a59ec10d1892 0x166c2924097812e) (w 0x347c1164c07812e 0x39564d280969a3f 0x1f1474bc19f1399 0x14542974ec38f96)))) (q (q (q (w 0x145606b80d11ab6 0x1f2c0a381490486 0x294c00742439d86 0x301c12182669d87) (w 0x27343e242439caa 0x3b5c1088bb7031e 0x2caa76ec7c90d32 0x30f44d28edd028e)) (q (w 0x301c13380970486 0x1f2a121c0a30f9a 0x295a603c3690fbe 0x360c3e2842d021a) (w 0x1f5c60380d7019e 0x90c13380971caa 0x99c2cb8e6e84cf 0x28c3e68243012e))) (q (q (w 0x90e0098abc812f 0xe2a133c3a112e5 0x25c3e34a579b66 0x31b61698c6c812f) (w 0x347a4dec10d1379 0x36ce036819f0546 0x395617881c10e09 0x15a76ec0970f4d)) (q (w 0x11ec258405788b2 0x1acc36780e09dcb 0x18242dd8d6c8d9f 0x266c14a844f0c16) (w 0x1aec08989f09adb 0x33fe23e8cfe8227 0x17425a803f1281 0x11f425849418796))))) (q (q (q (q (w 0x3ba63678dc31dcf 0xa8c57b836f1282 0x3bae05a86ce9283 0x3b74776c4d30fa1) (w 0x34061528d009ddf 0x12c423d89f11ad9 0x3bce1bd87c89de3 0x1f8a77ac69f0731)) (q (w 0x221277bc81b06f6 0x2c8a77cc8bf19fe 0xb4c77c8117822e 0x6dc5de4b238642) (w 0x3bee1b5824e9df3 0x1a3c31d86670b9a 0x33c5584efd8d16 0x3c0606f87651dff))) (q (q (w 0x1cc2781c42713ad 0x3b861ab8a8d1dc2 0x3bbe0518eef0f99 0xdbc5ac8dc3111d) (w 0x1d9431582f70036 0x3bea782caad0392 0x1a2c2e8863b0cce 0x1f0c0948d830d1e)) (q (w 0x3c261698aac9e0f 0x115469a83e31bcd 0x15240e0870b0eee 0x25064a082f687c7) (w 0x2a34342838d1921 0xb4c0fc83108d0b 0x3c360d58bbc9e17 0x25c62e3859112e1)))) (q (q (q (w 0x1e82787c627095d 0x115c3c74f1188ae 0x3bfe77f892e9e27 0x291e2398627148d) (w 0x3a6454c862f1bd9 0x37b61aa842b1982 0x186a528ca510ad1 0x1e7a130c5cd04c2)) (q (w 0x33cc3e24f1588b6 0x1f2432287d50f4e 0xdec3e14f178c92 0x3c6e31584ae9e33) (w 0x3c7618b81f114f9 0x144c1fe84630d09 0x16bc78e8c950a1a 0xe5c5de81c9169a))) (q (q (w 0x1ebc5de81bb0596 0x1f0a0ddc5270f72 0x3c643e281bb127a 0x30f43ea41bb9e2e) (w 0x135473681bb0d0b 0x115c1e483ec8377 0x30f6557878b11f2 0x1b43c6845707d9)) (q (w 0x30f43e28aaf0792 0x13540dd86850f8a 0xb44738868a8377 0x158a342c31f1d1a) (w 0x30f62e388a10942 0x2ecc6d486651dc5 0x3b8c3328bb29b53 0x2f845eb85f10942)))))))) (q (q (q (q (q (q (q (w 0x2b1c34444a18b8e 0x155c16083968d13 0x18c461e4ac786aa 0x2b1c318c59d17ba) (w 0x18ec3444ac78f96 0x144c25182ff060a 0x24ba251c35515a2 0x18e42d784a90742)) (q (w 0x18a463d8bb08d13 0x143c7808aad0c72 0x1a24345492f8392 0x33c497833717f2) (w 0x1f4c344c50f01be 0x32ec4b58936925f 0x1fd42d488131306 0x24bc3e2496b9022))) (q (q (w 0x12a40678aee925f 0x31ee21e861a987b 0x240e2b489030951 0x117c30d85f51519) (w 0x3242736c34f0582 0x32461a78a8d0582 0x7b2738c1f914f9 0xd5416e8b5b068e)) (q (w 0x3c7e07782fe9e2f 0xdec3d488a715d1 0x3c8e2878db49e43 0x18e43b1855f0951) (w 0x2ac439e455f8856 0x1cf6215863906aa 0x93a558ca8d1c55 0x199c50d8e0b185a)))) (q (q (q (w 0x30b62cf85c70c6e 0x19442cc820901e9 0x14fc17483dd0c86 0xefc2a9800b0012) (w 0xbcc06784a90742 0x2ec434585af066e 0x143c1fc8665090a 0x119430d43bf849a)) (q (w 0xb1c1df83fd0b96 0x2ec430681ee877f 0x1eea0f7c50f0cca 0x2e5c74044659976) (w 0x73423280d106e6 0xcdc17982f1039e 0x7bc1fe85cb17f2 0xefc2ee85f30516))) (q (q (w 0x134c16384ab05a6 0xc1c2878ab104e2 0x8ca0e7c7c70fa6 0x81446d8a0919f6) (w 0x924163817f17f6 0x7bc0e787c883df 0x12ac269850f1562 0x1f846bb8ae8839f)) (q (w 0x30b46d442339546 0x7e40868cfc877f 0x6240628176890b 0xf642c7460d8316) (w 0x1fba1ecc5f70426 0x18ec17e465182fe 0x28261aa842b03be 0x2baa616c4d30f75))))) (q (q (q (q (w 0x2ab45a683a51a16 0x24762a081c9123a 0xef267dccc11531 0x27d24b6c96d07ee) (w 0x2bda67eca21061e 0xc8467f86cf1bb2 0x382e169811706f2 0x5143e28a11155a)) (q (w 0x28c33687d51dba 0x38ae67e82d305d6 0x1eac740c1b51779 0x1f746348aa30f22) (w 0x17a448e4f258ff2 0x21cc65d862b08f6 0x3c94793c66d123b 0x113438c4f258bfa))) (q (q (w 0x17a43d586f918be 0x32ec7868c7f08f6 0x1fe41e489f510e6 0x17f47934c5f8a82) (w 0x1e4262fcf2518be 0x3b746348bbd036a 0x3c9640187f90fba 0x1e84740893d0f75)) (q (w 0x1e32793c7ed18d2 0x3cae6348f299d02 0x3a040c78f130a5d 0x3c9c76e8f2b177a) (w 0xbac79287cb05d6 0x3c3476e4f1398be 0x317c3e582eb0faa 0x247442c4c5f9e26)))) (q (q (q (w 0x38ac62f87ff1dde 0x1f4c17585fd0cda 0x18ac66d897898bf 0x27d443985eb141a) (w 0x24741b18a7d1976 0x2ab248ec5fd0cda 0x1f0a715c33705a2 0xe142964f1386de)) (q (w 0x1f240948efd09ea 0x3b740a28f05066e 0x1f1478982eb0faa 0x1f4462f8369123a) (w 0x306c54b491d8fa6 0x7a39ec0ef0e7a 0x1f2a54bc249056e 0x12ac3e384df0e7a))) (q (q (w 0x1cf63e8891d0ca6 0x306e07781a91b09 0x1f243e1878d09be 0x194c255852f08ae) (w 0x1f0c0778d8498bf 0x63c0cf87a70f92 0xda43e3836f18be 0x1f4c3e8891d0e7a)) (q (w 0x24760cc87c28e7b 0x302a62fcaf71dd1 0xe847718c910792 0xd544b889031006) (w 0x18dc31c866506ae 0x36162e38bb3118e 0x45c67f83731cf9 0x18340904e7d85a6)))))) (q (q (q (q (q (w 0x118c218852f031e 0x3ba66488443086a 0x20d45108a3513e9 0x3b8c73e8ee91036) (w 0x32541758c3d12e2 0x199c31c862f0b8e 0x2ecc46383370cca 0x186c4c18c0a946b)) (q (w 0x25c448182c10742 0x231c2e3835506ae 0x2ecc33386390c6e 0x25c4560880c92e3) (w 0x196434985dd146a 0x271a4b8cbb3118e 0x384c30d4a359922 0x293432c86930bba))) (q (q (w 0x7a51ac5c7146a 0x612056c0ad04d6 0x2d7c349426b865a 0x29345b78659049e) (w 0x110c51a87ca96bf 0x1f144b884f50a56 0xa4430d49718e7a 0x28d6297838b0886)) (q (w 0x1e3c3c588970315 0x10d621a843108c6 0x68421a826106b5 0x177451a818f033e) (w 0xeec771836f0d26 0x171c1c082eb187a 0x199433386590c72 0x98646383371766)))) (q (q (q (w 0xbee54a82fb0951 0xc72130c2610f8d 0x1f243e187a7112e 0xda42ee8a35033e) (w 0xbec1dd836f0d26 0x18e432c833704c2 0x171c5d988c70c5e 0xd6c094826a84c3)) (q (w 0x2b473e82c30f92 0x2a5c5af82eb066e 0x1f0c3d3878d0126 0x63c0d087c5138e) (w 0x303c295852d0886 0x13d41c085c713a6 0x2b2135c2610a26 0x241c04d8463056e))) (q (q (w 0x1f1c4e387c30f1a 0x14b40c781990342 0x93a04dc51309ea 0x118c04981e3152e) (w 0x271c3e1878d14a2 0x63c0cc81a10f8e 0x2dbc31b863b0a5a 0x144c135809b149a)) (q (w 0x171c4b8826109ea 0x1f4a049c7d10e7a 0x1f143e383370ede 0x84c1ee409b8b5e) (w 0x2b62d685870b0a 0x1fe45008a8d1006 0x1f4a109c4ab100a 0x2a32130c3371e02))))) (q (q (q (q (w 0x9844068aa7015a 0x196434985dd0426 0x1a1c31786370c72 0x2b0432984ab0136) (w 0x9843e3409b8126 0xfdc3c286390f8a 0x26e049809b1582 0x7e56c8095003d)) (q (w 0x6c5ac817d1745 0x18ac16b888f028e 0x1d940e48aad05ee 0x7c54640959cfa) (w 0x1e4c00fc357069e 0x2b6221881508b6 0x254431801f1e29 0x110c3e583fd015a))) (q (q (w 0xcdc296852b031e 0x143428987c51582 0x7e049809b09ea 0x37a04dc1b51d61) (w 0x26c76e40ad9dfe 0x28044a288610f3e 0x84e345865910c6 0x251476e809b0f25)) (q (w 0x84c0568815154e 0x1a4c31c868f0b5e 0x26e581868b0cb2 0x2b6413837b0fdd) (w 0x7c3e28ad10135 0x177c3eb409b8126 0x14b2109cedd0faa 0x7c04d84f51606)))) (q (q (q (w 0x2b943a0401f8f96 0x1f5c1c58eb50c06 0x26e297838f193a 0x1e9c3e18c1b0f19) (w 0x2543e342618f92 0x1f141b482610fa6 0x26c0cf81990342 0x26e049801f066e)) (q (w 0x1a3c2d784551bcd 0x26c3e287d71b06 0x1f1a00fc093003e 0x33fc367409b9582) (w 0x3b7450087d484c3 0x6d41ce426b8cc2 0x4843d382b38566 0x5e65468179032a))) (q (q (w 0x1f22159c2b30241 0xace54682b314ee 0xbc40a381c71b85 0x18943108b4705e6) (w 0x3b743ea86931162 0xcdc0bc82b30426 0x26c19b8e7d06aa 0x5e60498b2b0f8a)) (q (w 0x84e50086230229 0x21ca0bcc1790f95 0x1f5a159ca010c46 0x382c59142b78126) (w 0x2bfc15b42c39cfa 0x182c148839a886b 0x34d427a868f0b5e 0xff2231c18f08aa))))))) (q (q (q (q (q (q (w 0x1f5a1ecc00f07b2 0x10d40bc809308c6 0x10d60fc8d8882f3 0x1f120bcc1790f95) (w 0xadc19b81791572 0x19b41f1894088c7 0xdb41b483630146 0x118c0cf87c5003e)) (q (w 0x1f1c0bc8337056e 0xc542a587d487c7 0x241c16e812906d6 0xda41f187c30f92) (w 0x5e415b84630332 0x5e4231819f0f4e 0x1f2478387d487c7 0x91c2ef83690f4e))) (q (q (w 0x360c57f819f06de 0x7c0bc83e3056e 0x12b4458401f8fa2 0x4562ef8a27022a) (w 0x26fc0e688d319b5 0x43c089417987c2 0x1a743e5410f93e2 0x2fca089c527003e)) (q (w 0x92c5f9424785c6 0xf8e0388162856f 0x2d436780651c5d 0x33c52384b116b2) (w 0x7240a280a30ec2 0x2bfc04a83211b06 0x1f2408a87d51dc2 0x514051866d0586)))) (q (q (q (w 0x1a3457084a8822b 0x19041828d3509ea 0x1f1c45c8f1f0c76 0x28c3eb81150136) (w 0x149c00f86530d62 0x4563e981130f8a 0x1602161c06117d1 0x2ccc2ac446380c2)) (q (w 0x2fac1d681cb15ba 0x180e08987d68a97 0x28c3368b191a69 0x1af43ab473d8c06) (w 0x142414b829d0cc6 0x179429586090d26 0x28c336873d0892 0x9aa224c6030f8a))) (q (q (w 0x280407d810d1b9a 0x1e9c23d86610962 0x358a135c1150c06 0x1124229852b080e) (w 0x45430187a704d6 0xe462f41158f8a 0x7241d88925045a 0x1e3460d87c884d7)) (q (w 0xa4c13587c70f86 0x1db40d0836306d2 0x1c1c3a089d30a5a 0x454051866d1632) (w 0xec62fe81450f8a 0x1e0c11386ff1d5d 0x26fc2f781c51aaa 0x72c0b5444986d2))))) (q (q (q (q (w 0x15cc31682270176 0xe1404a84490a82 0x12c42578041070e 0x3a8204ac36d06d2) (w 0x14bc05dc87307ca 0xd8c3308ae5012a 0x4541d8847b095e 0x26fa0b5c5fd0f8a)) (q (w 0xec60e286210a82 0x102c5ae84070aa6 0x154c1d885588893 0x112429584050802) (w 0x17f43e2811502d6 0x32f413588b882d7 0xfc40a283c306d2 0x1d6c3ae87730526))) (q (q (w 0x19b429584f50a12 0xfc42fe87c50146 0x3a7c0cc836307e6 0x22ca135c11502d6) (w 0x5ac1358423084a 0x149c00f86530d62 0x1e9a0b5c1150702 0x5ac3e2866d0a96)) (q (w 0xd8c04a426b8bfa 0x14bc29584e70d26 0x2ec25743b188f6 0xec423d852d09ce) (w 0x1f1408a85fd04d6 0x198404a8ae48177 0x9ac23d80bb06c6 0x3a7c2fe87c5022a)))) (q (q (q (w 0x2560b581151d22 0x45404a8e91071d 0x4541c086b102d6 0x1f4c293801f0ca6) (w 0x2ee2ee8618812b 0x45634982810bdd 0x44c595416b8c46 0x9ae15b87308227)) (q (w 0x68a15bc69d0fad 0x3bc435d83750dce 0x28e41f48065095a 0x2c642038cd5157a) (w 0xec622a847b08fa 0x1c0c032829d0455 0x34040d144498d6e 0xc3c1b984490dca))) (q (q (w 0xdfa224c17d19fe 0x1b8c3a887251b56 0x5f40a281a30dca 0x15ac2a285aa88a7) (w 0xe842d781bf0ad2 0x1ac52e860b045a 0x43c6b6454b854a 0x22e40b145ef86ea)) (q (w 0x1b94381832105ee 0x11242f781a31b86 0xa74112805500ca 0x18143058abd0bce) (w 0x63c58c840b080e 0x12c407d84af0796 0x1154295842d0762 0x89633680a3028a)))))) (q (q (q (q (q (w 0x2b94140844908a5 0xf2c2a582250cc2 0xacc1d884af0962 0xadc22a852b085a) (w 0x152432980a30cda 0x1f140a28113012a 0x1f2c293801f0d3a 0x44c2938ec68227)) (q (w 0x8960df8bd28227 0x189c15bcc7f0969 0xe2a1d8c8730792 0x1f144df829b1ba2) (w 0x139c257887307ca 0x19b422284ed08f6 0x44c296838f0146 0x7c3298e530a5e))) (q (q (w 0x112608983810a4e 0x5c23e805d0d65 0x2ffc3ab84af07da 0x114e58c85090786) (w 0xeec05980a512c9 0xda42b18e790f92 0x2d142c88545095a 0x194052c3c90faa)) (q (w 0x114c20383e907de 0x664051866d0a56 0x1f140898449033e 0x8b2229c0950b8e) (w 0xf241f287d5044a 0xda45a38118844b 0x12d4313847d02d6 0xd8c1498225095e)))) (q (q (q (w 0x1d0438d86d70f02 0x6642298445089a 0x1f140898449033e 0x8b2112c0950b8e) (w 0x26fc03283870386 0xfcc0cc819f014a 0x171c23d8873095e 0x112404a82250cc2)) (q (w 0x194c35887c50226 0x44c1c08527003e 0x149c00f86531ca6 0xe7204ac1130702) (w 0x107c3e140a5831e 0x44e04a869d06f6 0x3b6a112c44d07e9 0x107e45f88ef039a))) (q (q (w 0x107c36783ad0485 0x28c33687d70fa6 0x44c67f8381028a 0x13c3e382d31dbe) (w 0x2182121c0950a4e 0x3ca220fc8231c2a 0x1a74052852f08ae 0x27f2224c095058e)) (q (w 0x3b443ea4453831e 0x2543eb82b30f92 0x2744121c2430892 0x1be43ac8c9a8893) (w 0x12b643983b108f6 0x206c70a8bcd1069 0x107c0bc84ae8bdf 0x13b4256847b0cc2))))) (q (q (q (q (w 0x3a7c297852d071e 0x266a0bcc5fd043a 0x188c23d86fb1a96 0x370a301c8730762) (w 0xb640e6862916a6 0x12bc4df804119b6 0xb6623d86610962 0x10408c80b51d91)) (q (w 0x1dec0b584b1095e 0xb6438d87190dae 0xdc5d142d98332 0x12d41f683ad08fa) (w 0x11141e18bff19a6 0x874301841f05b2 0x5e60bc81990bfa 0x2d742a981cd166d))) (q (q (w 0x101c1f483c9083e 0xfc4226852b0816 0x17f40a285ef02f2 0x1f8470a87ec82f3) (w 0x1e544628c1085b3 0xfc470a8f1087e3 0xdbc07d82d91822 0x22e4276847b0962)) (q (w 0x14b41c784570c06 0x107e10e8e9f0a5e 0x30441f88e150f41 0x225c0088b4487e3) (w 0x17f416c83f101f6 0x1bf4360811885b3 0xec425a803f08fa 0xb641e48a2110e6)))) (q (q (q (w 0x107c0cc81a11172 0x28c33681790bde 0x90c0a28095043a 0x304208ccb2b0892) (w 0x6643e541798252 0x1b3a16cc1190486 0x5e43e141a5834a 0x6840bcc7c90f1a)) (q (w 0x23443e443f1812a 0xfc407680e7001e 0x25416c84490f96 0x307a073c1190486) (w 0x44c4e840ed8d3a 0x22fc12c8eda8227 0x1f5c0d2811991de 0x33fc0a280a30cda))) (q (q (w 0x44e1698edf0226 0x26c0d2cc090f8d 0x39c05181131172 0x204a089c369012a) (w 0x114a121c80b0e96 0x24fc30c42d98d3a 0x2b944df85dd067e 0x90c58c84e70bde)) (q (w 0x110c22284ad01da 0x19b4297852d071e 0x167c10e80a30956 0x3e62fe80f90b8e) (w 0x44c07c82d90bdd 0x1f52121c09501ce 0x1f242928d0719ba 0x3e4121891d0b3e))))))))) (q (q (q (q (q (q (q (q (w 0x1f5c08980e7012a 0xacc67287d481f3 0x44c07380f90f92 0x5c1d940e7812a) (w 0x1b0a07cc3ed07d2 0x2df2089c0d701a2 0x1be465f87190036 0xf0c243820100c6)) (q (w 0x1e9a100c0430792 0x11ec100424381ce 0x33fc25a84b104f2 0x43404a821d1892) (w 0x87430142018486 0xb661c78201012a 0x250a1f8c38f0c05 0x1a7455888db1d72))) (q (q (w 0x8044128095106a 0x14b427a852f071e 0xb640738edd0486 0x107c57f8868883f) (w 0x107e0738edd05b2 0x12d4009803b19ed 0x11260aa81510962 0x55a229c5810d7d)) (q (w 0xe3c2978eb90a2a 0x107c16c88130cfe 0x107e0738edd0486 0x1f8a256c3551bb5) (w 0x30e07d81070186 0x203a100c2010f91 0xbac051844901f6 0x107c10082d90486)))) (q (q (q (w 0x63c6e042d9812a 0x90c16c819f0f96 0x3b743ea82010426 0x2a8446740e781ce) (w 0x39c56088d70f86 0xb640cf81950402 0x158a04ac0950486 0x11b4073c413081e)) (q (w 0x90e1bd87ae8403 0x10cc6d4851308dd 0x1a740768e810c2e 0x1eb2076c5c7058e) (w 0x134c3d587b90d12 0x3c8c3d842d99992 0x332404982d909a6 0x24bc4b54413812a))) (q (q (w 0x24c2878ab1056a 0x104c32980951992 0x20cc344880c883f 0x3324049841f0ff2) (w 0x17d45b3441f812a 0xad465085390c3a 0xd5421582b50736 0x33cc41a44498a1e)) (q (w 0x33ec22487f91036 0x24c2878413083e 0x1ee2049c0951992 0x104e34d87ab0d12) (w 0x24a237c0951c89 0x104c3d640939316 0x7c2378cc88827 0x16a4049401f812a))))) (q (q (q (q (w 0x134c00f40938ca6 0x30b46c687aa88df 0x1fe2237c01f08de 0x33cc3f644e79b0a) (w 0x20d4785880c8a27 0x240c5748ee28a2b 0x144c28a83570366 0xdec237810d09ce)) (q (w 0x18e4332863717f2 0x24c28785c71762 0x240a237c01f0d36 0xd5c289ce6d1dc6) (w 0x2fe4237881b0a2b 0x18e433286370d36 0x143c04985c71762 0x33cc3d8446f803e))) (q (q (w 0x134c3fc881b106a 0x1a6c5fc846f06aa 0x11be00f80930b8e 0x134c61e82670f5d) (w 0x1fdc412880b0792 0x2ec431c869b06d2 0x7c28780930b8e 0xf244b9452588de)) (q (w 0x1fdc41287af0bdf 0x134c17d83a106d2 0x2ec431c846f0a4a 0x7c287869b17f2) (w 0x1f4200fc0930b8e 0x71c5d14093812a 0x189c23e8b4705e2 0x11be43989f50c56)))) (q (q (q (w 0x11741d982a11a2d 0x1c644cd874d0e6a 0x14961f583ed0802 0x18dc31c86650a25) (w 0x171c6188def06ae 0x143c04a82d90f62 0x1a6c28a42d98d36 0x18e431b8c310b8e)) (q (w 0x144e2878def0cca 0xf240368b791879 0x37bc31c8513101a 0x134c16c87c5083e) (w 0xb66049869b0a1e 0x1a6c6608f170f95 0x24c00f82d90a1e 0x99e1e482668a2b))) (q (q (w 0xd5431c87b105f6 0x171c6188def09ce 0x143c16c84d30a2a 0x107a16cc0930d36) (w 0x24c16c88350a26 0x107c1aa8396883f 0xb6441a8ab1056a 0xb66049869b0a1e)) (q (w 0x189c23d8b990a49 0xf24036893710e6 0x17f404a80a30d12 0xd8c566441f8d36) (w 0x35544b984e7875a 0x20440368cb314f6 0x104c3e2841f1306 0x104e04982d909a6)))))) (q (q (q (q (q (w 0x1a6c409868910c1 0x104e04987c50826 0x2ba403481b10f21 0x30f41d08ee307d6) (w 0x1eac3fa87dd0792 0x199431c869b1006 0x23e220fc50f1bde 0x11bc3dd45138362)) (q (w 0xdbc61883370f5a 0x994481446f8a1e 0x99e13387d484cb 0xdbc20f846f04ca) (w 0x30c46f786370c72 0xc1c26984130b8e 0xb64049850f003e 0x24c26987a684cb))) (q (q (w 0x29f46aa84e68827 0x1b465985ef0fa6 0xb643e284130faa 0x17d4141861a883f) (w 0x1f745ec8cfb1d1a 0x2ba428983ea88df 0x99c3dd87a90792 0xeec771845f08de)) (q (w 0x199417d836f0742 0x171c6188def0c72 0xb6413284d3083e 0x24c34d850f003e) (w 0x9961598804803f 0x99e3ea82b30fad 0xacc3de401f803e 0x20d4159883685b3)))) (q (q (q (w 0x107e5f4873885f7 0x1f2a237c3a11529 0x3c840e744e78d3e 0x194c25581ef0f5e) (w 0x144e2878ab1012a 0x144a28ac2430f51 0x1ec404a8cc9095a 0x144e049801f09a6)) (q (w 0x1192292c4d30125 0x14943dc87bd0bbe 0x37cc29e44658a26 0x17d422f828f087e) (w 0xc4455881cf03e2 0x194c169810d06f6 0xbac163850f012a 0x73c0f78232887f))) (q (q (w 0x25432984ab1562 0x10fc175850f028a 0xdec6f587c2839f 0x7bc4054233803e) (w 0x5142558233095a 0x7c23281cf1562 0x25466480930a1e 0x34bc3eb41cf8f96)) (q (w 0x7bc159886283df 0xf2415b41cf839e 0x283469441ef8a82 0x7be65989f503de) (w 0x7bc119c063167d 0x73c1b4821d0792 0x73e3e9801f0826 0x7be08583d10969))))) (q (q (q (q (w 0x34aa15bc47d1985 0x27da21fc3c91966 0x37ba1e8c10b07a2 0x15ea1dfc50f077e) (w 0x177c232c9f7061e 0x3b62cf80ec895b 0x25407682b310b5 0x7c04a88310f6e)) (q (w 0x33241df40ed839e 0x20dc39680ac8a27 0x73c28983c9095a 0x2b61838095003e) (w 0x1ef42ef83c908c9 0x73c0768513015a 0x1eba056c095003e 0x2b426987bd0426))) (q (q (w 0x7c0e780ed0a26 0x1a6c1df40ad812a 0x1c642dd8a2881db 0x7fc4bc86f9053e) (w 0x10b44fb857b007e 0xd8c2ef8ae50792 0x1ef41b4829f86da 0x2b404980ed0a4a)) (q (w 0x2b60e7801f043a 0xfb21dfc651106d 0x1c6435b844f00c6 0x15ec13c81ff0df2) (w 0x177c21683d115ca 0x32cc5518cb7077e 0x24c076821d0792 0x2b600f81cf015a)))) (q (q (q (w 0x8741b4829f0fad 0x7c0e7809301da 0x2b63ea801f815a 0x163c220843d0311) (w 0xb7c188817703e2 0x18d4168863f05c2 0x25477780ac81db 0x1f2c34d84488313)) (q (w 0x24c287869b19f6 0x157c3e541cf8312 0x143c34d8cc1039e 0xda40e7c1890126) (w 0x1874478853c853f 0x241ee845f086e 0x2ec41378337164a 0x39d44bb8e3301ea))) (q (q (w 0x193434d850f0956 0xa3a137c2110be6 0x8443e1836b0306 0x3ec4e6418386de) (w 0x14f2147c18f063e 0x184c3e2828f0306 0x193434d8bb10c22 0x1f120c1c2110be6)) (q (w 0x12a41e083a112e6 0x60c31b86390b1e 0x17cc108841304de 0x2b43268cc119f6) (w 0x73c14f87c905ba 0x624049850f0d36 0x1e9c4bf8cbe8307 0x60c0678525039f))))))) (q (q (q (q (q (q (w 0x1f745ec836a8307 0xa3e16e8a4084df 0x1a6c0c187c919f6 0x24c0c4850f015a) (w 0x175c20b84a88307 0x309434782690c72 0x143c34f83550ec6 0x2a0454c429f8f96)) (q (w 0x143c6da87ca877f 0xda4224c0930312 0xefe48383be88cb 0xdac1b180fb1de1) (w 0xa8c216890715ba 0x1f2416e87d30fae 0x1b44a4822c895b 0x12b418281bf0a27))) (q (q (w 0x2b423284130f8a 0x119622481830312 0x1bf42d9827d0405 0x2b744c686bf0d86) (w 0x1f4c3eb82a3085a 0x365c03681530202 0x33c3d387c5195a 0x15b40c1844908ca)) (q (w 0x229a0c1c525015a 0x1ec463e88c30486 0x24c05680950a4a 0x33ea04ac1830312) (w 0x12403e4203849a 0x2ee46f681b9182e 0x8bc3e588c3058e 0x166434d8cc10406)))) (q (q (q (w 0x624049850f015a 0xa7c04a81450306 0x2cf2101c0930312 0x90e086815300c6) (w 0x309414fc66702e9 0x24c287869f06aa 0x3b5a224c1830312 0x90c107881b0186)) (q (w 0x3a40788449001e 0x15b404a8203019e 0x60c10e8189015a 0x3422061c369012b) (w 0x8bc3e482038c9a 0x30c6e7835906a2 0x30e0c18189015a 0x3862121c56d0485))) (q (q (w 0x233c3e487c30272 0x30c0678cd70486 0x8740c480ad0826 0x158204ac0950306) (w 0x6242878ac109ce 0x93a061c0950126 0x19942e785d107b2 0x3094347862f0cce)) (q (w 0x139c3e5854506aa 0x143c06180e901e2 0x2b404a80930312 0x1f220c1c3690187) (w 0x241c0c180ad051e 0xb7413742438312 0x1ea2137c7f706de 0x298c007428f9da6))))) (q (q (q (q (w 0x1f743338bd9139e 0xdbc32682dd049e 0x2542a287f704de 0xdbc147426f815a) (w 0x1be435b80b3001e 0x1ebc2b682711d5e 0x16bc2ae8ace851f 0xa3c12786670d1a)) (q (w 0x89c032805d03e2 0xa8c32682dd045a 0x2b42a287bd0f5e 0x9bc0df850f1862) (w 0x62404a81e303ce 0x78c0f3826f0a26 0x90c6188305037e 0x624269850f0306))) (q (q (w 0x60e04a80930186 0x60c06784d3039d 0xb7418d40938126 0x233c3e482150c9a) (w 0x1f14036815301f6 0x60c06780930826 0x8ea049c0ad0312 0x93c5298889050e)) (q (w 0xb8416f800f045e 0x31144c541838c6a 0x25404981890186 0x262c3268642839f) (w 0x77c0c185650d06 0x60e2a285951436 0x127c0c18e0d1315 0x16546108ec1039e)))) (q (q (q (w 0x2b404a80930312 0x1a7441c40938186 0x24c3ec40958d2a 0x21ba061c4d5015b) (w 0x60e04a886b0566 0x2540c1869905f5 0x60e1328802812b 0x60a0c4c1bb0f95)) (q (w 0x1ffc40387f90376 0x1ef20e7c093012a 0x1edc3d882b30376 0x1f540498cf30f7e) (w 0x24c04a80c3039e 0x1eb467987f4839f 0x73e06181cf1026 0x169c44082b3104d))) (q (q (w 0x24c04a80ad0312 0x251a0c4c7d1039e 0x216441a81bb0b4e 0x24c04a818910d6) (w 0xda40c4c7c7039e 0x1eac0cf83f08377 0x353c4cd41cf9006 0x14bc35d8445089a)) (q (w 0x29f406880d703f6 0x67c1e488231d0a 0x3ec5c286848487 0x7c40e4819f02aa) (w 0x19243e9806d14fa 0x1f543d380ad0486 0x34bc75641cf839e 0x6240e787d08487)))))) (q (q (q (q (q (w 0xb620e7c1bb0186 0x39aa132c7bf0d2a 0x35546be426f8126 0x3a1406880d70d7e) (w 0x218c0368a7d03f6 0x99413781831272 0x30c0c480930792 0x36cc476426f839e)) (q (w 0x200c3dd869510d2 0x24c137886b10c2 0x73c0dd80c30312 0x217434a82428187) (w 0x73c061885910ae 0x30e3e380930146 0x62604984d1100d 0x134434d868910c9))) (q (q (w 0x21ba0c4c0930312 0x30a0ddc8651a5e 0x24c0dd41898312 0x626061818909a2) (w 0x24c0c484d110d5 0x134440b41898186 0x30e04980c30312 0x2b40c4c4d50f4d)) (q (w 0x73e3248f1c8377 0x200449d87f705ba 0x12143e442438792 0x2dcc143c3c904df) (w 0x1f4403680c3033e 0x2b456381bb0486 0x9bc0c140c38186 0x169c05688810312)))) (q (q (q (w 0x39ac061c3c90186 0x2b5c04a41838126 0x6ee0c180930186 0x135413289c90fa1) (w 0x30c04a81830376 0x2b204ac7d50126 0x25604a80c389a2 0x1f220c1ce970f4d)) (q (w 0x60e0c187a7021a 0x3b720ddc1a10f19 0xcdc1c5424389aa 0x844467890884cb) (w 0x191416e8a89062e 0x60c363426f9dba 0x1f4426a809504de 0x26ec0564183815a))) (q (q (w 0x128c3e5426f8306 0x25413781831dba 0x90a137c0ad09aa 0x60c1378695158e) (w 0x2b42688095015a 0x60e0e48bee812b 0x2a3a121c0f114d9 0x11cc261426f8be2)) (q (w 0xb6647b8498851f 0x1aea1ecc6950941 0x7cc6b343f181ae 0x11267878b988827) (w 0x17c42608a1907b9 0x11962c3858b0636 0x34406b84131625 0x297c543448585a6))))) (q (q (q (q (w 0x24c3e6449f8732 0x1f3a251c0a30943 0x24c41744ad8146 0x2e3c1f644e7905a) (w 0xb4c6a9451382aa 0x55c179803700c6 0x13143e6452582a2 0x5c4196868a8abf)) (q (w 0x2dc12741718cca 0xcb64d98156816f 0xf7c05b83570d15 0x3140b780c90986) (w 0xfec0d98171001a 0x19943278c230a16 0x158634f85170912 0x17342d3c3570d1d))) (q (q (w 0x130c1ef80b70b67 0x34062816f0192 0xfe41fd847102e2 0x308c5fd84890c9e) (w 0x1a7c28b850b0a7a 0x24456c8a2c801b 0x221c66c88e6816f 0xf7c05b8471013a)) (q (w 0x4f40c584c3009a 0x193c1fc83fb02da 0x14f4611800d0912 0x158428b850b0d3e) (w 0x3b643ec400d8f9e 0x34251800d0146 0x3bbc1098842801b 0x1f32026c0a30126)))) (q (q (q (w 0x304522409d8186 0x258418b83150c5e 0x78c1cb8e13059e 0xb416e83550d3e) (w 0xb65fd8b5116b6 0x1f3405bc4c50f9d 0x146c555409d813a 0x243c139822c8187)) (q (w 0xc62062c1c900da 0xb7466280c9826e 0xb94064416d8c9e 0x236c54640c98c9e) (w 0x5bc29b868a82df 0x1a7c4fe88ad0c76 0x5c6171817482df 0x5cc1cb83351179))) (q (q (w 0x1a7c0b8800d02fe 0x5c6064869f053e 0x53c03482f30f25 0x5ce1d48b56829f) (w 0x81418b82d1029d 0x3ec0b88337151a 0x63c0b6818702de 0x123c34f89fd17f6)) (q (w 0x186a0a7c64f013a 0x53c3d3416d8872 0x53e04e80a30f9e 0x1f620b7c4ad0139) (w 0x53c44f41718996 0x263c671897482eb 0x5fe3e287d3030e 0x381c3d58ce30f71)))))))) (q (q (q (q (q (q (q (w 0x2740ba817f0f5a 0x1eb20bac4f5029e 0x5fe3d587b901be 0x36d470380df0f8d) (w 0x1a7c0a7809d02ea 0x16bc48f40df8fa6 0x34dc19b868f0936 0x1fd440083a9053f)) (q (w 0x1a7c703817f01be 0x53c0ba8db5013a 0x544654878c81bf 0x3af42c741759132) (w 0x4f40ba417f8a8a 0xcc60684c301f6 0x239417b83a1037e 0x5fc2d58e7b0b5e))) (q (q (w 0xcdc1a783570112 0x10cc21780810732 0x30c29e844308c2 0x20c265864f0d3e) (w 0x37c0168e07091e 0x146c1fb809d029e 0x2a2c464403382de 0x30c2040c7bd1506)) (q (w 0x1eec04085c71922 0x14e4196869f0f56 0x152a040c1b9031e 0x1eac3c587bd1516) (w 0x6e40408eb3065a 0x5bc2658033031e 0x53c06f802d1c0e 0x6fc2374033813a)))) (q (q (q (w 0x1a3c19b82f711ca 0xcc70383fd0b9e 0x37c016800d0d3e 0xb43e3809d029e) (w 0x1f1a006c14f01be 0xce0a780df005a 0xb8c0c88ad90f19 0x7c401f831f15e6)) (q (w 0xc1c0ab81530456 0xcdc1cd806d0522 0x1264315847905e6 0x32aa040c95d038e) (w 0x1f14040808381f6 0x13d40b7864f0d3e 0x37c016800d1c0e 0xcc04e80a3029e))) (q (q (w 0x63c0dc832c801b 0xb470387a7001a 0x3604e814f01be 0xb64288a790f35) (w 0x13442240338146 0x135c2938847107a 0x18bc530404d801a 0xcc2d78c950d0e)) (q (w 0xe741aa8291009a 0x2fec2668bb50732 0x6dc34f8ef913fa 0xce00684d3001a) (w 0x28dc1d4854b1099 0x21443cd845900d6 0x3be426b80a30ffa 0x6dc34f89fd17f6))))) (q (q (q (q (w 0x1a7c749404d801a 0x29c44214081801a 0x1fec54287991dde 0x20f2044c0a3108a) (w 0x2fec0408089009a 0x143c77c869f13fa 0x149c00681b70066 0x542006c00d099a)) (q (w 0xe2a019c1550026 0x310a026c29b0686 0xb3a040c667069e 0xd9a044c24b049a) (w 0x29644a640c3868a 0x2e5425840df83ce 0x2fc438284e50e92 0x28041b985e50502))) (q (q (w 0x53e2dc865b115e 0x15e20b7c4f907e9 0x28340aa80390076 0xb9409b80cc82eb) (w 0x28c40e40cd8916 0x1bc4174335903e 0xd3e22c854a8687 0xd9e38587770b89)) (q (w 0x159a0acc1590639 0x924398446f8b26 0x50e060814288e3 0x18f2285c02511fd) (w 0x20fa207c3f7081e 0xbc228bc0a30126 0x267445b45398682 0x60c3138d3e8ac3)))) (q (q (q (w 0x16ee2e38bd28307 0x13ba2e2c4071c2d 0x173c2b445f38816 0x180e06a8d948ad3) (w 0x7f60fe83cd0af5 0x184606a84790931 0x1262309c42f07bd 0x2ce4153463d9302)) (q (w 0x19fe06d81828ca3 0x3aaa342c5af1255 0x34428286bf08f6 0x1a263ae80d701b6) (w 0x1a2e27a88e30aa5 0x1afa363c64f15c5 0x17e2367c0d301b2 0x1bf62c585850516))) (q (q (w 0x2bfa392c06d19dd 0x233c254472d832a 0xbbc2a6473d89ea 0x15361d48d3f0ab2) (w 0x29b2259c6230965 0x1794457474b85ba 0x1d6e32788768eb3 0x125a3b0c0d10d6d)) (q (w 0x16c21f476f9156 0x1404298443f80c6 0xf541374773889a 0x1e163518bd484df) (w 0x9242fc47918c92 0x1e6e0368b608f27 0x1e7e02d803f02a9 0xe2a1f8c0d107e1)))))) (q (q (q (q (q (w 0x26da3d6c25d04ae 0xcf420947f580b6 0x30c06880d70fef 0xb4c18888bf1226) (w 0x201620083b29007 0x11ba403c44719bd 0x1484771446f8a8a 0x20361aa8c289017)) (q (w 0x203e12a825305ed 0x4346668a3f0969 0x11c450e841c9023 0x31d429e441d8982) (w 0x2fc428286729027 0x159c20c850a902b 0xfba285c1e10aca 0xb2c1ce481780c6))) (q (q (w 0xdcc1bc8b288597 0x219622a8604873b 0x182a435c64915f1 0x277c2784877853a) (w 0xad45468e1289e3 0x9be325826e856b 0x221e09e864f0985 0x225e031805b0d75)) (q (w 0x226618886f91c3d 0x3e21cec3690739 0x2d1c5bd48b38e6a 0xad634e82b4916f) (w 0x130a462c1950a5d 0x1cc2464c6410626 0x164413742bf857e 0x1a4c21383e884df)))) (q (q (q (w 0xec1e948d1888a 0x14aa469c3e907de 0x137445748db888a 0x196c44a83210ce6) (w 0x544688aba89bb 0x13760cf84dc91c7 0x193c17281370635 0x156612c85588637)) (q (w 0x223226ec4dd0a59 0x5d44aa488d833a 0x286a13bc54104ee 0xef2476c5450b2a) (w 0x34fa015c02b0836 0x106e1d485b1123e 0x11223b0c0d70ec1 0x8448b44238846))) (q (q (w 0x860ee820d0b36 0x160406b8015117d 0x16064d981528893 0x31fa478c13d186d) (w 0x23de25a84af0c4e 0x23fe07e81031a59 0x40e07e81030d75 0x240e2a281e31c45)) (q (w 0x29ca063c0c714e5 0x190c19788d70182 0xb742a2864d018e 0xc0c0748902818f) (w 0x93c0f1856504da 0x2c16e85450422 0xb746b94903818e 0xc0a484c64d1206))))) (q (q (q (q (w 0x9b60f1856504da 0x24241368a6f049d 0x193406389030b0e 0x29b2063c2dd0a8a) (w 0x9b2481c1e7130e 0xb742a281e3130e 0x85450c877884db 0x3c16e85450c9a)) (q (w 0xb742a28903018e 0xf74028831e9207 0x17c432682dd0b06 0x242610a8dba8b07) (w 0x242448fc94d001d 0x160c2c58909842a 0x19344818545018e 0x3c0f3891e8b07))) (q (q (w 0x15144848586923f 0x24263268903018e 0x1de4028836b1439 0xb742a2891f042a) (w 0x160c4848903018e 0x31c48f436b9212 0xf6c6ea45838a8a 0x17c42ec43db8c9a)) (q (w 0xc0c2b283fd06a2 0x3c01789190772 0x36ec2b347798a8a 0x9b412786690ef2) (w 0x19342c585850422 0xf6c2c180c705ba 0x17623bcc54506d6 0x190c1088a3d0d06)))) (q (q (q (w 0xff43348489049e 0x15944c383b90606 0x9b400781e70ace 0x160c06382dd0c9a) (w 0x1de41ea854507b6 0x16443eb40c786d6 0x1224496426d818e 0xff41dc856886d7)) (q (w 0xc6c007456983ce 0x31c2bf82028b07 0x15fe03787ce8407 0x2cd43da46838fb2) (w 0x239a3bcc06f0ffa 0xc0a481c13f042a 0x3bea484c1e306b2 0x29bc0bf491f85ba))) (q (q (w 0x26b41a6899d02ff 0x80c16e864d11ae 0xcbc0bf824e925b 0x80c16e88cd135a) (w 0x151432689cf01d2 0x19ac1fd85f8925f 0x31c2c987d8927f 0x174e0f185d29283)) (q (w 0x34224a1c1930f85 0x2efa4a2c64d042a 0x3c43a54955825a 0x1d2e4978945001e) (w 0xd344ce835302fd 0x29cc060800f068e 0xb74326892d128a 0x240c007417f8406))))))) (w 0x122c27880cc925b 0x1bc16e864d0f9e 0xcd8a8a 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(6,139103321989303),(15,9335088446317437706327),(16,9187518980838741319813),(20,98967322140813),(21,14228693133),(22,8855401004872927723568),(25,17593863946245),(30,8412530502476195242009),(38,562985690569449504),(39,8265100717857529208985),(41,126457663250599),(43,62127104729095),(55,8120885333),(64,9334921798841399500947),(65,83015879565332),(66,75264155684703895750516887),(68,1080966726785761424),(70,74357793388417197140197542),(73,139102516093015),(74,1139536064345866327),(75,9335092931777203462169),(76,8191286701821508395143),(77,139100905013300),(78,16980385876),(80,37782953708079925550268453),(81,16979255381),(82,140750441807905),(83,9187550532977523703905),(86,139104865656919),(91,15101239382),(92,1751951388109856789),(93,8892393620597372223599),(97,562979093835259945),(98,454892702577008665),(99,1044962122512392373),(100,14429905043),(101,14161494171),(102,5111739217636126289023114947797077),(111,8560320691626036068485),(115,1044961022799651021),(118,38385880456150066664995794306518671382),(122,1071984270166769830),(124,11953940565911384195142),(129,1787946096174227460),(135,218258896838660),(136,436871705521209361),(137,1842001386330562566),(138,1648384541343924302),(139,391843407506776071),(140,558481541857452052),(144,86871083065377),(161,7895918115861831000198),(166,360325355799781397),(167,37783101318065161274843191),(172,1107986125795106969),(173,53332421533776),(176,7583981647),(180,63475505413779753958277267),(181,1648379043114541134),(182,77380144848943670346965168),(183,15053106167432971141196),(184,15101255800),(185,59380540940373),(186,3800484196624749502471),(188,6235688629024300711952),(191,1040457420957474997),(192,62870636590030026458628232),(193,454910295165706260),(195,98961750958101),(196,16711852056),(203,60478978252825),(210,1031427680103465012),(221,79171347292193),(231,9187302805302613418071),(232,88255311515560969450618884),(245,255033179546521786635035754500),(247,56630687506439),(254,60480052191239),(256,72544109497576526230200526),(257,1040457421360128181),(265,100612898086999),(267,609136625549358428175966994566),(271,508966138433806377),(272,360325356336767013),(274,1837521980321570894),(279,1040433780048076967),(280,382838957635182617),(281,55530035027973),(282,123709689569425),(289,1031441424804364421),(291,7121289989799160307857),(304,26297235877333742808776708),(306,103908211294240),(307,16108011607),(309,69822587372734632657338513),(310,1040457420286369904),(311,1085494519158989007),(315,2089338270595290063989420543066116),(317,5963337929943838180897872756670470),(319,475422778704764485921533329460),(323,819711762869067801),(327,9076798001593164415059),(329,1819489987478298665),(330,1783487578738401321),(332,1842034374364053553),(335,5192923322689352734900444503154708),(340,2271751207637107473953484406128649),(345,7584145495),(346,1139543212245393585),(347,5838675987),(351,69822587372734632724447377),(352,132504104681649),(353,15089828488003660734473),(357,1153054008711315601),(358,8855301943827497287845),(364,414377898989232148),(365,292758166242902020),(380,4612194984565687418948),(381,1080990367291727936),(389,563003285574426679),(394,12282282134),(397,118209782268051),(398,135252212621462),(401,33853944789827131569438764),(402,1139511323186806948),(404,68725651243067),(405,3320796782121629925382),(406,756683904383131668),(408,100067639189659),(410,1139528367697477686),(413,68727060865116),(417,963875881494421568),(419,103366241173637),(421,4575067281746565644332),(423,74962256284679070644772881),(432,3763428549204400922630),(435,37480722248663321169739820),(437,9335160511064878801074),(455,6510190624),(462,33538796060716),(471,9335083949869669654692),(472,1324114921134669864),(475,136894969708568),(479,9445872497403442348197),(488,495452589698260999),(491,74357129229057803783684231),(492,76473745654668521815842913),(493,8560329705974398378119),(497,5903647236803349586055),(504,1787958190802116614),(506,224306412503116),(518,4021678471983831351342),(519,596758434119235746451376439470),(520,123157516910623),(521,17531453724441157293981700),(523,1153060606586691772),(525,563012082606972948),(526,72544109506577676493054118),(527,1463717709329129476),(528,9224493560170953719986),(529,56630687965263),(532,495443793135919174),(533,9445872513898734166197),(534,7584014415),(538,62129319632937),(543,31133455808758005400543241),(548,247727118711201797),(549,67076719501344),(553,122405694734981950330699782),(561,238713322386694149),(562,609139345669368582630396018854),(563,1121528258879160404),(567,1121523316177797284),(568,127005875363990),(576,14351972260597132320786),(578,982941922646356913473246666773),(579,30829305680793252013326340),(591,77380144799395826363531423),(592,139096341798996),(593,16979533911),(598,16980295765),(601,67625804152854),(622,563003285909700633),(627,9335016377178527531072),(628,118209782145156),(630,37480131907821365780660300),(631,3542193746401240399948),(633,9335052421375286984858),(645,76171182117838041390588037),(649,609133602644441458769033109512),(650,100066162573336),(651,1139533859148005463),(652,391835709717291015),(658,25994118969711746852528148),(666,74357239909522245437104278),(668,562985691106394148),(673,213861857525859),(675,9224480048822248685746),(677,614090803484090946724596883473),(678,4612172462718186045493),(683,1139536062601142440),(684,486444289657118765),(687,15101255764),(688,869294245563146388),(692,76473007717344430653874309),(703,14362288213),(704,756683903913345044),(705,968374536339767428),(708,76473745654667421699965096),(710,68726255394893),(723,9445872506202152771757),(729,9445872508950931841197),(733,1139543212379906212),(738,6241755206),(745,8449626711987857039533),(749,1134986279256858705),(752,62129319985231),(753,508963388110798895),(759,463918594938707993),(761,4021822604766240997454),(769,1787975784867209222),(774,8191336255711127789710),(776,50583239565331),(777,126457864577158),(792,1139547611097506005),(798,563000536660934676),(808,19344953156848290564997136),(814,563000537063768090),(820,9076816018191838306482),(823,55528894136325),(824,68725986992160),(828,6678387956154769383516),(831,454910295165706265),(833,16644751445),(834,15905824860),(836,1002760449472315026431040233493),(837,77380587354569826074599492),(840,61029472682034),(843,26391030841351),(857,213856219611140),(858,14351814601070975533060),(859,216055242866692),(860,222855504085979434330626260996),(861,218254266122244),(862,213858904293420),(863,222652312633348),(864,3318039),(865,224851335888900),(866,9445872497404247711892),(867,968374537145335967),(868,1783494178157273166),(869,309515537338333352333466976260),(870,92914571714612),(871,1824004580007124998),(872,3252501),(873,53331616120840),(874,3350805),(876,1153060608666992819),(877,3350807),(879,3318043),(880,3350811),(884,3318049),(885,3350817),(887,3219749),(888,3252517),(890,3350821),(891,3186983),(893,3252519),(894,74357793388417197140459718),(895,3350823),(896,14646976032994075500562),(897,216057927548972),(898,217707194990636),(899,213861052039244),(900,222105241501740),(901,224854020571180),(902,3099363781346339233798),(904,3320765255824458498092),(905,53330877554705),(906,2662705),(907,3350833),(908,216060075294796),(909,220458121805900),(911,68723436593188),(912,1567320846489067599),(913,27204041017110589860069415),(914,382835108136296470),(916,6235720160275651002503),(918,62128916783129),(919,3350847),(920,127005875339414),(922,3252549),(923,3318085),(926,7859258839086304116829),(928,222657145061452),(929,14647120165776485146642),(930,68725987041312),(931,27204004159657838140555282),(932,218259904036963),(933,1040457422299652277),(935,3318097),(936,216060880781411),(937,222108194734179),(938,247720521641435143),(940,8389533775),(941,118209782267955),(942,3318109),(944,1769943792292634630),(945,77380587498735597255950484),(946,454900949786730537),(947,18135842856281024290144260),(948,18135842856281025699545094),(949,8412530547011919970441),(951,454914145604108324),(953,68725986926624),(956,64683730140005096774565924),(959,8560329705973257527465),(962,1121531563320582337),(963,1031423831812767891),(964,250093509938992619872183500836),(968,1121528813735911607),(969,131957436039341),(973,463901000940683289),(975,21442624430087),(982,59927746158624),(1007,1139547610426122409),(1018,30238717452295),(1019,2535452245765937192140834678652932),(1025,37780961243518592415375382),(1026,11953940565911451246596),(1027,4575301489820661661777),(1028,1842018978516606982),(1029,69219231389185426411004063),(1030,8855504620655411175605),(1031,29140346839060),(1032,74357498236005660051824665),(1033,77379554490082913703403580),(1034,473693826416114255563454326223652755292206),(1035,43985028718597),(1074,62129789829217),(1077,1121514516997619871),(1081,6912925778),(1082,56630687973455),(1083,508966136889843753),(1084,59380406591524),(1085,563012082606972964),(1086,292763115857379348),(1087,382838957366747161),(1088,140754200363191),(1089,382836208453361669),(1090,17531453764973553806098438),(1091,8191322758108935544991),(1092,1071984270166614182),(1093,391843406298685460),(1094,53327991848977),(1095,5838888982),(1096,50583374045204),(1097,99516071190662),(1098,8389361724),(1099,218254735982601),(1100,118478493705750165850341382),(1101,62127776047141),(1102,47833453682713),(1103,9335079445720085209256),(1104,1139547611097506012),(1105,9297884160865784561694),(1106,33854018585810625662386222),(1107,869283245211238424),(1108,30829748429675369062522886),(1109,55531042136100),(1110,118209782366358),(1111,1024110),(1112,7382687766),(1113,14647165200672978731078),(1114,51132458631176),(1115,463924641380319239),(1116,84122639433780),(1117,135802303979668),(1118,106115355779241),(1119,30240126828564),(1120,30240126607365),(1121,9335065917328211648672),(1122,53331682910233),(1123,9445872508951536042172),(1124,74357129229051205103542439),(1125,3320765255823988736044),(1126,117110606307475),(1127,117110136283270),(1128,67076719501380),(1129,12027736550504988786756),(1130,9445872497403912134830),(1131,103366375415956),(1132,123614657439076978249580550),(1133,6510313551),(1134,9076870067983295496291),(1135,8892375584755768656008),(1136,56631627382820),(1137,2474694157705861324132958393671686),(1138,382843355748802580),(1139,968374537145335958),(1140,30224768984008543076139012),(1141,100615582834820),(1142,1139537714687090857),(1143,32989040254996),(1144,8523364136590958207135),(1145,8389492796),(1146,68725651284021),(1147,10847149433936289382440),(1148,83572547723273),(1149,140754200354916),(1150,76171182117838041390874820),(1151,2398274905009954152452),(1152,727939572700690847966047551493),(1153,1040449723704950919),(1154,33852284380175972342005776),(1155,139100905971886),(1156,9335083925129450070164),(1157,8523260544995784310824),(1158,135252212367507),(1159,454892702174330888),(1160,623994323909329235074650570885),(1161,32989040255012),(1162,22542538678277),(1163,100617461989524),(1164,108312969494662),(1165,302086689357514680561196957728),(1166,86867928686625),(1167,8523233532201965813910),(1168,7933059317931674083358),(1169,9224412492627606724791),(1170,454892702644117542),(1171,1107986125325435030),(1172,140754200354985),(1173,8389492828),(1174,8523364136590958018692),(1176,1026926273861558336),(1177,1153027619291398205),(1178,62128917282848),(1179,43985163067417),(1180,508960088904769561),(1181,47833453879321),(1182,436896995362463769),(1183,9298289548613519884462),(1184,1040457420286369912),(1185,86865780940825),(1187,1153058409374597174),(1188,131945757810729),(1189,55531511914578),(1190,8560320698775009263749),(1191,70126147164337935236415580),(1192,4612100396326712680473),(1193,563003285440045109),(1194,1040432131183157383),(1195,55531511914516),(1196,4612140935321770958873),(1197,8412278300896995483673),(1198,414377898519330836),(1199,117661972045849),(1201,633901471333153050184327233708),(1202,1044962119425245271),(1203,71335183677961894102401192),(1204,1139547611433148585),(1206,5132024103121443089841977275252868),(1207,553978491851513876),(1209,38487470710809),(1211,8892375605650314944687),(1212,17531416839961858464342022),(1213,1026920776303419446),(1214,563017029805252677),(1218,62128917102660),(1219,8560320698774942154901),(1220,103366375415972),(1221,1491009),(1222,26391030841369),(1224,508960088904769543),(1225,382836208453320729),(1226,563009333223923732),(1227,563012082606972988),(1228,141303956250688),(1229,217709342736460),(1230,106115557138606),(1231,55531042111558),(1232,53198639737299335484866695),(1233,116561924366501),(1234,16711852128),(1235,594278926303732231058777817224),(1236,382835108740366361),(1237,103366375415941),(1238,99517749108884),(1239,1139547611433074881),(1240,105559626096665),(1242,9335097462319832473764),(1244,869298093987979409),(1246,819741999438700567),(1247,4501510013223724130348),(1248,563000534983155732),(1249,16711852118),(1250,30240126844950),(1251,139103053717710),(1252,131947905425433),(1253,454892702174330905),(1254,22542136057878),(1255,9224480046622218576019),(1256,1572919),(1257,53332488495135),(1258,563017030140862524),(1259,33854018585804027250196524),(1260,33551713343925724385755180),(1261,116556621946973),(1262,16711360598),(1263,1108009767241474203),(1264,16711360596),(1265,563017031214342189),(1266,720660062951104521),(1267,9076816017641746686098),(1268,138551351550127),(1269,8188207151),(1270,71335183677961896250147013),(1271,1787976885586771972),(1273,8523404684932469547160),(1274,6912925718),(1275,495452589698629654),(1276,1153027619626942609),(1277,74356760150043545639755908),(1279,62127104794641),(1280,8188207207),(1281,30829748465705265861550086),(1282,136905372786913),(1283,1121523316177813670),(1284,77380587539282838114705577),(1285,55531041751060),(1286,56631627014151),(1287,88521356869648),(1288,454893802491289620),(1289,62129319895078),(1290,60480052568102),(1291,1026924081684324520),(1292,1107994922022486151),(1294,131957435981998),(1295,4095641104608263618604),(1296,6912925734),(1297,8781695141208258961583),(1298,14161469590),(1300,62129655570480),(1301,1153060605781082164),(1303,76473450434700800018342033),(1304,127005875290199),(1305,563012082606833700),(1307,62126970511368),(1308,62126970707985),(1309,1153027619224346784),(1310,74357830281905344559308966),(1312,127005875388591),(1313,56630687752199),(1316,103366240837765),(1317,103366240018453),(1318,9445872513900143747260),(1319,56630687973398),(1320,4787215711312250152694669966196900),(1321,9076843046387410083975),(1322,124807187701924),(1323,1819489987612450848),(1324,124806717800596),(1325,8892371100950437871782),(1330,83568588398613),(1331,62129789739056),(1332,60480052453414),(1333,136350046027831),(1334,1031423832416747653),(1335,1108016912255041711),(1336,62129319575569),(1337,127005875413142),(1338,12282150951),(1342,56631627538470),(1343,563012082607071317),(1347,1153045212618424479),(1348,136901480063111),(1349,1080947483116970008),(1350,139101174472878),(1352,490925348289396781),(1353,1153054008711487648),(1357,1135032458745126981),(1358,125355601207437),(1359,136901480063126),(1360,100616656642183),(1361,56630687555609),(1362,1153027620096696465),(1364,1819522976518250549),(1365,76473450434700800018735264),(1366,454896551270432809),(1367,1153060605781074065),(1368,9445872508950931841198),(1369,4612194980714644938793),(1370,508960090381361177),(1371,131957436063918),(1372,508942496047636512),(1373,3136320334185749331972),(1374,62128917086216),(1375,16106922065),(1377,15053002578593220976646),(1378,815220258809544789),(1380,436871705521192977),(1381,8412530547011919970436),(1382,31131979875570177766735876),(1384,77380587534779238151790760),(1385,9076622340864516423721),(1386,3099287203109908037636),(1388,106115355779217),(1389,1787959290313760772),(1390,454889953395154949),(1391,33853465129440271045066768),(1394,901211),(1395,990910129817288852),(1397,37480832969667857997201452),(1398,13221855373),(1399,633901773564567414845756317716),(1400,8412584580857035210768),(1401,25993897505195122300600324),(1402,37480722248671019093557292),(1403,26391030702085),(1405,118209782390943),(1406,15089819475306847854613),(1407,7584096288),(1408,53332421550148),(1410,53332421550112),(1411,12684599388),(1412,77380586962747861326274601),(1413,382823562593116179),(1414,247715573772001300),(1415,25692551701197325070286852),(1416,1107986125593690151),(1418,869298094659076241),(1419,968361341193601156),(1420,4575211414528975290444),(1421,68726255534157),(1422,122609976574111),(1423,68726255476821),(1424,454910296977645593),(1427,14647097623035846582297),(1428,2361457992901419450412),(1429,16106922016),(1430,68727060865084),(1431,9298185950420471021628),(1432,29319771904421380357472300),(1434,26391030824985),(1437,33852284393686771224117264),(1438,3763527634443584086020),(1440,118209782390934),(1441,167681563672652),(1442,504459239197163524),(1443,56631425687559),(1444,68726255427661),(1445,382828510462550021),(1446,59380540940324),(1447,106115557138556),(1450,562996686625349657),(1451,59380540940356),(1453,1139516820879220900),(1454,55531578957860),(1457,1157557610485874752),(1458,954842292349993041),(1460,222105040175148),(1461,9445818439364976566417),(1462,47830903496711),(1463,9445872508951535780027),(1464,9076622342504858198024),(1466,8412562074958963245224),(1467,77380587633869974691815598),(1471,6510207008),(1472,1121514517600829504),(1473,53332018831392),(1475,1121521665970045012),(1476,1153027619626934417),(1477,16711868500),(1478,9076798001593969721415),(1480,126447528517671),(1481,846776242526715989),(1483,2089231806845254059076751080964100),(1485,463924644199129120),(1486,14027382852),(1487,563017030878896181),(1488,33853944789819433645621292),(1490,6509821969),(1491,6509764625),(1492,12282282007),(1493,8389533799),(1494,563012083211083824),(1495,1139534413736353952),(1497,9445872513900143747292),(1499,1153060605781196960),(1500,8560158547195238596744),(1501,1153054008711528608),(1502,139104395731104),(1504,463924642387099655),(1505,130298906689604),(1506,131404995559591),(1507,508966138030718993),(1508,508960090381033489),(1509,815235655193903236),(1510,12281765975),(1511,8892375604550803300525),(1512,140754200436967),(1513,1085497268072390820),(1514,1153058410315260133),(1515,1121526065091354820),(1516,100615985488004),(1517,9187519006128649724039),(1518,1139547611433148645),(1519,9076834012796655354024),(1520,1121527164602982497),(1521,1139516820878950452),(1522,140754200355045),(1523,8188207183),(1525,3320805789321354485764),(1526,161084493905996),(1528,37783101318059662709833774),(1529,869298094659068049),(1530,62126970576913),(1531,8560329707621518287023),(1532,9445872506202488479932),(1534,391858252256043033),(1536,66498779337639292866560134),(1537,436884899660742676),(1538,454892702778335252),(1539,1139547610425925687),(1545,74357461301979076927676551),(1546,9335137996365948010660),(1548,10805321820),(1550,53332488216601),(1552,1040457421158785193),(1555,62129789337617),(1556,1135039063399170237),(1557,508967236401635369),(1559,130299711848496),(1560,9335137994716412084412),(1561,91816133935174),(1562,4501446951832146714645),(1564,959366238378950809),(1565,9076622325464307245076),(1567,127005875388585),(1568,14905230449475850674213),(1569,9224218816401005338771),(1571,8560320698775009263765),(1572,47832447107094),(1573,131957436039345),(1574,139103322218702),(1575,901253294632539205489865859109),(1576,127005875388582),(1577,405366852517552172),(1578,959367338091946117),(1579,1837521980522930254),(1580,88859848212345678522023942),(1581,1040457421293019305),(1582,563017031214538822),(1584,1842018980395655174),(1585,454892702778163205),(1586,1139547607875887264),(1587,563017029805056045),(1588,6509813777),(1589,47834258989081),(1590,1764713253186938012756388855562244),(1591,563000534513369133),(1592,77379997225459182223335584),(1593,56630687997974),(1595,64383048409795006278344829),(1596,1031424932129742981),(1597,77380144848951916751347888),(1600,1153027620096696473),(1601,1139548160517701693),(1602,131957435777167),(1603,59928753053766),(1604,563003285574426644),(1605,9076798001593970114583),(1606,869298093987979417),(1607,1031430430090764457),(1609,6235720156976914792583),(1610,1153060608667254963),(1611,1139543212782469326),(1612,7584186415),(1615,563012082606809141),(1616,9335137996365679403184),(1617,50033617788953),(1618,463893304023654407),(1619,1035927975692509238),(1622,391843406902665236),(1623,121510263562405),(1624,53330877685777),(1625,56630687506451),(1626,16710893592),(1627,56630687752217),(1628,62129319985239),(1629,60480052568151),(1630,8117526740522532208710),(1635,62129185644621),(1637,88255274414892394825711620),(1638,47832447107097),(1639,116551789518869),(1640,247606143699950350403966746630),(1641,5839142991),(1648,4612194980716322660393),(1651,117661570228361),(1652,454892702644117512),(1653,62129319977008),(1654,139625333820366856),(1655,382835107062530056),(1656,623994323909329235074583462020),(1657,463918594066292761),(1658,463901001410486280),(1660,252556090025577527100190015492),(1662,6912925751),(1663,5838921747),(1665,1121520016099434630),(1666,30830818381368988665061396),(1667,100616455315609),(1669,55531914371117),(1670,7932820615056929751176),(1671,3800484172986658979881),(1672,31131795439656287464644612),(1673,4612122914324849532953),(1674,463926292661051433),(1676,30225285519868054475153412),(1677,118209782268057),(1678,135802303979684),(1679,19647000139804861551255560),(1680,486445391383273513),(1681,47834460618772),(1682,55531176370196),(1683,454911396824915993),(1687,62129320009815),(1688,508963388580618281),(1689,7382818903),(1690,7584096348),(1691,382843355748802585),(1692,6912925747),(1693,90712930852889),(1694,126457663250575),(1695,55531042127892),(1696,2089231806845364757556692634509333),(1697,17531453733450004876681220),(1698,815220258809585749),(1699,222852783928994738480156295172),(1700,13745371906055),(1701,8188125263),(1702,454910295635566617),(1704,6912958551),(1707,382819713698390024),(1708,2662693),(1709,53331481591816),(1710,454917444944371744),(1711,14942295080455551303696),(1712,62127776325680),(1713,43985028849689),(1714,26391433519112),(1716,68726724976693),(1717,309517654139239919536151314476),(1718,14610330262619115962409),(1719,508967235126427693),(1720,62129789599789),(1722,391843405828792327),(1723,7121262956101197283358),(1724,508967236401635361),(1725,309519165997571786765207502926),(1726,27112513580),(1727,563017029469773901),(1728,59928551669828),(1731,67627347927078),(1732,7584145446),(1733,4575080794195117850668),(1734,56630687752233),(1735,6913015855),(1736,116561924366473),(1737,508950742452011053),(1739,391835709247488007),(1740,292763115857453076),(1741,62129655373895),(1742,37936372719621),(1743,563017030409134125),(1744,123616465476733266517180420),(1745,441403896880578610),(1746,8389255239),(1747,68725315878991),(1750,10134151253),(1751,68725651497020),(1752,1085497268072390852),(1755,722987209224346665920328048644),(1756,67623992074276),(1758,5192923329041194570895914067009712),(1759,8191286701821508370577),(1762,34155106153410185635667988),(1763,6912925781),(1764,2064494),(1765,1139543209829433520),(1769,100615381196903),(1771,13429734148748914294845),(1772,4575080794195117875246),(1774,14315123807345938309124),(1775,1085491218207908000),(1776,824241197932642312),(1777,224308627095628),(1778,490917101146767368),(1779,508966136890007593),(1780,222105711337516),(1784,16845824150),(1785,106113677393950),(1786,1085493419445690537),(1787,43985162919943),(1788,106113677860894),(1789,1819489987679658030),(1790,824246153117745284),(1791,8264952076524132671509),(1792,79169199546393),(1793,47834259185671),(1794,8855247886883912065045),(1796,53199193144132843315757192),(1798,1031427681043259561),(1799,88859848225856477404135430),(1800,7584145499),(1805,126449676361750),(1806,70126147164364328347664516),(1807,1324114368224616454),(1808,46733941866501),(1810,74357719601440902302277839),(1811,15435751509),(1812,463918596079673369),(1813,851278742642139177),(1814,1040424433863508100),(1816,9113736533434378395812),(1818,8560081976655522971782),(1819,62129319895062),(1820,722987208486467894123423760388),(1821,127005875314838),(1822,3136216737647807332357),(1823,405366852517634092),(1824,37782363340203724858834988),(1825,3726688205987186515988),(1827,9187523510829667295329),(1828,106114684551229),(1829,136351656951928),(1830,68727060832341),(1831,16711950360),(1832,837764099362398351),(1834,119685870012375052243550249),(1835,17593863929873),(1836,72846340961463739788607638),(1837,4575080794195117850661),(1838,558481542260047909),(1839,217714912608302),(1840,4169450593402942365729),(1841,508960088904769553),(1842,9445854485198653915232),(1843,139101174472756),(1844,382838957232390169),(1847,1044962112981884953),(1848,463926292795285545),(1849,1044962120431427623),(1851,292756517445337105),(1855,20605326119331164229889256190248321065),(1856,1139543209829146769),(1857,22542136057876),(1858,436884900734509076),(1859,35735805788177),(1860,5132024103121443089840328007811204),(1861,5132024103121443089840328007811207),(1863,238718270792957957),(1864,83569393803297),(1866,15235211414),(1868,1153060608063275196),(1869,8301967166263765680273),(1870,53331078938633),(1873,14295171168),(1874,105559626579993),(1875,29139474219027),(1876,30527775292244086690578438),(1880,77380587498735597725679761),(1883,76473745006041310467137552),(1885,62568405139634367174418568),(1887,9335083949870810767524),(1889,74357498236005664011919492),(1890,136354475475031),(1893,3025504733163744821267),(1894,109413689245831),(1895,508962289068720132),(1898,32989308690452),(1900,16711950420),(1902,1139537711398584407),(1903,47832447205383),(1905,1031444175731146949),(1906,6107619350),(1907,5838651411),(1909,3099161103420054618116),(1910,14295441504),(1913,1490975),(1914,1139534413736411296),(1915,105565331374144),(1921,33854018585800178959499308),(1924,454896551404675113),(1925,463901001746030614),(1926,1139543209829195929),(1929,1294401),(1932,1294391),(1933,5839044659),(1934,9076622340860356108375),(1935,959370086871089305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7463c8955001d 0x3c09f877889e3 0xb741808a6d037e 0x31c2ca826d0546) (w 0x1e9a3bcc0cd09e2 0xb7447381f1131a 0x13c43bc86830546 0x9b40638593019a)) (q (w 0x1a0e2ca87c4819b 0x1d2c3e680cd018e 0x1934588898c819b 0x1de63d382a305ba) (w 0x1f12278c0e509e1 0x31c2ca826d0ef2 0x1f72136c0cd09e2 0x5443fe8193027a))) (q (q (w 0x3ec3fd87ab00de 0x33c04187a68ef3 0x33c278826d0ef2 0x1d2c0638595019a) (w 0x20c0bf87ca8107 0x31e4475831c8107 0x20c3ec40cd8c9a 0xc92041c0c70b26)) (q (w 0x241c17e417f8422 0x15a40bf858f0bee 0xdac09f800f03ce 0x80c16e85450c9a) (w 0x28c3da417f8106 0x12b43e6426d8f66 0x20c3a5817f064b 0x5fc09b832482ff)))) (q (q (q (w 0x1f320bfc0830e96 0x105c2e944f18afe 0x146c48f83fd06b2 0x130c27086670a66) (w 0x13c41b5848b0c86 0x1d2c4a0817f019a 0x20c06385930406 0x336326854505ba)) (q (w 0xc7a0f1c1e3075d 0x5fc32682dd0afa 0xd1c00740c7818e 0x163c1088215120e) (w 0xb740418203018e 0x20e066864d0a8a 0x31e23b84fb0cb9 0x19cc33b83210819))) (q (q (w 0x5fe1bd87e4819b 0x22416782850c19 0x80e2ea85a68113 0x171c6d88caf0b75) (w 0x49e09383e2850b 0x2cc2167c62b1c05 0xe3c296852f09f2 0xd6670f8310863f)) (q (w 0x1acc36784791a7d 0x16c03186ed0de6 0x24ac1d38d80875f 0x287c38485c50d7e) (w 0x33fc439847b0bd6 0xe9e1e48a4306e6 0x10942e083ad07d1 0x321a1d6c741085a))))) (q (q (q (q (w 0xf8e2e2892b080a 0xeb42128df70d75 0x12bc23d847d1196 0x1c143bb88af096a) (w 0x22ba1d6c7090e16 0x15b400f440d8502 0x105e0d88e9a803f 0x37a23ec1ab0e51)) (q (w 0x192418c40df81e2 0x15a609e88ac8a67 0x9aa2bec69d1561 0x1a9c24f426b8252) (w 0x103e20c840e893f 0x1dba2c7c3c30969 0x34475345958752 0x100e20184ec8b4f))) (q (q (w 0x10fa232c64d08c9 0xfec076443f80da 0xa7e06d829e81db 0x20621a7c21d069d) (w 0x3872276c7c101b6 0x17162a28c2103be 0x174e6f187830229 0xd14479825b1225)) (q (w 0x1d5c32d88148bab 0x1a8c32b460d8e0e 0x2102394c5a30cbb 0x20b23a5c84d0146) (w 0x27621a1c8390686 0x22bc2958a1f0502 0x5141bd88a68eaf 0x1de607583048edf)))) (q (q (q (w 0x1f7605180931085 0x93a212c425115d 0xd041c548159bea 0x18fc17188149033) (w 0x1f3400f87da902b 0x9e4140857a803f 0xfb440283ea9073 0x229e28e87f2900b)) (q (w 0x1bf248fc1f11319 0x15cc458492f87ba 0x119610684649283 0x2ee421c841d19cd) (w 0x18fc17188890efe 0x366457a4439841a 0x49e0d481269113 0x126423b84790655))) (q (q (w 0xb7447341a9893a 0x34fc2058aba928b 0x2b7a4b0c3a9093a 0x2b0a4b5c4fb0a06) (w 0xb0c0ab48099012 0x342c47942c382a2 0xf8425749718b7e 0x25d61d08a3287c3)) (q (w 0xfba4bfc191164d 0x1b4a2c6c3a50b1a 0x177461546d38786 0x3324c0c45517c2) (w 0x2bf40aa40cd8cb6 0xfd44cd889702ae 0x2c145c18b7f1616 0x1a1627a86849307)))))) (q (q (q (q (q (w 0x19ca4c7c3751195 0x26ce280852b080a 0x21da4c1c1951305 0x26de62988778b72) (w 0xa3a4ddc9e50969 0xa3e4cf8d3f0782 0x352210dc0470435 0x1a467649d98212)) (q (w 0x16dc730867493cb 0x95c32849f1889e 0x34f2328c6050c12 0x10c404c49fd8876) (w 0x2bc054841508da 0xb02038c08f00e2 0xb1c1aa82b5142e 0x2a64638ad08133))) (q (q (w 0x1f1a20ac99d0f8d 0x101c4be4431991e 0x285e04987da92fb 0x2b5250dc4ab0079) (w 0x198408a4a27922a 0x15142c88bce945b 0xb3e1678116946b 0x28fe52a8c470609)) (q (w 0x30e2521c19f0715 0x5645494a4585ba 0x2b2a0acc6490d46 0x2641cf4a479796) (w 0x15cc49d435586aa 0xde40338b3a873f 0x343c190825d0452 0x1f6a033cd211e12)))) (q (q (q (w 0x72403344ad895a 0x19c43e8406783f2 0x258e2ee896294bb 0x221445f81490451) (w 0x3c2c1b980ff0212 0x26cc629410983f2 0x2b6a52fc65b0baa 0xcf41944a618892)) (q (w 0x200e0e488028653 0xc4419082791cb5 0xc4413c81ea94c7 0x148c44341eb85a6) (w 0x61e0c387cc94ef 0x257253cc06f0f99 0x2a4c3e34a7b81b6 0x2a0e6ef87c69503))) (q (q (w 0x11602380450629 0x12744be84770645 0x257412e81c90932 0x257632d89950cee) (w 0x26cc3ab817b018d 0x97432d83210a5a 0x1f1a063c4ff1256 0x96c17b417b96ee)) (q (w 0x22523abc34511e6 0x276c33b4a859c92 0x1f763ee884e951f 0x1f3a549c5171095) (w 0x128c3e74a959dba 0x1c0c393837e952f 0x2a6635185f88e4f 0x11bc2b283b50bb1))))) (q (q (q (q (w 0x2a9e0f485930a8a 0x1712450c2851141 0x35c6a345c58b26 0xf661ec88a09563) (w 0x55a560c3390461 0x2b0e036819f01b6 0x295e1b68dfb14ad 0x164c4bb881508c9)) (q (w 0x3b345ed44658a8a 0x164c7234815842a 0x1ff24bbc7db0a8a 0x34466849819302) (w 0x1abc5f24ac785e6 0x2160428e3a9597 0x1514322893f139d 0x20c553824b0492))) (q (q (w 0x2b3e2ec8966954f 0x164c2a28c85014d 0x11b6219846c95a3 0x29c2368ad10155) (w 0x11b629385930a8a 0x83462d841d0109 0x1072568c5930a8a 0x12ec3984ad7978a)) (q (w 0x26d425dc67b0842 0xf6c5f289190aca 0x3a24005852709b6 0x164c4bb8ad10106) (w 0x174425d467b8a8a 0x10f4464867b17ae 0x2b5c2c586fd07ee 0x149c3228be509b6)))) (q (q (q (w 0x25dc2c98545014e 0x25b225dc7c915a2 0x11c44da85f903ca 0xdbc3f381290e62) (w 0x133c3e68ad10146 0x151405380830976 0x7963e489770b26 0x3b744288ad11301)) (q (w 0x1354263808312ee 0x25dc1ec87c903ca 0xb94245842083cb 0x164c2a283db1232) (w 0x7960f287ca87b3 0x3a25dc7c90f22 0xfdc5ed8911154e 0x164c2a28a99143a))) (q (q (w 0xf7233dcbe50d32 0x8442fb8a07102a 0xf7233dc4c70cf6 0x17dc5038815083a) (w 0x164c2a280a70422 0x211451c8798883b 0x11b40c3849b0ff6 0x1594012847304c6)) (q (w 0xf64678802b0c86 0xe8449f895f1192 0x162c56788fd0496 0x2a6450e83f7087a) (w 0x20c322867b083a 0x12ec2c98545014e 0x7943e48be50d32 0x164c21c8c3e830f))))))) (q (q (q (q (q (q (w 0xedc72687bc87b3 0x1a643ed84ab099e 0x2c67843b797ca 0x24fc32183b7091a) (w 0xfdc1fd8acf0496 0x20c3228a6f1532 0x151405383d90cf6 0xede2c98be50d32)) (q (w 0x7a41fb8009125d 0x2f5c23788fd04d2 0x10762c985450c8a 0x58c21cc18f0ce1) (w 0x92450e858b0626 0xee40178025159e 0x151405380830c8a 0xf645f286990b26))) (q (q (w 0xfdc23885f8805f 0x10740178cf111d6 0x19ec293808309b6 0x1f6c2a280a707b2) (w 0xedc2c98be50d32 0x1bf421e88c8805f 0x1f340178ad70b16 0xf6433d8187076e)) (q (w 0x191405384bb03ca 0xbe3e485930a8a 0x61e5f286a50fa1 0x1f2c0f2c2a31669) (w 0x38141a082f6876f 0xee63e38837108a 0x1e9a1ecc3411cd1 0x131c3ed83b9076e)))) (q (q (q (w 0x20c267846f037e 0x1fe41ec87fa876f 0x133c3ed83b70f56 0x131c0df87c7030e) (w 0x1e721dbc46f0106 0x80406d80ab1d0e 0x132c41887b7107e 0x93c5fb8a23051a)) (q (w 0xff433284891246 0x61c26785450b9e 0x8c26380290f8e 0x20c5eb826903d2) (w 0xedc1ea859308de 0x1e7406d8e768403 0x1ffc41887b7107e 0x2adc22080ab0996))) (q (q (w 0x161410882cd0dfa 0x131c01182010b16 0x11bc014826903d2 0x1f1c2a2864517ae) (w 0x164c26781870106 0xf0448f858a8053 0x1edc151806d07d6 0x132c3ff885b1062)) (q (w 0xe842c985450c8a 0xbc0c384cf0052 0x18945cf40298f92 0x84606d8d228403) (w 0x1f92146c36f0f51 0x1f2c146821106de 0xc4c5f2853b0316 0x92c246866b0c86))))) (q (q (q (q (w 0xe841de8acf0016 0xfdc1fd843b086e 0x1f1c2688d03083a 0x161c10a85850106) (w 0x1f442a286450b26 0x28e43eb4211830e 0x98c055878d0f8a 0x33c401880250aca)) (q (w 0xfdc2198441159e 0x164c2a286450dfa 0x20c20e802b0742 0x1064567426389a2) (w 0x98c50e824912ce 0x20c2c98545083a 0x98c3578e6484c7 0x61c2a4856d0422))) (q (q (w 0x8463e4802f0052 0x20f469b83a10839 0x1ed4425834109a2 0x20c3e38211105e) (w 0x1f6c3e48029030e 0x135c5654211805e 0x61e01781870422 0x13543e680a31095)) (q (w 0xa40c38a9509ae 0xa63e4802f0106 0xbc0148a050fa1 0xa42328ad08053) (w 0x130404240298f92 0xc5c18a863f0efe 0x1f242cd820d0c8a 0x1f4a042c7c5005f)))) (q (q (q (w 0x6fc48b41878052 0xea420d8a33019e 0x80610082f28423 0x98e419887b1059) (w 0x267441982111059 0x14cc06080f31356 0xb7472781451482 0x2672060c7c90052)) (q (w 0x6fc13182119482 0xb74060891705fe 0x30626887c90052 0xa8c16e8ad3122d) (w 0x1f3c69287cc84c7 0x98c06784cb0fa6 0x191401480c109a2 0x30601787c50f92))) (q (q (w 0x1f14131c67f0f99 0x3043e384d10fa6 0x30601780291c9e 0x3043ed84cb0649) (w 0x20cc33f882c8183 0x1f5c26880c0851b 0xb3604b87da8183 0x1e9a189c67f0fa5)) (q (w 0x272c42043b7899e 0x1f1c18a81f10626 0xeda1dcc4c715f6 0xee43e187d70e5a) (w 0xa43e48085076e 0xf6601e87c68773 0x2e1c0e481e51701 0xedc3eb8a1b0f8e)))))) (q (q (q (q (q (w 0xd821fdc0850052 0x24e411581c10086 0x20cc3f582a303ca 0xfec1ec806d0cfe) (w 0xedc25587d70ada 0xa43e483b9027a 0x8444d541e5810a 0x1cb43f5421185ba)) (q (w 0x19fc39687e486c3 0xd8609e84c706c2 0x8b413980431405 0x115403683ed1396) (w 0xd841db42738392 0x1f1c01487d7010a 0xee427481e50422 0xd1413940858f92))) (q (q (w 0x1f5c2b68ab3067a 0xbac16687ce83cb 0x2140c381e5028a 0x28c04a87cc830f) (w 0x84626a87c083cb 0x1d02139cce10959 0x1c2428084f9085a 0x115432d89eb0a56)) (q (w 0x8445598345067a 0x9cc3e687cf012a 0xbc3eb8085030e 0x1f1401487d30052) (w 0x97c1ca4187805e 0x29044ce8b751312 0x1ec2108c18f05ba 0x2bfc10889b11d22)))) (q (q (q (w 0x13fc583421189aa 0x79452387db1356 0x1f3c16e89550f9a 0x1f1c10884db0422) (w 0xbc0148085030e 0x2163eb80c10f92 0x21604280c10fa1 0x1ec2060c3130f4d)) (q (w 0x3043e64187851a 0x1f4450280848183 0xd041b68ea883cb 0x35c06882da8423) (w 0x367c0cf8b6d0422 0x97e19287da8423 0x243c139c79f19f1 0x55c06880d700da))) (q (q (w 0x26fc1e183ac851b 0x2d42298a56859b 0x67c5b681551d0a 0x21216dc06d0f8e) (w 0x2144cc836197a2 0x17c41ea80f4875b 0xf6c3078e3481eb 0x7940428597014e)) (q (w 0xee63e4831b06c2 0xa43d38d1307b1 0xfee1d687c503ca 0xc6c16e80211259) (w 0xee2010c7c9041a 0x344c3d488f10c7e 0x83401087c706de 0xfec1d687c903ca))))) (q (q (q (q (w 0xa32010c9dd0f9e 0xa36036819f0392 0x15b401e87c7170e 0x7941d680210052) (w 0xf621dcc7a70f8a 0x21343da87fd051a 0x794014856d0772 0x8401789e1075a)) (q (w 0xa3634a87da8043 0x841b0c08506c2 0x196c10888008043 0xeb401482db005e) (w 0x79401082eb06c2 0x79432d8a8f0312 0xbe1d683610682 0xc7407d858f137d))) (q (q (w 0x196c2b687d31b3e 0x841b0802f0f8e 0x1f242fe80290c8a 0xd62010c3ad010a) (w 0x165c32e402981f6 0xfdc745402f8c8a 0x151450e85f9042e 0xb840748302810b)) (q (w 0x824156823883cb 0x85e2d882f88423 0x11bc1da8c29147d 0x204216dc5450aca) (w 0xb6a17cc0210c8a 0x142c2e242db83be 0x14aa1b0c59b0a8a 0x278c6b543ad89f2)))) (q (q (q (w 0x22bc2f385e5076b 0x115429584f90a02 0x15321dcc5b10cb6 0x16c410b841b0926) (w 0xfee26587d0842f 0x1f6a20ec3450fed 0x20b421bc0a30616 0x133c25689e0887b)) (q (w 0x8418587cc8883 0x11044ee84d5196a 0x17dc042430b8f4e 0x164c01083070c8a) (w 0xbfe17f87c6810b 0x1ef2220c4ff13a5 0x13543a54453899e 0x16243c94465899e))) (q (q (w 0xea43fd446d92ce 0x11c6152822c88df 0x252a244cbe10fa1 0xf0c1e586bb0d92) (w 0xf2e06c80d307d6 0x12363e583690041 0x124e41680a3105d 0x106c51983371495)) (q (w 0x20b220dc3a9132e 0x132c41744ad86d2 0xbc16d44bb9062 0x3a471642db8f8e) (w 0x29542b0808d01e2 0x23ea108c211133a 0xf2c65644c18d4a 0x11d4185802100da)))))))) (q (q (q (q (q (q (q (w 0x227c3ed84c10752 0x1f443528be51252 0x24a43e287c7091a 0x1f3424687d10d4a) (w 0x132c3e787d109a2 0x17746e443cb8fa2 0xf45f28be10d32 0x1f143e383cb0616)) (q (w 0xf2c53f87d6807b 0x1f4c3ef87db005e 0xbc3ef83610f9a 0xf601e89c30f8e) (w 0x1774053853f0aa9 0x1f5c1e585b1115e 0x136c2cd8211037e 0xc2c0a2803d0956))) (q (q (w 0x1f1c01783cb0a4e 0xb6c3ed87d30c8a 0x12ac26d859b0fbe 0x149c1858145007a) (w 0x39bc01e40a78796 0x1e32108c0210616 0x23143e18b890222 0xbc3e287d708aa)) (q (w 0x84432a8021021a 0x29c1e5830b007a 0x115c3d1402f8f8e 0xbe017848c807b) (w 0xba2053c5e517e1 0x25c3e741118016 0xc2c0a2802f05d6 0x15144f68bd6812f)))) (q (q (q (w 0x8bc50342118b26 0x84474484bd0ba2 0x25c26383f909e6 0xcc432085930a8a) (w 0xbc17582e90016 0xd6a108c021060e 0x11b4346869911da 0x8441fe85cf0d0e)) (q (w 0x151401782eb0c76 0x11b2108cbe10b26 0xdac1fe85cf180e 0xbac01086450422) (w 0x164c2a28be1005e 0x1f7c7524211812e 0x8be185821109ea 0x1a0474481110841))) (q (q (w 0x92425c89670b9e 0xc1c32285f90dfa 0x131c01782eb0042 0x8bc2c98545012e) (w 0x2282088cbe10422 0x1f42108c097098e 0x25c26582110222 0x132c2fc84888223)) (q (w 0x25c1088111049a 0x2143ef848c8223 0x51426589f30b0a 0x164c2a286450616) (w 0xbc1758097098e 0x25a042c2110222 0x396c6a640979716 0x36c17a837306f2))))) (q (q (q (q (w 0xda4419811185a6 0xe0408888008423 0x21418941118422 0x444185802f012e) (w 0x21404b82110fbe 0x84185802f0cda 0xc4204bc7db010b 0x3012088c2f1083a)) (q (w 0xb4c088421181ae 0x253c0df82f48223 0xcec3e9422f8cb6 0xba61a2870485b7) (w 0x25c017895b0f99 0x1f0a198c4c70616 0x13fc117435b941e 0x25c01082d301b6))) (q (q (w 0x164c2a2830b005e 0xfec26387cd0662 0x1d8444c40978f9e 0xb4c0aa815100b6) (w 0x1214656422f821a 0x43418881f30e0a 0x1c1c6ee433185a6 0x842c98e6e86c3)) (q (w 0xdae3e9830b012e 0xc2a1e5c3b9005d 0xdaa17cc09705f2 0x11bc2a943f98796) (w 0x16c41fc87ff09a2 0xbe617c853f06d6 0x24a21fcc4ad0041 0xbe426883f90d4a)))) (q (q (q (w 0xbc04b836b1a4e 0xdac1e587d10616 0xf2e2cd87c485f3 0x34420942f985f2) (w 0x30c1088c05067a 0xdac17c8ab31396 0xbc010830b05a6 0x2d12042c0850fb6)) (q (w 0x165c2c988630422 0x434169856d1cde 0xc2c0178097010a 0x2a4433a402f8042) (w 0xf2c7374085868a 0x25c1858021005e 0xb4c06183308043 0x23bc2428704805f))) (q (q (w 0x1f5204bc2d30186 0x1cf43e342118042 0xf0c4dd86d285f3 0xcc61a387c68617) (w 0xd1e03180d702a5 0x31e27f80c71129 0x26a219dc4ef0675 0x36c31486271c86)) (q (w 0x179c13a860886d7 0x1c643bd81148797 0xd044e043f9888a 0x11b654f87c68843) (w 0x212170c2e10f8d 0x26ac3e3446f8c56 0xb545968ac6890b 0x122632d89e3067a)))))) (q (q (q (q (q (w 0x28a2246c69d0b65 0x94c6dc44ad84b6 0xcfc3d6838b173e 0x12f622a88768973) (w 0x13064be844f07dd 0x1f1a0ebc1d70f8d 0xc043e342fd85fa 0xc7618e87c68603)) (q (w 0x1f1a1a6c34d0f8d 0x3bc3e3435386a6 0xc0e18187c681df 0x3da182c3050f8d) (w 0x3943e340f785d6 0x3a607487c681cb 0x1f1a075c0eb0f8d 0x7743e340f181e2))) (q (q (w 0xb7616e87c683bb 0x1f1a16fc2df0f8d 0x77c3e3435186a2 0x79e0f387c683bf) (w 0x1f1a0f4c2eb03d1 0x245c3e344f39312 0x14ce52487c68a17 0x1f1a29dc9ad0f8d)) (q (w 0x29b43e3454d920e 0x16264fc87c68ac3 0x1f1a2c9ca550f8d 0x1e1c3e3459794b2) (w 0x16ce3b587c68b37 0x1f1a2e2cb410f8d 0x235c3e345f196b6 0x183e57d87c68bf3)))) (q (q (q (w 0x1f1a321cb4f0f8d 0x233c3e346458ec6 0x19ae5c487c68cab 0x1f1a33dca890f8d) (w 0x30043e346819242 0x10ae21587c68d0f 0x1f1a357c8930f8d 0x13c3e346fd98ee)) (q (w 0x1c1e56287c6809f 0x1f1a39ecc550f8d 0x31e43e3474b9a3a 0x1dae6a287c68ec7) (w 0x37fa33cc6790f8d 0x29cc3e3477f85d6 0x1e4e1758e048f0f 0x1f1a3cfce0d0f8d))) (q (q (w 0x2ebc3e347ab9186 0x1b1636287c68f6b 0x1f1a3efc8bb0f8d 0x155c3e347f79c62) (w 0x1fee78f87c68aaf 0x1f1a3feca090f8d 0x3b43e3480194a2 0xefe1df87c681db)) (q (w 0x1f1a408cb710f8d 0x127c3e340df81be 0x20561758edc893f 0x1f1a406c80d0f8d) (w 0xbac276487b919a 0x13b65e787c685d7 0x1f1a449c9090f8d 0x78c3e342438486))))) (q (q (q (q (w 0x20e04187c683c7 0x1f1a44cc9450f8d 0x29143e347798ef2 0xd561aa87c6913f) (w 0x1f1a450cc650f8d 0x2643e341e583ca 0x2a605487c68133 0x1f1a0acc1590f8d)) (q (w 0x2e4c3e348bb946a 0x106e20d87c69187 0x1f1e24d862b1351 0x210a00bc017002a) (w 0xfb2464c8470042 0x54a466c4251b4a 0xddc38448cf95b6 0x1afc36b811b06e2))) (q (q (w 0x38f417b4007800e 0x194c1a7411b81ba 0x70417b43718bfa 0xc441bc8d4286ef) (w 0xdcc44246d785a6 0x23b606b8e8e91af 0x71c0e083730dad 0x24c05187e48daf)) (q (w 0x2324051884e91e3 0x89c12b88f291f7 0x266a47ec1c1068a 0x35c0a386bb071e) (w 0xcd400684e6920f 0x242625585170126 0x212442f84c510a9 0x20b426284e6921f)))) (q (q (q (w 0x131440f44e7801a 0x243c3e884e7103a 0x139c48487da89cf 0x28e05187da89cf) (w 0x3434f8d77176d 0x2fcc12589269213 0x4f4115806b0f3a 0x20843ff8a8d0c9e)) (q (w 0x28c484884b0fd2 0xae46f983948497 0x2a34327813d124e 0x1ffe42587e91042) (w 0xb144138c270f29 0x35dc546839b058e 0x92c3ff800d0d3e 0x92e27387db0146))) (q (q (w 0x14f43cb84171899 0x20dc304844308b2 0x4f432789268fff 0x22b440d48278926) (w 0x130c21d8c4c915b 0x17344568641192a 0x62c32787ff104e 0x206c249813d0a3a)) (q (w 0x18ec64182f28877 0x362441a45cd85a2 0x36c2e688e71216 0x105c62684cd0f62) (w 0x18242d784590f2e 0x10ec5b188370c0e 0x193c18e821d1062 0x123c3ed8493027a))))))) (q (q (q (q (q (q (w 0x1e5a20bc7e31036 0x6c453287b11cae 0xc7420b818f035a 0x124c09e864f1062) (w 0x1f8c40d848f0fb6 0x1b426687b0835b 0x20c40d687f90456 0x92c24787db0926)) (q (w 0x9d413c828109ce 0x9c41b6837d06f2 0x92e31a8300835b 0x165220bc4f10fb1) (w 0x7046f2443b8392 0x139e20585c08927 0x16561a08677173e 0x139a02cc0590459))) (q (q (w 0x91438f8d690392 0x127e0d9849e89cf 0x178a2e6c0930f9d 0x250459e45e3852e) (w 0x35c0868ccd1276 0x18d65ec81428c0f 0x44a3fcc2a5178d 0x362a161c2c30a32)) (q (w 0x4341bf47ff8642 0x174c23d872f0962 0xec36145d3914a 0x95c1b1891a904f) (w 0xdb41c5850109f2 0xd0444a8b9f033e 0x103435e42578cb6 0x25e22e0c5c10eda)))) (q (q (q (w 0xce476a46bd8086 0xc8412e85c0915b 0x275427f892b1366 0x39046d745c18cb6) (w 0x23cc2dc89099196 0xe840df87c69217 0x1f1e06d85630aca 0xc0a487c73b11a5)) (q (w 0xe8c5f6491183ce 0x127400e81d308ee 0x245e06d8a7b0932 0x243a0d4c6030351) (w 0x1154403490f8e32 0x246e468899a900f 0x19643108bc30d19 0x156612e85588cb3))) (q (q (w 0x1cec31083f911a5 0x2bac38c81730aa6 0x180c3b843f989fa 0xfa42a983c70b86) (w 0xfe446884450c42 0x10941f443f989fa 0x298c17945c39b4a 0x18861698105117e)) (q (w 0x1f3a48fc4cd0f4d 0x2b626284d1015a 0x1e9c05684cd09e1 0x9b426587be9243) (w 0xc92136c921015a 0x2b6056826d099a 0x3bd2136c6d71325 0x36c16982f3066e))))) (q (q (q (q (w 0x1e3a36bc0ad013a 0x6e40d989219cae 0x27406d86d7031e 0x27406d8621015a) (w 0x27605683810cda 0x2b66678a650f65 0x14462888c710d1d 0x188604e81b70f69)) (q (w 0x14f43ee84331c49 0x214c428851f043e 0x25442685ad07fa 0x16bc74c85d10406) (w 0x1eac3e2862f17f2 0x399c0d984d1098a 0x274287842b0cca 0x25401642038d3e))) (q (q (w 0x22428f83fd0b9e 0x80c1cd8eb10522 0x399c5fc85af098a 0x1a7c287842b0cca) (w 0x2a404e81b30f56 0x399c34f81b30f56 0x29aa016c50f013a 0xb43e7809309a2)) (q (w 0xb63e684c50f9a 0xbfa044cb0d1241 0x2a617080959cce 0x1ee2101c1dd0609) (w 0x2a2c1f7834f0752 0x143e47c87bd0f16 0x143c0aa81050f85 0x21e43dc451f91f2)))) (q (q (q (w 0x16bc17e81bf0112 0x1a3c3fe80cf0c76 0x6cc29b86c50856 0x1a7c3d5818f0372) (w 0x1884016809d1cce 0x1a7c29b8a2a8113 0x199464b45cf813a 0x399c34f868f0856)) (q (w 0x1eae28e8f188daf 0x63c0dc81b30a3d 0xff43d585110a3f 0x399c31084cb0dae) (w 0x2742e7842b0cca 0x2243e2802d0d3e 0x16a41ea85348a23 0x240d9861d0282))) (q (q (w 0x117c16085f50016 0x1a7c2eb81ed1556 0x2e134851b07ee 0x132c01686210a3d) (w 0x1f520a0c0890f8a 0x143c2c281ed8f36 0x14f42308433085e 0x2c2e3855d0282)) (q (w 0x33c32281bf077e 0x1a3c2658621060e 0x18e43178e671d32 0x2742e7842b0cce) (w 0x2243e2802d0d3e 0x1602005c5110a36 0x1184217850f1916 0x188426581410a7a)))))) (q (q (q (q (q (w 0x173c21586390c5e 0x1f14016869f013a 0x2c288851b0112 0x6cc19685148283) (w 0x504555818f0372 0xc1c288851b0016 0xc942e780890c42 0xc92005c02d091e)) (q (w 0x43471b402d89a2 0x874329854a8113 0x266c56f88b28283 0x10942f484288367) (w 0xc963cf87c484d3 0xfbc1f48013104d 0xcb607f86b48027 0x2714677803906b1))) (q (q (w 0x36dc37686f7065a 0xde42ea8b688073 0xefe4ed87da86b3 0xfde40e806f103d) (w 0x2bca01cc2d30071 0x3440f44298082 0x18d4236442b8016 0x13243e744618cf6)) (q (w 0x90612087c488db 0x143e3e784cd0fa1 0x2252288c1df0f89 0xefc542451593b6) (w 0x146e14884c90cda 0x146e28d837b1bf1 0x1f3a28fc37b0f1d 0xc1228dc50f0a36)))) (q (q (q (w 0x276c0af8535960e 0x146c11681bf0992 0x1f1402a850f0f9e 0x8b6170830082bf) (w 0x4c42e2451b81ca 0x1f822a5c7c90a7b 0x57c2a5455d818e 0x1114191415f8f9e)) (q (w 0x126423b8e4d12ae 0x14ac4ca840504ba 0x276c45c80cf0c7a 0x62a2a5c50f01de) (w 0x14f440e4581811e 0x14c22d4c4c90b0b 0x173e0c781b516ca 0x173c0b1812b02fd))) (q (q (w 0x19b42d484c9077e 0x14d60f385348b53 0x3c29a80c70fd5 0x49409784ff0ed6) (w 0x4962d481630256 0x147a01ec4550079 0x6ac0da853108ae 0x16a427f8125031e)) (q (w 0x147e0d58d0c824b 0x49428f853d0ab9 0x1f3c0af854b0b52 0x32c43c641258a1e) (w 0x143c3e287d30752 0x1e340a087d682bf 0x143c01e815f0f8a 0x1a7404c83968283))))) (q (q (q (q (w 0x4943ed8e670282 0x50634e83548133 0x5040afcabf0a55 0x4943ed8099036a) (w 0x6d42c043558a1e 0x2a607280a88a6b 0xd522a5c1e70ef1 0x156c346435589ea)) (q (w 0xb7c19989df05fa 0x2b640c284b7097e 0x4bc038808f0a6a 0x2a4733854b001e) (w 0x1f22038c1b50282 0xd5403883339e32 0x4943ed850f0a4e 0x4bc2e280990f9e))) (q (q (w 0x399c3e7854b001e 0x1c609287db0152 0x399c03885571629 0x4943ed8099036a) (w 0x1f3c26487cc80e3 0x1c1c3e9407180e2 0x167c4ed87cd0133 0x149c038804f11be)) (q (w 0x5fc2c241258a1e 0x225419b8c8d0132 0x4940ef809993b6 0x1f3c293804f058e) (w 0x1b12092c50f00e2 0x399c6e5415d82ba 0x1c416381250fb6 0x13c1638098824b)))) (q (q (q (w 0x3c072859b0a4e 0x1c4092807900ea 0x5043ed850f0f9e 0x50203ac50f1832) (w 0x13d41df869d02ba 0x149c038804f00ea 0x4bc64940758a1e 0x2a47338203001e)) (q (w 0x2af432c88e280f3 0x2661d48a0b1a7e 0x399c21888bd1919 0x1f4c27e809881cb) (w 0x39427a87cd0fae 0x4bc2e287c91e32 0x33c075800f006a 0xefc0548e6700f2))) (q (q (w 0x2caa03cc527009e 0x1d40af8079031e 0x1c628787cf00e2 0x1f3c03884cf0fb1) (w 0x1aa404984d880e3 0x32341cc82df0582 0x1c425581ab05fe 0x18ec17f40758fb2)) (q (w 0x21141df867880f3 0x266037883f1082 0x19e427a89750951 0x6fc03584708153) (w 0x3ae0908afe81cb 0x1c2072c0e50f39 0xacc46441258942 0x1f620a0c071025f))))))))) (q (q (q (q (q (q (q (q (w 0x4940a0815d89aa 0x5063ed80710146 0x4940a0846710dd 0x49603887db0146) (w 0x1f5c3ec8bab0421 0x2a43e94141824a 0x6fc04c87fb0c82 0x1f5c3368141060a)) (q (w 0x39204cc071024a 0x1f141cc81b501d6 0x1aa43eb8099034a 0x49433681410ca6) (w 0x5fc1fb4099860a 0x1c472584ab00de 0x26426984d70bf2 0x22f41708c428133))) (q (q (w 0x80c23e8c8d001e 0x105a03cc09900f2 0xe6435280710956 0x2a626980990356) (w 0x396329812f1089 0x3942998dad02c5 0x26403a81ab09aa 0x29c2075c0710152)) (q (w 0x216c42c879d054a 0xf427f852a824b 0x3ac0078127024a 0x1a643ed84d501ca) (w 0xe6405480750042 0x1e43e282ff05c2 0xf603880990356 0xe5203ac4110fd1)))) (q (q (q (w 0xe6203cc2df0582 0x1e43fd40998d46 0x1c4255809909b2 0x31a43e14079807a) (w 0x6d40d580750f1a 0x211a03ac2dd00f2 0x1f6c53c885d0872 0x1e403a80950ff6)) (q (w 0x39c419a407580e2 0x84255846511f6 0x14b204cc7c50ca6 0x1dbc41040a9877e) (w 0x56426a80990152 0x63c03a87290f0a 0xf43ef807100f2 0x6dc353839880eb))) (q (q (w 0x105a01ec03d00ea 0x1c425584d709a6 0xeb405388f280eb 0x1f2422d88af06e6) (w 0x399c3ed83370f1a 0x19da03cc41504e2 0x196c47985b1029e 0xcdc03880791042)) (q (w 0xf403a8e670fb6 0x1e40da858880f3 0x1f5c1a68bba80f3 0x37e203cc03d00f2) (w 0x145203cc0791de6 0x1f6c03a8337009e 0x2292027c03d1cce 0x9c46c688af0616))))) (q (q (q (q (w 0x140427c87c9082a 0x17f402787c5160e 0x399c3ed86530d52 0xf403c839100ea) (w 0x13544ed404f80e2 0x1f6473387db160e 0x32f2027c03d009e 0x13c3e84079884a)) (q (w 0x2f343ea404f80ea 0x105452080710133 0xf602782dd007a 0xf2027cbab0fb5) (w 0x32243e840e59172 0xf406780a301d7 0xf603880e500ea 0x1c605189db1121))) (q (q (w 0x1f5203ac0211c4d 0x1d44ee40e59756 0x8f43e2407593c2 0x49e2028366824b) (w 0x2f7a097c0191dd5 0x50616e833113d2 0x1f420a7c9430f4d 0x133420b41599d22)) (q (w 0x37820d2c4d309ae 0x1f420d5c50b037e 0x6d60d281998332 0x13543f68c730f99) (w 0x3ec0da87f10042 0x6d609887cf0252 0x11cc44f89190df9 0x1f6c03784b10fca)))) (q (q (q (w 0x6d41b787e711e2 0x4c4094812d0246 0x1f42091c2dd01f6 0x17142bf4129834a) (w 0x1c43e7412d9172 0x22e409687d9099e 0x1c609180cf01de 0xc1c0bc81ab0f89)) (q (w 0x63c0b180550342 0x664091812900e2 0xe1c4c64071834a 0x2a840f887c50f4e) (w 0x1c40a78139062a 0x27a432a86868247 0x2894327821909e2 0x92a094c31d062a))) (q (q (w 0x3c32a81411a76 0x4a409e813309e2 0xe0410e889509ea 0x1cf400741298cda) (w 0x4b609e813309e2 0x1f7c007816906b9 0x13c432a873d0a76 0x4b418e86330c9e)) (q (w 0x19543ef412d85ba 0x193c10c84f113d2 0x4a209cc31d062a 0xcdc23581810522) (w 0x50412585b3153a 0x19542b083310fae 0x4cc278800f1756 0xb743ea8139027a)))))) (q (q (q (q (q (w 0xe04336812d0f8a 0x6fc1c382268253 0x7c427886550602 0x4a43c38c51027a) (w 0xb74336812d0f8a 0x1c40ac814f0702 0x2a5a094ce010246 0x53c09487db0c1e)) (q (w 0x4a603887a700e2 0x192401083810281 0x4b6324831d1bfa 0xb409686cd1db1) (w 0x4a43ec84cb0f9e 0x1c40a781590246 0x1c61e18078805b 0x1e640f80930669))) (q (q (w 0x48e22587450e21 0x12a2094c96102e5 0xa7a096c0cf138e 0x25a43e241398752) (w 0x20617380808283 0x23ea0b4c6550f99 0xf43e541738fba 0x7e051801e82f3)) (q (w 0x28a0c0c6710145 0xb7418b41999afe 0x29e2f380a68343 0x25aa0d2c3410401) (w 0xf3c13441ab89fe 0x6de0e38c6c836b 0x5d200bc0d9002d 0x168c3e241758a82)))) (q (q (q (w 0x80615c87c483bf 0x1f12101c2bb0f89 0x7643e2423d857a 0x75e0eb87c483b3) (w 0x1f12125c2ad0f89 0xb1c3e24269858a 0xa7e2d087c484e3 0x1f12156c59f0f89)) (q (w 0xb243e242b98b32 0xac615887c48577 0x1f12157c2af0f89 0x1dc3e2407b80f6) (w 0x1ce03987c480ef 0x1f120eec1dd0f89 0x81c3e24205840a 0x82610487c4840f))) (q (q (w 0x1f12107c20f0f89 0x76c3e2420d841a 0x7860f087c483b7 0x1f12105c20b0f89) (w 0x8dc3e242398472 0x8fe11f87c4846f 0x86211dc23b0f89 0x8740f44219843a)) (q (w 0xaf610e85ac83d3 0x1fa160c21d0b55 0x17f41a7407f843a 0xd1424988f2843b) (w 0xb1e2888566858b 0x225a164c271047d 0x8342c540fd81fa 0xbfe105800e85cf))))) (q (q (q (q (w 0xb9a185c2ad058d 0xfc36542e78c9a 0x272c0628ce90e3e 0xc5219ac06d0392) (w 0x51c401434d841a 0x109c2e9434f9422 0x22bc49d89b306e6 0xdec32d8369081a)) (q (w 0x83415c823a86ab 0x8e01185828477 0x3882094c3c50251 0xcb45314017802e) (w 0x80c03b80b08723 0x273c17f4077810e 0x21e3248e95062a 0x1eea101c2ad0c31))) (q (q (w 0x93a17fc02100ea 0x1f92158c23d0562 0x1cc21e1c83d0a3a 0x14617383dd00a2) (w 0x3e21e7c7391009 0x1b0c4cd8739088e 0x3e6031805b112e 0x4345fe85711389)) (q (w 0x1da424443dd8c4e 0x104619e800101ae 0x12ac40a809302e5 0x28c2218c7db02e7) (w 0x1944804439841a 0x43e37d810f0002 0x3ec39885e71cbd 0x43c6b68ae51dca)))) (q (q (q (w 0x10e43e1830706ea 0xacc3ea8333085a 0xbcc00c81d288b7 0x1c0c19e82d50e3e) (w 0x78411c44658dde 0x82c09f831488cf 0x19e1b4806688e3 0xb5c688803f19f1)) (q (w 0x724602866f02a6 0x54a239c9cb00da 0x227a23ec03b0082 0x7844a644a183ba) (w 0x93a0f0c6830a8a 0x8f412044b1840a 0x12fe288850a896f 0x136610682b9047d))) (q (q (w 0xa5c5d6827d1249 0x7400d88be8a1f 0x23bc19e81b68a2b 0xcf476a41b7917e) (w 0x14d639a83b28a67 0x22ba29dc0731341 0x10bc0b6454b943e 0x10be63d84c282db)) (q (w 0x68620a82050341 0x231a2abc3ab11d1 0xa162e38dbd050a 0x156e0e488ab1611) (w 0xa1615a85910509 0x28f20b6c16d085d 0x268a104c2b90412 0xac42b18c151942))))))) (q (q (q (q (q (q (w 0x231c5d9832f0c6e 0x2072197c2ad0b8e 0x10be416800b001a 0x2bbc19b83a11a6d) (w 0x7a22aec0db118e 0x14442b545718062 0x23b45f54581855a 0x160e439862b08f6)) (q (w 0x161613881a1072d 0x16260ed85c917a5 0x8e4012820f00f9 0x1514288830b0482) (w 0x76c2b2407d8572 0x260c41e458b8ba2 0x82c09f88988b23 0x166e3148e388b33))) (q (q (w 0x4a14cc29907e9 0x364a2cfc0d5092a 0x201c1f745a184aa 0x127424d801508ee) (w 0x5606e8515117e 0x8dc11f85110b49 0x36dc1c886ec81bb 0x74c3788770847f)) (q (w 0x16962728da28b47 0x8fa2cac5a30b29 0x8fe4c9887f05a6 0x245a02fc05f146d) (w 0x230455e45a39c82 0x29840a845a98a2a 0x75e0eb84b68b57 0x22fc29983451a31)))) (q (q (q (w 0x11dc40344b791de 0x346a2d6cd3f093a 0xea410b45b3841a 0x1be4014828e842f) (w 0x331c55d86b7088e 0x219c24d8c6308f2 0x8fa014c2d31536 0x27640148549002a)) (q (w 0xa63e082eb10e2 0x261c20c880d0609 0x1a0c28885650ace 0x1064614428f8a8a) (w 0x173e0fd869685d7 0x2bca2e8c3cd1321 0xa2410c45d3968e 0x186630187668baf))) (q (q (w 0x111c02e83c707d9 0xbc424a82208c3b 0xcf432f89d48443 0x1aec19487048c43) (w 0x3fc209462f8c22 0x1072319c98d0e4a 0x1076392898d01fe 0x1c9420e8adb0529)) (q (w 0x28e41b8897a883b 0x18f602e82288c6b 0x19a2322c593130d 0x109c615465f85be) (w 0x199e036844707da 0x4fc27481691221 0x1bb4665466985ba 0x19c648a832d0292))))) (q (q (q (q (w 0x143c2d88d9b0769 0x12e02585d6876b 0x143e6cd84ef0ce5 0x175e40d803d0f5d) (w 0x220c01b806d000d 0x8ac16980c30c22 0x18440618413138a 0x13fc44182d30c42)) (q (w 0x19d42818ba0800f 0xb4c06144138cee 0x19dc12e86728cf3 0x1a1e467870484bb) (w 0xd941af8341012d 0xd9609d83d686bf 0x542154c0690551 0x55c031887d11fe))) (q (q (w 0x14c02480dc87af 0x225c1f5404987be 0x37602a823680a7 0x35a211bcadb1389) (w 0x3a0a1efc2450646 0x37a235ac06d1a3e 0x1d5414d80ff0d7e 0x23b40cf86b5139a)) (q (w 0x1b5439c46c585a6 0x9e45668a028d97 0x2cd457b832104b2 0x3a0c1518ab9131a) (w 0x1b5648e87ca8d9b 0x11141f3c3e7161d 0x51427046d78a5e 0x58e09881628ddf)))) (q (q (q (w 0x18a408a83cd1781 0x125412982f10c4a 0xcfc43e838b18c2 0x1e041fa852d1c7e) (w 0x2c1429784450e82 0x396c47746f79706 0x2d471c46fd917e 0x3a043ed47118d76)) (q (w 0x6ac3d3878d0f96 0x14b437b8457088a 0x6ae59585fd0a5e 0x18c02d8b830dad) (w 0x1f340d58ccf02ae 0xe24617868e8357 0x37146be46d7866e 0xa663a086d70532))) (q (q (w 0x8c236bc13d0f51 0x1cbc1bf47298642 0x1cbe1e5872918ae 0xfbc1d583a9047d) (w 0x14a427f8a630296 0x264c43f82d3033e 0x12744ab8556847f 0x13fc08c45578c22)) (q (w 0x1d561028a8c8e7b 0x1f5c14c85e51af1 0xe0429386530d62 0x25bc349429986c6) (w 0x1dc619f8c3a8edf 0xa643ea82bb09b1 0x14a427b84fd143e 0x1ec4a987db09ea)))))) (q (q (q (q (q (w 0xd8c29381590376 0xe1416c42998ede 0x58c06787710532 0x1f24095807b0c9e) (w 0x149c48e81590376 0x16cc3ea412b831e 0x4c45de87d71ba6 0x6ee1df87a70f96)) (q (w 0x2c4013890d01ed 0x193c098807b02c6 0x1b5413487a7004f 0x14ac221818f0242) (w 0x20dc15d802680f7 0x2a342ed40278f2e 0x80403b8a85072a 0xb8c102800f049e))) (q (q (w 0x15a42388d1b05ca 0x1ec22b8443004e 0x63c0dd852b08aa 0x1e9c0d5812b0f92) (w 0x9e29386530dde 0x147c3e1407786d2 0x12541f7837b00aa 0x1e9c3e5873d019e)) (q (w 0x6ac01380770a52 0x1f5c78687da80f7 0xdec13887c3150a 0x63c29584550fae) (w 0x9c03b807b0f96 0x155a03bc7a70356 0x26a411f89d904b2 0xb4c03b8ccf10fe)))) (q (q (q (w 0x9e3e681ab004e 0xfd424b859f0935 0xffc1e280651576 0xef458083e907de) (w 0x15942b180310742 0xc9c27b84ea80cb 0xd9c57a8abb0cc6 0x88c1f783a30756)) (q (w 0x19429f85e10aee 0x299c4328d710b5e 0x15242e885df0bc6 0x32043c9406588aa) (w 0x393441b87ef12ba 0xcdc063895311b6 0x19203bc4ff112a 0x1dc3ed40658cda))) (q (q (w 0x149c32980650d52 0x1f5c32982c10faa 0x34543e94065804e 0x19601380650faa) (w 0x68c03dc6eb07e9 0x3de16888e68163 0x2222090c61d0c31 0x315c27b84fd0b3e)) (q (w 0x315a095c5e51a6a 0x1c2c382811b0242 0xdd429583cb1b16 0x39cc115411b88aa) (w 0x398c0358a670782 0x167c6cc4121854a 0x379c0958c2a82c7 0x1f2c03b854908aa))))) (q (q (q (q (w 0x4ae29386530d62 0x46c1ab826b0f85 0x46e12883810fb6 0x194c33686a900ed) (w 0x46c39840778a4e 0x4ac270811b8262 0x149c32983710f1a 0x9c03280770f92)) (q (w 0x1e3408d86b08257 0x1f4c09087a70ab6 0x1f6c09582bd0626 0x149c32987c900ee) (w 0x1963eb8065004e 0x17a450f816318ad 0x361a08dc4fd09ee 0x1dbc1c286250442))) (q (q (w 0xd8c294811b0d26 0x173c0d4411b8dee 0x4863a0899b0526 0x5942e781a90db9) (w 0x11dc33084eb070e 0xd8c295844d0242 0x46c30888db0dee 0x47405f412186de)) (q (w 0x9f431286970656 0x4540b588d31196 0x1cec0b38d990ede 0x1b6c2cf87810526) (w 0x315c3a087190dc2 0xd8c27e84f706de 0x3b2a05fc6f70a52 0x1b7c35d811d02ce)))) (q (q (q (w 0xeac248805d0d82 0xfa41f687090e0a 0x36643b784270bda 0xe143018e54823b) (w 0x23441e3862506da 0x2fc08e849507d2 0x13dc37b83630a52 0xdf446540bf86de)) (q (w 0xfe42ac8764823b 0x13dc27f83a90306 0x46c56180be8257 0x193c0988318817f) (w 0x46c2ae87a68237 0x2fc3e5869d192a 0x1f2409587d30b8e 0x12ac01384f5077e))) (q (q (w 0x26fa05fc0650bfa 0x125c0f4862304a2 0x36c42dd83a10062 0x1f4c2e381210faa) (w 0x10ec2fe89530fb6 0x9c05f806511b6 0x63c5de87ca8063 0x17043ed411b8a5a)) (q (w 0xc421d85fd0236 0xc60138065017e 0x70436181f70c79 0x13f427b8c5318ae) (w 0x17430186e680cb 0x11145bf83ef0346 0x35424a8cb100ca 0x220c1bd873d01b6)))))))) (q (q (q (q (q (q (q (w 0x19622b852a80bb 0x9c018836900b9 0x235c59d869680bb 0x1f5448981f90382) (w 0x1a745b58285066e 0x1e341b987cb06f2 0x175459d8006817f 0xdcc03280bf0fb6)) (q (w 0x1f0c69a843b0fa6 0x18441b4837b02be 0xc4255805d06f2 0x2ab45d04007804e) (w 0xa5c53340318186 0x397417a405d8bce 0xecc468406585e6 0x1dd40e383230e6e))) (q (q (w 0xcf4273871f155a 0x196c12282d51ad2 0x12c205fc4f90a02 0xc6418a825105c6) (w 0x46e09886d681ab 0x18dc2fa80e707f9 0x80a073c61f0c2e 0x191c0a041218b8e)) (q (w 0x133c0ac8afe8257 0x1f6409585270fae 0x57e34185648263 0xefa0b1c29f0cad) (w 0x4c609887d9098e 0x202a06ac0d51af9 0x2e2c3ec41658a46 0x60e10887d882cf)))) (q (q (q (w 0x18dc60a85710ac5 0x1a542ce85c71766 0x299474287a68353 0x4c43ec8167099e) (w 0x59e2d285068263 0xfea0d5c3ab0b29 0x302098c7d90262 0x13d424684c70352)) (q (w 0x191c09887cb0282 0x6a61df87d08183 0x39a060c4c70182 0x3a0a073cbb30b8e) (w 0x81418a41bb832a 0xabc70441e9924e 0x84608c87c88407 0x1fe2110c1bb0f85))) (q (q (w 0x2abc64a878d0b5e 0x1f5c108869910d6 0x36c110866d09ea 0x30426387cb0f9a) (w 0x1a6432381630262 0x3532060c1310f96 0x154c2d7868f066e 0x1f4c3ea85410752)) (q (w 0x8427a80c10f9a 0x4c426387cb0d32 0xdda060c7d10f4e 0x131c0d44131868a) (w 0xf3455840c18182 0x3043ec41a9878a 0x39e33280e68183 0x3a108c01d0765))))) (q (q (q (q (w 0x120c3258c1303c2 0x88e3258c128443 0xecc10880d705e9 0x3c6258466847f) (w 0xf6c18d858707aa 0x193c2a2820d05ce 0x9ae1d58816848b 0x302122c6830489)) (q (w 0x1d43ec40c182e2 0x269a060c0c102e3 0x20475d824f0122 0x15140f0858b001e) (w 0xe5a048c2690d06 0x9f609e83150eaa 0x8aa142c33d05d1 0x10c1f642939676))) (q (q (w 0x3fc44289928533 0x270419e872513b2 0x12c47342af81b6 0x12e4fe88870c82) (w 0xa9467542bd8316 0x2b44ab87cc854b 0x1a640b184c70fa6 0x1942160c7cb0c8e)) (q (w 0x24d43eb42e586e6 0x30416081590fa2 0x1f52160c7d90996 0x1f5c3ec8021009e) (w 0xb4c032404f8582 0x2b240dd8eb68583 0x131c3e680db126a 0xcdc123886a85d3)))) (q (q (q (w 0xabc4e08825048f 0x20d443687ed0f42 0x20aa157c0db0042 0x1e9416082d9048e) (w 0xabc2f1883b0fe6 0x115406d81bb1592 0x2b2417482af1756 0x1f3406d8ab50376)) (q (w 0xaf20ddc7a7098e 0x9d41154247827a 0x6ec3eb41f583ea 0x7e413641bb87f6) (w 0xabe0fd857a84db 0x1f6406081bb009d 0x20fc3bf8956809f 0x1f64267804e8377))) (q (q (w 0x9b61368840809f 0xaf632387850f95 0x9042b5840f1b21 0x92411e85c903b6) (w 0xb6609587da83b7 0x131c3d389590f99 0x13c15e82d90fa6 0x6ec42b42d98fb2)) (q (w 0xaf416c84c70996 0x6ee3ec804f0182 0x86e11c821b0481 0xbfc430867f1085) (w 0x9b43dc42bd8042 0x19c68a87b284db 0x1f62033c2bd04da 0x98c3e9426d898e)))))) (q (q (q (q (q (w 0x1ecc532895684c7 0x1e1215ec7d304c6 0x131c2fe80670c8e 0xaf43c887c880cf) (w 0x6ec06084c700ce 0x19e3e587d9009e 0x76c3f9813d03d1 0x191c010882b13a6)) (q (w 0xda409588f50b3a 0x25443ed41bb898e 0x131c0dd883f0282 0x6ee3d384cb0c8e) (w 0x131c0dd8ccf1d09 0x21220ddc7a707f6 0x255c43341db91ea 0x4ac0ed8d1301b6))) (q (q (w 0x20fa0edc1bb098e 0x4ac3ed89510996 0x4ae3d381db098e 0x9b409581bb04c5) (w 0x19c06087d9009e 0x13e3ec80750f4e 0x161c12485f700a1 0x1a0c326820d011a)) (q (w 0x8740d340518a8a 0x14cc083837e80cf 0x2fac06b834711de 0x23638d872b081a) (w 0x306651840d0e4d 0x163c1fa811302a1 0x15140af412b96da 0x161a0ddc5af02bf)))) (q (q (q (w 0x76e2a2820d0d06 0x3a0a0f4c1cd1225 0x354422683f50226 0x67c5bf8b6d0a5e) (w 0x22542f986748493 0x96c0d542bd8cb6 0x6944728d4d05ee 0x229445741ab8682)) (q (w 0xb661068e5884b7 0xe4c125838d11a9 0xc4e100824e85d3 0x1762193c5a11b15) (w 0x80612085650402 0x1f3a195c02104cd 0x1f64010804f04ce 0x1d603a87bc84cf))) (q (q (w 0x177c7088e7f1451 0x343e443678546 0x84e10987d486e3 0x14bc3a282c30449) (w 0x13e02787ce844b 0xb0e458839f1891 0x13c30380a51115 0x22043e4826704e2)) (q (w 0x2963ec826703be 0x29441a8cb71035 0x77c440804f0042 0x1f644cc87d904ce) (w 0xdde1b480a584ce 0x1f22073c0e71765 0x77c440837786ee 0xa341bfc7d904ce))))) (q (q (q (q (w 0x21a146c7d904ce 0xc6435f863b0022 0x4ac07d810101aa 0x14b43a28b6d0a02) (w 0x46324802110b2 0x3560a880fb1875 0x93c0ec80250481 0x81404384a90562)) (q (w 0xc5431d864105c6 0x33c4fa80fb0632 0x77c29684f501aa 0xa3400883410c92) (w 0xdfc13386a106ee 0x1f4402787d9014a 0x1f64133837f0d42 0x21e06d81aa8023))) (q (q (w 0x99c2fe80110f9a 0x564146865b014a 0xdfc35080a5028a 0x1f52008c7d904ce) (w 0x1f64010804f050e 0xd1439340a58022 0x29f206ac2f3067a 0x2e9407d8af114ea)) (q (w 0x1e445de818f02aa 0x4449e806d014a 0x1f2c13387d9009e 0x2ea40aa412b8306) (w 0x5660368a7d03e2 0x63c0ce82cb0f19 0x1a8c3c887d302b2 0x4405282670fb2)))) (q (q (q (w 0x24f406a4159809e 0x17a411281470bd6 0xc1c25a8f1b115e 0x4ac0ac883b0792) (w 0x60c0278011014a 0x3a8a052c7d9134a 0x440c180a50492 0x6043e64011809e)) (q (w 0x443e640a5833e 0x446e381828023 0x460b887a7009e 0x1e3402a81350121) (w 0x2af41108223141e 0x159c1d081650e26 0xdec34185450f86 0x120c3eb87cb0faa))) (q (q (w 0x1f4c3e887db009f 0x94c0598cd08123 0x261430582210076 0xe842d78165157a) (w 0xdec2b385650f52 0x1ee422a86830a8a 0x2443de87bb0f6e 0x6fc169865309be)) (q (w 0x23ca048c0111226 0xde468c40b38376 0x2441b985d501ab 0xb4c48982f30032) (w 0x1aec14c83108123 0xde43828adb112e 0x4ae169837308aa 0x34448980190fae))))))) (q (q (q (q (q (w 0x246a0acc2d305e6 0x13e405085510e86 0x2254479865b0a02 0x5620b8c91305a6) (w 0x1f440488913039a 0xdcc06a40918f4e 0x39440c540d58b52 0x1e8c09a8081035e)) (q (w 0xe840b287130442 0x1a0c2a285670b16 0x21a442888370fde 0x9640df837b01aa) (w 0x4aa0acc2d305ea 0x34406b84550b42 0x5640c1c7d70257 0x168406a82f482b3))) (q (q (w 0x21c4095c4550256 0x34120acc2d302b2 0x23440b5418b8c0e 0x1d243c185150c5a) (w 0x1c1438584b701aa 0xbd432d83790baa 0x10c40240d585a6 0x2b6c44b83110357)) (q (w 0x34438287350d76 0xcf41bc80d501ae 0xb4c0c581590baa 0x4ac43140d5891e) (w 0x3563e882d301aa 0xcb438e83210691 0x8da095c25914c6 0xde414281599152)))) (q (q (q (w 0x318c12c812b067a 0x4ae16989d905ea 0x1c1206ac0d50306 0x3543e8415982b2) (w 0x194c27080910f4e 0x2e5a048c3690022 0x11541b985df1ae2 0x344489801906f2)) (q (w 0x3563eb82d305e6 0x2eac22a8373064d 0xda406a87d706f2 0xfc45d5811881ab) (w 0xdcc0fe83790e0a 0x9546b741198bbe 0x24406a87d08307 0x1cb439340918f4e))) (q (q (w 0x2234153860a81ab 0x11544698af30aa2 0x62e35b873b0e1e 0x5cc415843910d9) (w 0x62c56341bb8022 0xbcc06882f10032 0x18b40ad84808317 0x7360e986ed0a86)) (q (w 0x18b4153815b1685 0xe942a8854f0c16 0x2af41f68041111a 0x734396818b00b6) (w 0xbc4179801901a2 0x35433182d50462 0x1404046415b88aa 0x56c69a81bb075a))))) (q (q (q (w 0x115406a866317ce 0x76a046c4550796 0x1f543e987c90c9a 0x56c2da855482b7) (w 0x177444d82f10c52 0x23622a808d1ae2 0x62e02d847d07d9 0x1cb419083cb0e4d)) (q (w 0x23622a808d0b42 0x55a0ddc13d0699 0x37617a81bf01ba 0x236048808d0fad) (w 0x232028c24500a1 0x16c1f6408d9392 0x198c50041d9879a 0x177c6b883cb01aa))) (w 0x2344e487d708aa 0x8d8122 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,7933054781343073476661),(5,139103321989175),(6,139103321989303),(8,983093),(9,1842016232623218706),(10,4575301483770797268997),(11,382844454790438917),(15,68177841938519),(16,2040039),(17,7932924201697455186054),(19,7933054781343073214504),(20,23021394106329102910432837386457520526392350384168),(21,14228693133),(22,100609676443681),(23,37782141857665005685907481),(24,20771459333908819869865572055300554793),(25,17593863946245),(28,252569994295902161458660843524),(30,12953264180),(34,12282044551),(36,614090803521155618943298601000),(37,569519521387187736220951240745),(38,562985690569449504),(39,23112671041454596913579837691978280077828565565465),(40,1080990919531356200),(41,1787967539536666642),(43,62127104729095),(44,216195324518277127),(46,62128916914217),(47,62126970511365),(50,4575080789796534468628),(51,5841948053326339200192088297971742),(55,8120885333),(56,8117526740525082402895),(57,79723788034088),(58,136905304703000),(59,72540161407885064800739369),(60,1139528365683712054),(61,158885470650444),(62,596756922851037540202156818472),(63,684622468900487209),(64,1139516821147476115),(65,127008962437172),(66,563017027187785773),(67,309521886191296829131560648729),(68,508963388580618265),(70,72543814002823245592854553),(73,139102516093015),(74,1139516820543406132),(75,309503145848709327832360493081),(76,15436537943),(77,139100905013300),(78,1139534413735321653),(80,37782953708079925550268453),(81,8322211925),(82,954816453155495961),(83,4612194986215491715130),(84,138552692973600),(86,116558433525781),(88,222852783929044282474708008976),(89,8523427176536823267368),(91,15101239382),(92,1751951388109856789),(93,8892393620597372223599),(95,309518863323381509590119522345),(96,309512516093763032629580759065),(97,562979093835259945),(98,454892702577008665),(99,68725986992159),(100,14429905043),(101,14161494171),(102,563000535251583022),(110,435805066205547937662203273236),(111,1044961021926613044),(114,15436062833),(115,633901773564580930594052374703),(116,117107988783156),(117,1008875041846894612),(118,4685749185468232741331510697033750),(119,117108257234996),(120,117107988668468),(122,8892375605649576943782),(123,968374536339898419),(124,2292159900424426170606615120723977),(126,1787946096174227465),(129,1787946096174227460),(132,463901001746030617),(135,119989651124385840290406431),(136,309501634506904309066553769988),(137,1842001386330562566),(138,1648384541343924302),(139,391843407506776071),(140,34155954721653074631688217),(141,968374535332282392),(142,3320765255823988719647),(144,76473450493251442659688488),(145,309521885637853974523158036512),(146,1044926384022028328),(147,37480722248666069948809260),(148,31133566480224592909615108),(149,2069055862805469894396327862935572),(150,9335011883480209981461),(151,3099219650765100589062),(152,562979093499682836),(156,77380587498685013277712409),(160,1139547611433148456),(161,7895918115861831000198),(166,360325355799781397),(167,86871619674145),(172,16948833462204113462208488191410880516),(173,1071912793118523432),(174,14295441528),(175,1062976521021718568),(176,7583981647),(177,1153058410315161640),(178,8449613206687674048671),(179,105181121540408564450426930),(180,81922609545268),(181,1648379043114541134),(182,42540285934638239735802494555430191254),(183,15053106167432971141196),(184,2535551293664018793779729302724626),(185,9334737114967692730421),(186,463926289104052231),(188,10268180532),(189,77380587633869974691758132),(191,116558836432951),(192,53332153114656),(193,62129789444141),(195,68916594002295811442384937),(196,16711852056),(197,43982142996487),(203,60478978252825),(204,67076048461901),(208,9076667382909312073768),(210,563009331411722260),(212,31133160611322576867893269),(213,97926681115923514774315012),(214,68177841881135),(217,2271877492634384626566694634569744),(218,68726389661775),(219,309511305987302251089151295506),(221,1040449723704795176),(230,11145087458782325215402816682407229950603907186692),(231,9187302805302613418071),(232,88255311515560969450618884),(235,8892375573758436868136),(236,56630217744391),(238,90718635196456),(239,136905372803112),(240,1040457422299242536),(241,9335083949869669654580),(242,959370085729984564),(243,125905155432500),(244,454896551404675117),(245,255033179546553311831286497284),(246,1035858153616736281),(247,56630687506439),(250,56628003282952),(256,41875550220003123967808216567165026344),(257,52896408282395678191190056),(258,100617059360808),(259,96218475716648),(260,9076883578784056729640),(261,100616522227752),(262,127005875298344),(263,127004801294376),(264,11953940565911115702309),(265,126456119042135),(267,563012082606972981),(268,1035923583015108649),(269,70126183859674299409661992),(270,1117018609252900881),(271,508966138433806377),(273,8523395679382683246727),(278,90169886793780),(279,30830818381368988665118745),(281,55530035027973),(282,123709689569425),(284,1044931881714614312),(285,72846303851798961427906600),(286,132503030833192),(287,802215371701812099755593318425),(288,1044931881580167208),(289,1031441424602669108),(291,69521425950584440523841577),(293,106114751782952),(299,563003284097769497),(301,37783064393046317899284526),(302,68727664771117),(303,14363033724),(304,26297235877333742808776708),(305,1026937266830123033),(306,103908211294240),(308,106114751537192),(309,46734613094405),(310,14430150776),(311,1085494519158989007),(312,132504104607784),(313,16948752297899146146178560586592354308),(315,2089338270595290063989420543066116),(317,5963337929943838180897872756670470),(318,633901772605174573083967873064),(319,475422778704764485921533329460),(322,1783494176009527342),(327,72544072604080680148041768),(329,2271788349465137299205109686861832),(330,1783487578738401321),(335,136904835899432),(338,508963389251592209),(340,277313379838514095941587451913),(342,132506789388328),(343,495452588557541383),(345,7584145495),(346,1139543212245393585),(347,5838675987),(348,132506789404712),(349,132503030603816),(350,4612118413475276505148),(351,69822587372734632724447377),(352,4575080790896247422996),(353,463918594066161686),(354,562979093499682824),(355,8560320698773867495464),(356,8892375584755567099944),(358,170161456459304729067118863106752651837484),(359,47832447131655),(364,72846340961463739788476456),(365,125352715100252),(366,12282388532),(367,12550823988),(368,12013690932),(370,279807697290302656838843564048),(371,8560329705973257527336),(372,9335043399329806295080),(373,1135039063399112893),(380,7859258839083149664308),(381,1080990367291727936),(382,103366039732276),(383,16710942744),(384,97867541938228),(385,846774597487591476),(386,103365100077108),(389,8892362092100639424552),(393,869296994543583272),(394,12282282134),(397,118209782268051),(398,135252212367412),(399,4612122899480167415840),(401,33853944789827131569438764),(402,1031427681042202664),(404,68725651234869),(405,16712073303),(407,633901773564567417596147302440),(408,103366039478324),(409,1491102),(410,309515537153829871254816047108),(413,309519165702423879936184533068),(417,1117010369560707136),(419,29138736037893),(421,4575067281746565644332),(423,37782658352987170354241561),(424,139100906020916),(425,106115557072948),(426,37783064393050166793789465),(428,222109737869365),(429,88514981249040),(431,4611978782643293855769),(432,30226466282644251840389124),(434,74357129229057803783757959),(435,307043285697658103481388859433),(437,454917993894682649),(440,139103321989174),(455,6510190624),(456,7890164364295306433560184872968196),(462,33538796060716),(467,4612185974616713781292),(471,1319610221861216265),(472,1324114921134669864),(474,2535603291981925487562397982302249),(475,16711868440),(476,563012082607071285),(479,138552692973661),(481,8302039252440206442526),(485,7583957039),(487,15052993570293917220868),(488,495452589698260999),(491,2398315437956758970388),(492,8412152194057900466201),(493,8560329705974398378119),(494,3800475183379724541977),(495,309518863434048459936100737077),(496,47834259398725),(497,8389238854),(499,210474290304396203039729434628),(506,224306412503116),(507,963886880704634934),(513,4575211414528975315022),(518,1024047),(520,309519164152703698768664666117),(521,2535603291679657116643798167175212),(522,106115557081140),(523,16644751572),(525,563012082606972980),(526,20771479556892768090213700853664260100),(527,1463717709329129476),(528,563000535318700052),(529,56630687965263),(530,8389271631),(532,25994524802583868108587012),(533,1139534415145738326),(534,7584014415),(535,1139534415010627648),(536,5608368711288796930101),(538,62129319632937),(539,53332153114679),(540,127005874642984),(542,7822284231713457963063),(543,3800470679780029833225),(544,563003285440045087),(548,247727118711201797),(549,67076719501344),(553,1121528263039909912),(557,86869002608693),(560,75263528301716518506364980),(561,238713322386694149),(562,118781573913544846685339688),(566,14295441494),(567,563017029201076269),(568,118209782013992),(569,30527369432344319551021076),(574,39034340671495),(578,103366375022644),(579,30829305680793252013326340),(580,37783101092859337825787910),(585,490921499461754888),(591,1085491218207727668),(592,7859137218253643218984),(593,16979533911),(598,508963385963290661),(601,67625804152854),(603,309515234996215998633901981700),(604,562985691106353184),(605,1121501866774675520),(606,563012082338209833),(607,1031424929914322984),(608,563017031214538760),(622,563003285909700633),(627,110016861775403971802210345),(628,118209782145156),(630,8892375604550803234868),(631,3542193746401240399948),(632,14363033721),(633,103366375276596),(645,100616321007668),(647,2535603291982183769008725134245959),(648,125905154768936),(649,609133602644441458769033109512),(650,37936842579973),(651,1139533859148005463),(652,391835709717291015),(653,90170222338100),(658,25994118969711746852528148),(665,68723436593172),(666,14647165200672710238212),(668,562985691106394148),(669,53198639737299335484858408),(670,118209782161460),(673,213861857525859),(675,9224480048822248685746),(677,4612149938672131063852),(678,139100905914420),(683,227806658857729833640933883910),(684,55529901105197),(687,15101255764),(688,1031422181135917108),(702,1139543211641413806),(703,14362288213),(704,8892393618947298459688),(705,31133049939868082644525081),(706,77380329338894157630308392),(708,1085494519158644776),(709,9335097462319832473640),(710,68726255362056),(712,7896161280000776200217),(713,124807187562548),(715,124805576818740),(716,968374534258720808),(717,722987209740900535980469157892),(720,62127776178221),(721,20771215885573058553222540666046054425),(722,53882311630898),(723,29139474259987),(724,508960087898234885),(725,14646962521644095184916),(726,37480869827124459819532308),(733,1139543212379906212),(737,8389255236),(738,118209782136884),(742,139102583955577),(743,56628070391815),(745,255045269948452086596138844164),(746,68723168157741),(747,819690320177823768),(752,62129319985231),(759,463918594938707993),(760,1139516820879081524),(764,103366375145524),(774,2535581003922877761965156278419502),(775,118209782210612),(776,50583239565331),(777,126457864577158),(784,563003285439995957),(791,309512818251381413798393987076),(792,1139547611097506005),(793,1724148433979634680917343143665668),(794,55010589413484955921883153),(801,106115556671540),(802,70126147101300737210228788),(808,279807697290302658488111005712),(810,117107988676660),(812,9335043396577402855492),(814,1121531563320606913),(815,9076816018191838306356),(819,508950192964575257),(820,69218936119666560752844852),(821,1153027618150424628),(823,55528894136325),(824,247604632505741808273891450901),(828,562980193548214313),(829,136901479686196),(832,7933059301438864654366),(833,128108608659496),(834,15906611325),(835,143617668984422439949571260420),(836,1002760449472315026431040233493),(837,77380587354569826074599492),(840,61029472682034),(855,84122639843380),(857,213856219611140),(858,2398315446753523138585),(860,222855504085979434330626260996),(861,218254266122244),(862,21460573363691889757585447),(863,222652312633348),(864,3318039),(865,224851335888900),(866,3578961114515558965273),(867,968374537145335967),(868,1783494178157273166),(869,2662677),(870,279794095915497704990508728326),(871,1824004580007124998),(872,3252501),(873,53332153065480),(876,1153060608666992819),(884,3318049),(888,3252517),(890,3350821),(893,3252519),(894,37479061852533957752897556),(895,3350823),(896,14646976032994075500562),(897,216057927548972),(898,217707194990636),(899,563005484933226548),(900,222105241501740),(901,224854020571180),(902,3099363781346339233798),(904,65968862002038371337840084454058541060),(905,53330877554705),(906,2662705),(907,3350833),(908,216060075294796),(911,68723436593188),(912,1567320846489067599),(913,27204041017110589860069415),(914,382835108136296470),(915,2361444479903111413790),(916,46733204037657),(919,153823748624187644718082517921741058326553),(920,127005875339414),(922,3252549),(923,3318085),(928,222657145061452),(929,14647120165776485146642),(930,68725987041312),(931,27204004159657838140555282),(932,218259904036963),(933,135802303840308),(935,3318097),(936,216060880781411),(937,222108194734179),(939,68723033874452),(940,8389533775),(941,118209782267955),(942,3318109),(944,1769943792292634630),(945,1031424930250530868),(947,18135842856281024290144260),(948,18135842856281025699545094),(949,563005485268770868),(951,495431696695697428),(953,68725986926624),(964,250093509938992619872183500836),(968,1121528813735911607),(973,463901000940683289),(982,59927746158624),(995,71335183677961887726084121),(1006,1139537163924217958),(1018,30238717452295),(1019,9113736533434378256436),(1023,558481542260047916),(1024,4787215711312250152694669764755508),(1026,11953940565910712549380),(1028,252565763055637102942576877574),(1031,29140346839060),(1032,9076622271586358206472),(1033,77379554490082913703403580),(1036,562985691106377760),(1052,6912786479),(1074,62129789829217),(1077,1121514516997619871),(1082,56630687973455),(1083,563012081197359145),(1085,117110606028852),(1086,292763115857379348),(1087,382838957366747161),(1088,140754200363191),(1089,382836208453361669),(1091,8191322758108935544991),(1094,53327991848977),(1095,5838888982),(1097,9335083923479846879284),(1098,8389361724),(1099,218254735982601),(1101,62127776047141),(1102,47833453682713),(1104,1139547607875715124),(1105,9297884160865784561694),(1106,33854018585810625662386222),(1107,9298172445675748294686),(1108,30829748429675369062522886),(1110,35738087759892),(1111,1024110),(1114,51132458631176),(1115,463924641380319239),(1117,1085494519158644788),(1119,30240126828564),(1121,846732261457567796),(1122,53331682910233),(1123,9445872508951536042172),(1124,116556286443604),(1125,3320765255823988736044),(1126,8389255176),(1128,67076719501380),(1129,12027736550504988786756),(1131,2029380561430772858886),(1132,123614657439076978249580550),(1134,9076870067983295496291),(1136,56631627382820),(1141,100615582834820),(1142,238718270792998917),(1143,32989040254996),(1145,8389492796),(1147,10847149433936289382440),(1148,83572547723273),(1150,562979093499682854),(1152,727939572700690847966047551493),(1153,1040449723704950919),(1154,33852284380175972342005776),(1155,1967616584337292349532083813761030),(1156,309510702373046261654355296300),(1157,309519165112046997085994041390),(1159,30830929201459865328386116),(1161,32989040255012),(1162,22542538678277),(1167,15101255704),(1173,8389492828),(1176,1026926273861558336),(1177,1153027619291398205),(1179,43985163067417),(1180,508960088904769561),(1187,1153058409374597174),(1188,131945757810729),(1201,633901471333126026384050061423),(1202,1044962119425245271),(1208,68726255534125),(1209,38487470710809),(1212,17531416839961858464342022),(1214,68727664648261),(1215,14647097623035779424273),(1219,8560320698774942154901),(1221,1491009),(1222,26391030841369),(1223,3320765255823183413279),(1225,382836208453320729),(1229,217709342736460),(1231,55531042111558),(1234,16711852128),(1239,1139547611433074881),(1240,105559626096665),(1241,68727664812109),(1243,309519165296523446122929643561),(1244,869298093987979409),(1246,819741999438700567),(1247,4501510013223724130348),(1250,30240126844950),(1251,139103053717710),(1252,131947905425433),(1253,454892702174330905),(1254,22542136057878),(1255,9224480046622218576019),(1256,1572919),(1258,563017030140862524),(1259,33854018585804027250196524),(1260,30238247649287),(1265,563017031214342189),(1266,17044108132369),(1267,9076816017641746686098),(1271,1787976885586771972),(1272,4612235519709501988897),(1274,6912925718),(1275,495452589698629654),(1277,74356760150043545639755908),(1278,15436669071),(1279,62127104794641),(1280,8188207207),(1281,30829748465705265861550086),(1286,56631627014151),(1287,88521356869648),(1289,62129319895078),(1290,60480052568102),(1291,117106310848599),(1292,1107994922022486151),(1295,4095641104608263618604),(1296,6912925734),(1299,25389360857959355314749446),(1300,62129655570480),(1302,1648379043114606670),(1303,76473450434700800018342033),(1305,563012082606833700),(1309,1153027619224346784),(1312,127005875388591),(1313,436884902009765913),(1318,9445872513900143747260),(1319,56630687973398),(1321,9076843046387410083975),(1325,8892371100950437871782),(1326,123153691615264),(1327,4612122917074501034037),(1332,60480052453414),(1339,7933045821429597528223),(1344,1153054008711315508),(1345,1085491218207735860),(1347,1153045212618424479),(1353,1139533865389334624),(1357,1135032458745126981),(1361,56630687555609),(1362,1153027620096696465),(1364,1819522976518250549),(1366,454896551270432809),(1367,1153060605781074065),(1372,508942496047636512),(1373,3136320334185749331972),(1374,62128917086216),(1376,382841706414252057),(1382,31131979875570177766735876),(1386,3099287203109908037636),(1389,1787959290313760772),(1390,454889953395154949),(1391,33853465129440271045066768),(1394,901211),(1395,990910129817288852),(1398,13221855373),(1401,25993897505195122300600324),(1407,7584096288),(1419,968361341193601156),(1420,4575211414528975290444),(1421,68726255534157),(1422,122609976574111),(1423,68726255476821),(1424,454910296977645593),(1428,2361457992901419450412),(1430,68727060865084),(1431,9298185950420471021628),(1434,26391030824985),(1437,33852284393686771224117264),(1442,504459239197163524),(1443,56631425687559),(1444,68726255427661),(1445,382828510462550021),(1446,59380540940324),(1450,562996686625349657),(1451,59380540940356),(1454,55531578957860),(1457,1157557610485874752),(1463,9445872508951535780027),(1471,6510207008),(1478,9076798001593969721415),(1480,126447528517671),(1483,2089231806845254059076751080964100),(1485,463924644199129120),(1486,14027382852),(1487,563017030878896181),(1488,33853944789819433645621292),(1491,6509764625),(1493,8389533799),(1502,139104395731104),(1508,508960090381033489),(1510,12281765975),(1513,1085497268072390820),(1514,1153058410315260133),(1516,100615985488004),(1518,1139547611433148645),(1521,1139516820878950452),(1523,8188207183),(1528,37783101318059662709833774),(1530,62126970576913),(1534,391858252256043033),(1537,436884899660742676),(1546,9335137996365948010660),(1550,53332488216601),(1556,1135039063399170237),(1557,508967236401635369),(1560,9335137994716412084412),(1561,91816133935174),(1562,4501446951832146714645),(1568,14905230449475850674213),(1574,139103322218702),(1575,901253294632539205489865859109),(1576,127005875388582),(1577,405366852517552172),(1580,88859848212345678522023942),(1582,563017031214538822),(1585,454892702778163205),(1587,563017029805056045),(1589,47834258989081),(1591,563000534513369133),(1612,7584186415),(1615,563012082606809141),(1617,50033617788953),(1618,463893304023654407),(1619,1035927975692509238),(1622,391843406902665236),(1625,56630687506451),(1627,56630687752217),(1628,62129319985239),(1629,60480052568151),(1637,88255274414892394825711620),(1639,116551789518869),(1641,5839142991),(1652,454892702644117512),(1657,463918594066292761),(1658,463901001410486280),(1662,6912925751),(1663,5838921747),(1666,30830818381368988665061396),(1667,100616455315609),(1687,62129320009815),(1688,508963388580618281),(1689,7382818903),(1690,7584096348),(1691,382843355748802585),(1692,6912925747),(1695,55531042127892),(1696,2089231806845364757556692634509333),(1701,8188125263),(1704,6912958551),(1707,382819713698390024),(1708,2662693),(1709,53331481591816),(1710,454917444944371744),(1711,14942295080455551303696),(1712,62127776325680),(1713,43985028849689),(1714,26391433519112),(1716,68726724976693),(1722,391843405828792327),(1725,309519165997571786765207502926),(1726,27112513580),(1733,4575080794195117850668),(1734,56630687752233),(1735,6913015855),(1739,391835709247488007),(1742,37936372719621),(1743,563017030409134125),(1744,123616465476733266517180420),(1746,8389255239),(1747,68725315878991),(1752,1085497268072390852),(1759,8191286701821508370577),(1763,6912925781),(1765,1139543209829433520),(1771,13429734148748914294845),(1772,4575080794195117875246),(1784,16845824150),(1785,106113677393950),(1788,106113677860894),(1789,1819489987679658030),(1792,79169199546393),(1799,88859848225856477404135430),(1805,126449676361750),(1812,463918596079673369),(1813,851278742642139177),(1820,722987208486467894123423760388),(1824,37782363340203724858834988),(1828,106114684551229),(1831,16711950360),(1835,17593863929873),(1836,72846340961463739788607638),(1843,139101174472756),(1847,1044962112981884953),(1857,22542136057876),(1858,436884900734509076),(1859,35735805788177),(1870,53331078938633),(1876,30527775292244086690578438),(1887,9335083949870810767524),(1889,74357498236005664011919492),(1890,136354475475031),(1895,508962289068720132),(1900,16711950420),(1903,47832447205383),(1905,1031444175731146949),(1906,6107619350),(1907,5838651411),(1910,14295441504),(1913,1490975),(1915,105565331374144),(1921,33854018585800178959499308),(1924,454896551404675113),(1929,1294401),(1932,1294391),(1934,9076622340860356108375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24644b810302a9 0x2363d3808d0fa1 0x1bf40678ae7199d 0xe8469a837309ea) (w 0x1f3c02e806d157a 0x2343ed80110946 0x25e1b9809681ab 0xcf4142841d0a69)) (q (w 0x196c260834f012e 0x2af42d48aff01aa 0x1f24046805d00da 0x4400387cc812f) (w 0x1cc41ab82be800f 0x1f543e1878d027a 0x6740c78455118a 0x440b987cf15fe))) (q (q (w 0xd8206ac0970fb6 0x13e439383b50822 0x1744628abd1a6a 0x1b4260845510ee) (w 0x1dc49c8da50cb6 0x23404b830701aa 0x28b202ec7cb0022 0x14b42978509088a)) (q (w 0x36c089875f0f06 0x1b474187f51ab6 0x17602e87d680ef 0x1740cf89490d69) (w 0x198458c405d811a 0x11545008d350e5e 0x6540cf8939078a 0x2194204810915fe)))) (q (q (q (w 0x2eac0368abd0bbe 0x1763eb808d00ba 0x220c43f83911325 0x1743e8408d85a6) (w 0x1afc0d5822880bb 0x19dc38482ef0e6e 0xa5c6b240978652 0x199c1a0890a81ab)) (q (w 0x5f438186e5034e 0x278c06d87250a66 0x1b432d80d50982 0x17602e87a682e7) (w 0x4e46980130e7d 0x1f6a0d5c7dd10d9 0x317462941db8b9a 0x12cc2f0847b13c6))) (q (q (w 0xf2408683dd17fa 0x88627c8d3483fb 0x21fa112c4c500b9 0x8c606d80390256) (w 0x8c44244237885e 0x1492118c449046e 0xbda122c0db1266 0x1c12124c5a11136)) (q (w 0x36c12487290796 0x6e413482450206 0x54434f800d0f2a 0x36c0ab80631cae) (w 0x111c22783e6848b 0x16c03182450493 0x17421780db02ae 0x18ac13480dc848b))))) (q (q (q (q (w 0x2a6c72b849b0f4a 0x2124106805101b6 0x1f2c122886d1056 0x376112805d0462) (w 0x1bcc2a1875d02cd 0x34fc20381d30dda 0x169c23c86110936 0x9ac0c58af305ae)) (q (w 0x18c124416781b6 0xf5c43e816700b6 0x1f3406d815102ae 0x17429380dd06d2) (w 0x5411b40dd844a 0x229c0144015885e 0x21b4424837b0c96 0x1f6a00ac05d002a))) (q (q (w 0x59e3e5802986e2 0x21fa00ac05d002a 0xe1469b41d3870a 0x18142d787c68463) (w 0x1f4c2ee85450d06 0x8c43ea83a902b6 0x17743b7423183a6 0x16b20adc0db02b6)) (q (w 0x74c118815b0752 0x37400a87cd01b6 0x19a00ac7cf044a 0x23408281870dc6) (w 0x1c9429386530016 0x4421780db1d06 0x1f84557879480cf 0x3434f817d0c6a)))) (q (q (q (w 0x1c9474180670f96 0x174262842f01b6 0x10ac41740678022 0x17400a8067011b) (w 0x18cc1b68a0280cf 0x1f343928ac1007e 0x2cd40e381c1131a 0x5403380b70546)) (q (w 0x56200ac7db00ba 0x1fd422483790912 0x1c1201fc65b13c6 0x14cc0ab815101fa) (w 0x145402f81a680cf 0x276438481590dd2 0x17e1bc85d50a66 0xd6402180571abd))) (q (q (w 0x3440a389c5090e 0x15e1bc805f01ae 0x23bc4ec834502b1 0x206430088ae80bf) (w 0x15a06ec65b173e 0x1f0a02bc36906f6 0x3f63ea87c90376 0x14459780910509)) (q (w 0x35c0688843103a 0x3f41be806701b6 0x17405b866d007e 0xfe00a865b13c6) (w 0x62c6d28e410c5d 0x11644ff826b0796 0x36c299865b13c6 0x3f602b80fc8123)))))) (q (q (q (q (q (w 0x85c29987590b45 0x41632d89e301b6 0x1441348e49165d 0x414421881d0f32) (w 0x1f2c07e819106fa 0x2dc02b818f0cda 0x5402e8527007e 0x138c11a881280a3)) (q (w 0x242415e83c30f32 0x1aac1b683630eb2 0xd040c9819b13e2 0x196c4f180510702) (w 0x2dc33685270ca6 0x63c008805d002a 0x17405b84f1007e 0x1314667403f8022))) (q (q (w 0x1a1a07ece8300a3 0x7dc46b41058a66 0x3440a389c50222 0x44616988ed020a) (w 0x149c3e6809102e5 0xbb42d2409180ba 0x201402185050452 0x1cd43a486bb0eba)) (q (w 0x34403687050e12 0x1b426089e3012e 0x894048415981a2 0xfc00a805d01fa) (w 0x285438840158f9e 0x16ac44b81ff05ae 0x1c146c586f10df6 0x149402d80630642)))) (q (q (q (w 0x60c2ef815702a2 0x13143e680db0a4a 0x177c0088527035a 0x16c0318766807f) (w 0x12b417b409182ae 0x36c04840fd901e 0xdbc26287cd0ffe 0x333c07e415b86fa)) (q (w 0x56c0b9c183098a 0x1743e785df007e 0x10bc424403f802a 0xbcc16a872682b7) (w 0x15da08cc1190ffe 0x4620c3c5750d7a 0x149c0d685df0ede 0x13140ad41198022))) (q (q (w 0x5cc02881188317 0x5402e87cf0bbe 0xb540c34119807e 0xdf43ff82f30c52) (w 0x21520b9c37b0bbe 0x60c07e408d811a 0x5ce2ef817301fb 0x2340b980db0315)) (q (w 0x17401f81190326 0xfe00a8bab002a 0x23208cc3cd055d 0x3443e686cd098a) (w 0x1da20b9ce8301b6 0x177c07e41878ffe 0x177c08c818681fb 0x4407e8527035a))))) (q (q (q (q (w 0x28a42278c4e8323 0x169c0c882a31856 0x1c2c3608777023e 0x3f43b483210e12) (w 0x464084806d02a6 0x4429381ad0bbe 0x66e0c5808c8323 0xa8c1b18c411669)) (q (w 0x35c06886bf0336 0x149c0d6819101b6 0x64600885df0232 0x5f404687250315) (w 0x4640b981910326 0x5402e81090bbe 0x5600a8bab007e 0x1aea01fc0110862))) (q (q (w 0x25e208cc6fb1202 0x6b4190872706ce 0x29a41e8862905e6 0x34bc2168cb901fa) (w 0xfc65b85df1546 0x4400a805d0a4e 0x22546bd88f281fb 0x5ce008842d00de)) (q (w 0xf2c2608bf10a1d 0x196c22c806913fe 0x64612583128317 0x1f2c18b839505c6) (w 0x1f24507864d041a 0x3040b983370316 0x1bc293842d0eae 0x34143ea80110a66)))) (q (q (q (w 0x17fc1f7417388b6 0x8442828ae5112e 0xdb439b875d0e0a 0x16e4008806f1552) (w 0xbdc16b85b70b62 0xd040d2842105e6 0x5ce299852702e6 0x1c1414a82791319)) (q (w 0x365c0a981010232 0x5cc0368131195a 0x20e439341018a66 0x7f41e485330eae) (w 0x18a465c41198202 0x2a8c08c834105e6 0x5402e80fd0202 0x1ee03d81a681fb))) (q (q (w 0x27dc0898149079d 0xf242ef8d2f07a2 0x4400a806f007e 0x8ba01fc0fd01ae) (w 0x27bc1f5405780ae 0x1222080c3611336 0x278c77280c10216 0x130408040c18cb6)) (q (w 0x3262080c01100de 0x12244cd87050b6e 0x196c4f1805b112e 0x130419d81008217) (w 0x1bc02b80c10216 0x15e008842d0cb6 0x1a2416a87530b49 0x1bc04b810102b2))))))) (q (q (q (q (q (q (w 0x278c21680d101ae 0x196c03684c101aa 0xcd476740c18022 0x34406b80570182) (w 0x27c4344889480af 0x15c1a08aa901ba 0xfc02e85270cb6 0x40202bc01501fa)) (q (w 0x34bc6a883e301f2 0xf24037865b085a 0x107c402405d8022 0xfc02e80568183) (w 0x5407e80d701a2 0xfe0a480c0802b 0x3a00ac0150fad 0xde408840578446))) (q (q (w 0xca43bb84e680bb 0x32b4167802f0226 0x102c3448774805f 0x1c12060cd6909ce) (w 0x25c0608727021e 0x34406b802f00da 0x2d1204bc40d0cb6 0x1b41628097066a)) (q (w 0x54a04bc0d101ae 0x232a060c15702fa 0x35441f187571072 0x37629983c9036a) (w 0x18ac1948c6f0a95 0xfd406b8da109de 0x6d46a883e301ba 0x1e9a07cccb30792)))) (q (q (q (w 0x2e9c3e84015802a 0x1f0c34e8aae81fb 0xdec07e878d0fb6 0x2e9c41840fd802a) (w 0x3f607e89d08203 0x4441f80271079 0x1a40ce81568217 0x3f607e87c8821f)) (q (w 0x24cc43f4111816e 0x2740ad88a30233 0x149c1c086a704e2 0x12741b5868a8263) (w 0xda40ad89311066 0xdec098869b0b76 0x22fc0df88ef066e 0x5661b4883a8293))) (q (q (w 0x2b41bd81310292 0x3f400a81110faa 0x18fc48140fd8f92 0xb2411c802307b6) (w 0x8e10682b904e2 0x8f416c41118f96 0x2bcc2d381bf0476 0x15402d806301f6)) (q (w 0xae4183815702a2 0x55421483ea8263 0x1df4516899a8293 0x4c2268149112e) (w 0x34409683a116fe 0x17f40cf813101ae 0x120c08887d1060e 0x4e15c820d01ea))))) (q (q (q (q (w 0xff434985cb0175 0xaec20184e30cc2 0x2dfc60e87970886 0x20c40808195118a) (w 0xae410680f5091e 0x1f54009836f0046 0x4e07e80150fb6 0x4c05dc0270fa1)) (q (w 0x1f4a009c7cf0022 0xcbc34d87cd0272 0x83407a8c4d0d36 0x13143ed80150572) (w 0x1f3c07e80130faa 0x3d610689648027 0x4a07ec1db0021 0x296a009c0110862))) (q (q (w 0x8a44b981f10782 0x16ec6d881bf0742 0x3762080c06d0b8e 0x20cc7848ce90642) (w 0x1dc362818f177a 0x1f241bc806d0bfa 0x1de00980150fa2 0x272c036846304e5)) (q (w 0x2a92096c1c90b4e 0x1f0c3c686c71c56 0x6540ce89b10d3a 0x1f4c4e581f1025a) (w 0x1f4418380150202 0x4c00a810100ee 0x98a03bc7cf0faa 0x1dc3e784c50202)))) (q (q (q (w 0x1f6c00980150faa 0x1de1a38b448027 0x4e00884310025 0x4c632d844b0229) (w 0x35c06885290399 0x196c4778913112a 0x5aa09cc5d505a6 0x17a0b5c74307e6)) (q (w 0x18b40b5800301a2 0x4e419e82850e92 0xb4c232877b0262 0x4e632d83790baa) (w 0x1dec3be87610b55 0x5c2098c1310fea 0x4ae07f81470256 0x4561f684250229))) (q (q (w 0x45209cc48f0271 0x1c2c02d80430f06 0x4ac4e283731152 0x175424781390262) (w 0x10e32d837906d2 0x264c27f89d90aad 0x1754021810b01b6 0x17e337805e8087)) (q (w 0x17f400980430fa1 0xa044524043802a 0x26cc45784f9084a 0x42e32d8c1d118a) (w 0x23ca050c7470141 0x1f2208ac3450b7e 0x4443e740438086 0x4ae12b81118faa)))))) (q (q (q (q (q (w 0x2e8430f85511739 0x94411e853905ce 0x1b1c16c82d10c7e 0x1fa42d7840b027a) (w 0xdb41b18b9f112a 0x1ab4418834106de 0x212c15c820d0046 0x194c021812b10b2)) (q (w 0x196c33680150bfa 0x4c2011c0110026 0x10e03682c500ba 0x724062871f0e4d) (w 0x1f2202ec06d058a 0x4c00a85fd0086 0x3592021c7d10046 0x188405f40c584ea))) (q (q (w 0x42c12b87270652 0x42e03680c5058a 0x35a40df85af17a5 0x17439388570e3e) (w 0x216403680c5058a 0x1f42095c5fd0216 0x8c02183070216 0x8e00980150bfa)) (q (w 0x9ac00b842507a5 0x1f34056803913b2 0x1754232873b0026 0x17a00bc01306f2) (w 0xde400b8373015a 0x1f3c01184c50026 0x44400a40178f92 0x196c0434039802e)))) (q (q (q (w 0x17e2fe855f0087 0x225c754847d07d5 0x1c145d082d70aa2 0xdb43ab82f305ee) (w 0x225432d8b9f0816 0x2f6416c40878682 0x44615c858903c2 0x1d7c28283f3137d)) (q (w 0x4444268d9f0e16 0x20f442787e706c6 0xdbc205804300be 0xd045cf889506da) (w 0x542fe80170072 0x8c29380130cb6 0x23b40568104802f 0x2d54393403985a6))) (q (q (w 0xb142628039103a 0x4c3e78ef3018a 0xe600b806d0046 0x5c01c835f0f91) (w 0x2e431640398026 0xca4273876d0a86 0x17439382d50a66 0x1b406282c50cb6)) (q (w 0x17e26280ac80bb 0x17f43e7805d0182 0x1b40118013002a 0x8e01c8307002e) (w 0x2e8467483870259 0x2e7c44a840b06c6 0xe418380230682 0x5c03682c5018a))))) (q (q (q (q (w 0x4c32d80150bfa 0x1f240868076802f 0x8e00b80150bfa 0x1c9a01cc10700ed) (w 0x1de3ab805d8a66 0x8c00b84390fa9 0xe4017812a8047 0x25c03b40ad8bfa)) (q (w 0x1b4062806f0072 0x2b42938011005e 0x17f400b80130046 0x95c4104023802a) (w 0x25e2998086805f 0x396442b81e117b1 0xae410682511b3e 0x21643f4883f1afa))) (q (q (w 0x225420582570d12 0xbc32d8b9f0682 0x10c01c809706d2 0x334c15e402f8bfa) (w 0x2140a3862b1dca 0x21c3448d7d0972 0xd0444a840b06c6 0x149c01cc65b173e)) (q (w 0xbe2fe8043005e 0xbc085806f0071 0x17f400b802306d2 0x4e0098011002a) (w 0x22740ca8e9d02a9 0x39c2fd4017820e 0x185c30f8433138e 0x14b2011c2ad0b8e)))) (q (q (q (w 0xb0408983f50b4a 0x22dc1bc8b9b1aba 0x7a2017c2d30a82 0xdcc1cd8b97066e) (w 0x63c16080d701a2 0x1a7401187d3005e 0xb4c1bc856d0fb6 0x5401387cb04e2)) (q (w 0x1f443e780110026 0x1a7413e87c8805f 0x1f0c3e787db04e2 0xbe01787cb002a) (w 0x1504316875b0f9d 0x8143e9866109ca 0x15b43e480231632 0x6541c78b7f06f6))) (q (q (w 0x15f4247869d04e2 0x540098c1d09ea 0x4401385908047 0xe401187da8073) (w 0x18a461980f68047 0x55c03280fb07ca 0x30d4470404382a2 0xe8409088330a82)) (q (w 0x177402180cf15ce 0x1984272869306fa 0x206c3cb82bb0806 0x123c011882f1076) (w 0x2e9c27a84430072 0x65460e88c516fe 0x1f44009837b002a 0x4644244023805e)))))))) (q (q (q (q (q (q (q (w 0xdec04e80b71146 0xa41388b630a4e 0x8e3e58023002a 0x152a014c2d31a81) (w 0x150458d862d08fe 0xa41a381eb096e 0xb4c1bc85d50cb6 0x14a45d0892a805f)) (q (w 0x145463183ef089a 0x16ac0178adb0296 0xb4c1bc87050052 0x169201cc3730baa) (w 0x2e8449588af0ade 0xfbc1e284510e82 0x69c28a8c6307d6 0x1ba42d58adb0296))) (q (q (w 0x14cc3848705005e 0xdec2ea82d306f2 0xbc1b98028805f 0xa61bc85d50072) (w 0x363c3148e4905e5 0xa4138835b00ee 0x4c08780150bfa 0x1dcc08e40398046)) (q (w 0x196c6a581950e8a 0x1d5c29980390087 0x53201cc0230026 0x1de226877312fa) (w 0xf7a042c5eb115d 0x35a419484f90142 0x14a043c2d50e3e 0x13e40d4899b06c2)))) (q (q (q (w 0x36c6a5811518ce 0x196c03b80d101ae 0x14c021872680a7 0x36c6a58085010e) (w 0xe432d807701a2 0x17f400980230052 0x39243b34029802a 0x304031805b0eae)) (q (w 0xe40c780668073 0x1f4201cc37d0eae 0xdcc5cb40298052 0x175401780d701a2) (w 0x149c2fe82d306f2 0xbcc6f98932805f 0x149c3938d8f0c52 0x10e3ab85330d4e))) (q (q (w 0x9c402182710071 0xa43e78051005e 0x1f2c0118013002a 0xa62b9876e8047) (w 0x38e42a086911429 0x2f438289790de2 0x244579833905ae 0x21f40a8836906de)) (q (w 0x67c0ab806300b6 0x166c5a3402f86da 0x54c08f8001141a 0x1f4201cc6f1112e) (w 0x383c09480438abe 0xc00282d71c72 0x1b0437886fb0072 0x8c00987090e0a))))) (q (q (q (q (w 0x4c01781ac8007 0xda400180110046 0x4c01188ad005e 0x147451740038f9e) (w 0x13d4700814f0fb6 0x1f4426287cd0932 0xbcc3158023002a 0xc19f887d0f9e)) (q (w 0x4c011802f06de 0x9dc39b83b28007 0xd8c6be8d5b0292 0x35c06d8a430552) (w 0xdbc1b6819f01a2 0x5d4402400586d2 0x1cdc35f8897079a 0xce46fd802f8e0a))) (q (q (w 0x34406b80db000a 0x3162002c36d033e 0x16c3b086f91d3a 0xe42e981548073) (w 0x290c12982f10c52 0xdbc1b48005067e 0x160cf80d101ae 0x1afc01cc3cd1009)) (q (w 0xaa413b80518e6e 0xe2c0d683631afa 0xbe017870880a7 0x16e19c8011035a) (w 0x1406d80430f9d 0x17f400980230006 0x17c3e84003802a 0xc04b82570f9e)))) (q (q (q (w 0xe00a85fd0046 0x2884315827900c9 0x161e480dd095e 0x56a011c51710bd) (w 0x241a011c023142e 0x7bc69989f50bd2 0x42021cd511966 0x1402180f90046)) (q (w 0x20aa002c01100de 0x37400f402380f2 0x16c029405f8022 0xfc52740538022) (w 0x94c1788b4d0c56 0x14c19f87ad0716 0x10c07c80d71966 0xfe00883c900de))) (q (q (w 0x17c01f814713e9 0x5400185fd000a 0xc8417940038026 0x173c5a38b3b0c52) (w 0x203c59a4005830e 0x174002403f8382 0x3a0c0878195033e 0x7d4084803f02a6)) (q (w 0xf340c3400580da 0x10e03681f5007e 0x10c1c480291319 0xfc74183cd0ed2) (w 0x2d1a014c06d03ea 0x10e3b482f30c52 0x54c01f81f50ffe 0x1c84308405380da)))))) (q (q (q (q (q (w 0x367435d880508ba 0x1cdc3a7875d0b9e 0x22b46fd83890e0a 0x25cc20080531d0e) (w 0x11cc7418029126e 0x4240fa8043000a 0x160368153007e 0xd0419e80c10e4d)) (q (w 0x4240fa8043000a 0x1601f806d02a6 0x12014c51d048d 0xc00980150bfa) (w 0x8fc38a82aa800b 0x52422b85cf02ea 0xb541ba852f15e6 0x7d44e6802f1ab6))) (q (q (w 0xa4a017c10900da 0x15cc349403f959a 0x1c3c155822b0087 0xfc33183cd0ec2) (w 0x1b406b80d103ea 0x1c5c15585ce80a7 0x201439987390d66 0xb540298321155a)) (q (w 0x36c017819d007e 0x1b40fa80d101ae 0x1c244e58050805f 0x35c06d806d159a) (w 0x66c3e8403f81a2 0xbe2fe802f01b6 0x1dd435987370071 0xca455684e70eda)))) (q (q (q (w 0xfc16a802f067a 0x34406b80db0bfa 0x2012017c06d03ea 0xbc439c86250086) (w 0x8a45a682550226 0x7042498b35194a 0x1b406b80db005e 0x70414d8b34805f)) (q (w 0x7d40178363007e 0x4c00a800500da 0x10042c140058006 0xf2449b84230bde) (w 0x1e9c0098003000a 0x1632d82cc8007 0x12ba009cd3905e5 0xca200ac65b08de))) (q (q (w 0x5f40d1402f817e 0x1b4c37284b500d6 0xc7c4eb87031b4a 0x1bc20688af005e) (w 0x102c00240398022 0x23cc44a836d06c6 0x10340178708800b 0x232a017c01100de)) (q (w 0x6cc1ef806b03ea 0x1c7c2a5403f87c6 0x1d04017803f0392 0x1bc6a881b507c6) (w 0xf2400a83c90022 0xfe046884a805f 0x36fa021c4c50fa1 0x24c0ad40518a46))))) (q (q (q (q (w 0xfe549803f00de 0x2d5a029c50102dd 0x369a02dc97d0b7a 0x18944f1405d82c2) (w 0x1334001405f8186 0x1963e887cf00c7 0xdbc1068d070fcd 0x213c0018369103e)) (q (w 0x1ae776800280cf 0x4403284ab09e2 0x1de236800280cb 0x1dc34180f50f91) (w 0x45464f800480f3 0x10e441180230682 0x1dc2b684ab00f2 0x4bc17940058022))) (q (q (w 0x1de001814505e2 0x1e600184c901f9 0x982002c3690009 0x6400181451dbe) (w 0x21616982f305e2 0xe541cc82710d51 0x194c0428df9066e 0xc008837b0a4e)) (q (w 0x24c032848f010b 0x1600287cb0022 0x11b400284390f91 0x13240ed40058006) (w 0x2361b4843c810f 0x1940468067105d 0x19401380050ada 0x212033c011000a)))) (q (q (q (w 0x19c008806500de 0x1412f87cf0cda 0x440028065004e 0x19c21c83f680cf) (w 0x9c3e780050022 0x160088065000a 0x1b2c07040278faa 0x2d40008037100a)) (q (w 0xdc69c8076806f 0x5141e489f50026 0x17541d340138006 0xde45788351036) (w 0x6d42df8d511195 0x9c5cf83630026 0x10344d980370682 0x19432d848f000a))) (q (q (w 0x4c0ac80228027 0x1c62009c0110126 0xf8c47b86f91aa2 0x209445783c90bd2) (w 0x123c0328005010a 0x4e00980110126 0x4c0d58cfd0045 0x9a002c011000a)) (q (w 0x163e78005179a 0x42009c4a30fb5 0x2ea002c00509e2 0x1400184c9099a) (w 0x132400340058022 0x1e03187d10006 0x236402940278f9e 0x223c2578da70082))))))) (q (q (q (q (q (q (w 0x29c018862b05ae 0x23cc4d9836309f2 0x103432d88af112a 0x14001814506de) (w 0x369452f40318682 0x24541878ee5096a 0x33fc38281b70d76 0x45c33c837906e6)) (q (w 0x1ac013800505a6 0x13e4391403780f2 0xe400a88fd18ce 0x140018145005e) (w 0x1f2200ac40d0cb6 0x2c457f402f806e 0x51432d8be71366 0x13c201bc2210006))) (q (q (w 0xbe0038011005e 0xbc18380310fa1 0xc2698079004e 0x196c4d980148063) (w 0x56013802f060e 0x440028653043a 0xdc4d9898e805f 0x17c206865b00ba)) (q (w 0x5400280270442 0x1f4400881db005e 0x52002c031000e 0x76c00287d30772) (w 0xc400880070fa2 0x287a001c00309a6 0x1f32002ccbb1aa2 0x44013806f0006)))) (q (q (q (w 0x1e043815c8007 0x3b8c12780030cbd 0x22ec13782090616 0x46001864b0a8a) (w 0x5632a822d001d 0x37c11c8241008e 0x9e28882ad04e2 0x30a4100887b1d85)) (q (w 0x57c0f082c70832 0x144432585450d06 0x1c3d3402f8006 0x166432a84be8063) (w 0x1a342538302806f 0xda404d40398006 0x305431b863f0072 0x14442e38581055a))) (q (q (w 0x115417240398006 0x13c3eb85df06f2 0xc2888527174e 0x78c125824e8083) (w 0xd9426184a50092 0xdec3f48b1d0276 0x3afc3a584830ca6 0x3c17e82df0b26)) (q (w 0x399c0f2830501e2 0x492023c0030a22 0x11c341820f14a6 0x1d2c18280f1001e) (w 0x20c473381e50b26 0x1f2a023c0030a22 0xe402080470016 0xe61b480310fb6))))) (q (q (q (q (w 0x1f2401bc003006d 0x1f6c04987cf0072 0xeec0b280568073 0x88c58b40418906) (w 0x6f2023c52300a2 0x8641418aed0156 0x12c50c861300fe 0xeec0b28887048e)) (q (w 0x1b1c09e864f0906 0x273a024c00305ba 0x14fc0bb816d0cfa 0x15e40c6824d0506) (w 0x110c1e089fd0432 0x14c453b852306ca 0x2b9c27a850d138e 0x224c36381f10092))) (q (q (w 0x171c16e864f0906 0x279a024c003027a 0x19c2025c1850a42 0x67c74189cd1722) (w 0x6fc0f6404f8006 0x293436c86371002 0x1f2c34e8e67118e 0xc2e38549009e)) (q (w 0x1c02487c2809f 0xe043ed81010a4e 0xc40cf8e83019e 0xdbc3e487d50072) (w 0xe40188101009e 0x399c1cb40078fb6 0x126001869d056a 0x1f6c02480070f95)))) (q (q (q (w 0x12621a87d6800f 0x79c07d80ed0605 0x2b9c4e3804700a2 0x12a023c0030906) (w 0x5a4261804b811e 0xe8402380e90d02 0x24e455e81af0782 0x2e9c3eb87c30f1a)) (q (w 0x1243ea864b0a8a 0xdec1b487cb0136 0xc0368483091e 0x20dc4d88afe808f) (w 0x1f2433485c48093 0x27240248e670006 0x1c001848f008e 0x10c01c80310fb6))) (q (q (w 0x25cc09a8b8c800f 0x120c1d081650082 0x12c11140318c96 0x3c40a9800f01f6) (w 0x192c24180cf01d2 0x1c0ed40398006 0x1f62023c26d000f 0xd445b74007800e)) (q (w 0x18c419540498006 0x1f6c00380470f9e 0x399c3a589ae800f 0x121423040478006) (w 0x12e0018e6717c6 0x13e3e784c90f4d 0xc15684ed06b9 0xda405982fa80a3)))))) (q (q (q (q (q (w 0xc0419b82df00a2 0x19b40778597060a 0x1460018511000e 0x14402bc3690f61) (w 0xf43d3404f809e 0x13e001804f00a3 0x1c446584bd1149 0x26cc06684f509f2)) (q (w 0x22bc6c6837306f2 0x3bc003865b06d2 0x13c2368eed0006 0xc028404f8f4e) (w 0x57c175856680a3 0x1444003866d0d06 0x794020405f8006 0xb8407483008083))) (q (q (w 0x86c103801480c7 0x274413880df0472 0xc2888307055a 0x1f5200ac56d0fae) (w 0x20da008c0150022 0x444348369005e 0x1f3c00a80070cda 0x2234386810e8023)) (q (w 0x194400ac0030e26 0x177c0ec836906e6 0x1f8a032c4550796 0x1a0c02f82c70082) (w 0xda43ea8545005e 0x19b4247837b00ca 0xc2fe80070a22 0x13c00887cf0fa2)))) (q (q (q (w 0x43416183548023 0xcdc4dc807c805f 0x16bc41888f304e2 0x32dc42c815f06d2) (w 0xdec017885b0fd2 0xc0038511028a 0x2b52020c011009e 0x5540198d751dce)) (q (w 0xc086819f1806 0x17e3418e6e8067 0x19aa032c04f05f6 0x1943e1878d0d52) (w 0x123c019888d002e 0x4408680070cda 0xc02085fd009e 0x17c3ea40118fa2))) (q (q (w 0x13c00880b7196e 0x5e00180628023 0x1f52019c0b70fa1 0xc3c338404199e6) (w 0x1b402fce8302aa 0x94c48240638006 0x1b43cd8cf503ea 0x332c6ac83b280cb)) (q (w 0x27c6b1801d12fa 0x7e43cd8cf500ca 0x1f54001865b00da 0x1524247800700c6) (w 0x1b42a4805e803b 0x1a14573405f8006 0x1f0c01880391b62 0x151403680070f1a))))) (q (q (q (q (w 0xdec3e7819d031e 0x1f5c00e805f0066 0xc600184dc803b 0xc402983730e15) (w 0x354466845510ee 0x1c00e804300da 0x13c00883690f9e 0x13bc4be88b4803b)) (q (w 0x10144be8d628063 0x196c495825d0646 0x1b4466802f0062 0x3b9432d848f0a92) (w 0x26da017c007021a 0x554260807b08aa 0xbc02e806d043a 0x4432d837b1dca))) (q (q (w 0x13c00e810d06d2 0xc5134007800e 0x1bfc1d888a48023 0x2dfc206805309f2) (w 0x196c45789b30a5a 0xbe09f800e803b 0x1f22018c0030a79 0x2bfc00e4007800e)) (q (w 0x82c0228124803b 0xde01b87ce8067 0x20c01b82130fad 0x5c0078033055a) (w 0xc28882dd0486 0x245413d8972802f 0x38c000801b0032 0x1c1405a86d10df6)))) (q (q (q (w 0x1341b6836302aa 0xc036802d1d06 0x324121802e8003 0xc16e87cf0b8a) (w 0x1c0418099000e 0xc01340078006 0x1f3c26380068033 0x9e0c480068037)) (q (w 0x1c26a80190f61 0x262c17f801b1b1a 0xacc03a402f800e 0x1c00d82ff005e) (w 0x262c00c87ca805f 0x1fb433587a08033 0x20d4351837b111a 0x1c010801919e6))) (q (q (w 0x6c017810d1316 0xcac00d40198006 0x6600380190037 0x1f2400c89a5000d) (w 0x273407d831c8033 0x5c324802d004e 0x1f2c0018019000e 0x6c00380190f22)) (q (w 0x5e3e68007800e 0x262c00cc00302f1 0x149c270401b8f4e 0x6e003801b028a) (w 0x9e3398dd70ced 0x133c3e78437002d 0x1f3c00b8ca70036 0x1e9c00d8021099e))))))))) (q (q (q (q (q (q (q (q (w 0xde3228304805f 0x274432e864709b5 0x6c01781450b3a 0x1f5c3e480070a4e) (w 0xc00380368073 0x10e1db87ce806f 0xc288829f006d 0x1160018642806f)) (q (w 0x1f2c02383bf112a 0xa7c2888037066e 0x6c4c58003000e 0x1a64552878c806f) (w 0xefc32187c3054a 0x2282023c00309fe 0x2f243e187db141e 0x1c3e5837b008e))) (q (q (w 0x1f545d58003002e 0xe400d80370042 0x6e3e4898b005e 0xd4a017c0030601) (w 0xc18240378006 0x11e00180f08073 0xb7a027c00305b9 0xc0ea40538006)) (q (w 0x17e0018e6680bb 0xc72032c00309e5 0xc28540678006 0x1c6001848480d7) (w 0x2a0203bc0030829 0xc2a640798006 0x1f6001856080f7 0x2f8a03fc0030e01)))) (q (q (q (w 0xc2f840858006 0x23600185f8810f 0xd2a048c00302f5 0xc1ec40938006) (w 0x266001867a812f 0x1c1a04dc0030661 0xc3b1409d8006 0x286001876a813f)) (q (w 0x9fa053c0031995 0xc54140ab8006 0x2c60018b28815b 0x2042059c0030fed) (w 0xc1ce40b58006 0x2e600182f8816f 0x74205dc00310f5 0xc04140bd8006))) (q (q (w 0x2fe00180cc8107 0x5a2061c0030d5d 0xc46140c58006 0x346001860e819b) (w 0x106a06bc0030cd5 0xc24f40db8006 0x37e00182c681bb 0xf2070c0030a21)) (q (w 0xc04a403d8006 0x38e00181dc812b 0x146a016c0030059 0xc19240e78006) (w 0x3b600184be81d3 0x1612077c00303ad 0xc0d040f18006 0x3de00184a081eb))))) (q (q (q (q (w 0x175a07cc003051d 0x6c3e840038006 0x105a080c4cd01fb 0x1c2784105800e) (w 0x1a840598162820f 0x42615680e1000e 0x3c64085c0dd0f95 0x1f8a087c0fd06d2)) (q (w 0x1f6a088c7f30016 0x841a1400b8016 0x43c3eb4113906a 0x140c27d825a821f) (w 0x7ec0534115817e 0x9a053c6f50d86 0x9e3bb83f509f6 0x29e06c80d3014d))) (q (q (w 0x1b0a087c10f0f91 0xeac1d180271966 0x196c43a8d970bde 0x664013411788ea) (w 0x40608087a6804f 0xda407e800b0f95 0x4645d5810e8233 0x14c055411d8faa)) (q (w 0x6c42c58203049e 0xda4088883b0f2e 0x261c0808bf506f6 0x9401583a101f2) (w 0x3842b28419077a 0x43c2fe80fd000e 0x4742a2868301be 0x13ec5f38c52804b)))) (q (q (q (w 0xda4495882d0a06 0x944087865b000e 0x1064012866d0bb2 0x3e42b280df0b5e) (w 0x38408e85450d06 0x9608785fd000e 0x1b3a015c4471ac1 0x1ba40d38e830fea)) (q (w 0xa7414b87088157 0x18b4186815481bf 0x266c3738661034e 0x70c22786bb1576) (w 0x7dc0f987091136 0x37c0158b35131a 0xae1bd80ab00da 0x1f5207cc0ff1aad))) (q (q (w 0x3fe0878025086a 0xdcc05587530055 0x8aa015c06d01f2 0x1d4406f862d0612) (w 0x69c27286e50dd2 0xdcc32d80d5017e 0x23341bd83730c1a 0x1b403180d50982)) (q (w 0x20b401e87b3043a 0x196c00d80070a92 0x9408c865306d2 0x18e08780ff0ada) (w 0x8741bd802b123d 0x194c07f856d00c6 0x3f4012801b0a92 0x132c3ec8369021e)))))) (q (q (q (q (q (w 0x1f64083802581fa 0x18e1b484ba8057 0x15c03180890fa9 0x2cc0b184d70d4a) (w 0x3840158021053e 0x3f4087801b000e 0x1f3c69882fe8037 0x43c012801b0056)) (q (w 0xac01087cf0082 0x6e3e480250036 0x30c012c2ad0065 0x38400388450f66) (w 0xc62015c01b01da 0x33c027815101f6 0x10600d802d01da 0x38404f80e7001d))) (q (q (w 0x18e3d380578036 0x15a044c01b08e2 0x3843df886f004a 0xcc03140258036) (w 0x2242bf8025053e 0x9600d80e10056 0x211415680330189 0x6c07680e1000e)) (q (w 0x90415687d68057 0xe2c148815700aa 0x33c074833701c2 0x9400d802d01da) (w 0x1dc1028238804b 0x3d43e5405584e2 0x6c074864f00c7 0x602055c025013f)))) (q (q (q (w 0x20bc41887b11362 0xab4019805700aa 0x9400d80e901c2 0xce3eb80ab0056) (w 0xab408480550685 0x6c07480e1000e 0xce01980ab004a 0x1bc07a864910dd)) (q (w 0x2ac0198851106e 0x6c07480250056 0x193c0208088804b 0xce082802b8036) (w 0x7c43ea8a130f9d 0xac0198649062e 0x9400d8083009e 0xae082809f004b))) (q (q (w 0x94015864900c5 0x49a012c01b01d2 0xd8c3048a290306 0xb42a48ab906da) (w 0x177c012801b0546 0xce27480668057 0x6c327804f00fa 0x1e9c018801a8083)) (q (w 0x51400384e08063 0xd8c04940318062 0x5b431c809080ab 0x28bc30d8c4d0bea) (w 0xa44150878b08d6 0xa202bc51d0d36 0xe2c19b8c310a6e 0x46c3d480570053))))) (q (q (q (q (w 0x94327802d06de 0x13342e3801b0106 0x5b202bc69b0092 0x2934626863908be) (w 0x1a6c00d864f1862 0x1b428940638b8e 0x186c0c684430196 0x1ec363828b0512)) (q (w 0xb4027829100c6 0x1242e380250c9e 0x147400d813d0d36 0x15c1b787c30052) (w 0x20c012802d0fb6 0xa601887d70036 0x7c4113825900a9 0xac3f6836d0d8e))) (q (q (w 0x20c027836f0716 0x94151801b005a 0x297400b40298052 0x3a0a015c01b005a) (w 0x247c01540318d9e 0xc601880248057 0x1c24018838300b1 0x2d2c38286f100ba)) (q (w 0x13432d85490826 0x5c015836d06c6 0x126012801b005a 0x12415180590061) (w 0x1c1438486f100ba 0x1341b1836d1696 0x5c01685490056 0xa601480250036)))) (q (q (q (w 0x6c3278bdd08a5 0x133c22087b68057 0xac3ed8029002e 0x46c033402b8052) (w 0xae00d864f0056 0xb402080cf1d05 0xae012802b0036 0xaa018c0d10035)) (q (w 0x2bfa015c0290996 0xae00d802b005a 0xa401584cf0f6d 0xc474287e88057) (w 0x33c012836f0056 0xa601484cb0082 0xa43e7402b820a 0x6c32480668053))) (q (q (w 0x45c05380268063 0x21d4012854900da 0x9e051865b08ea 0x2f5435081810fa1) (w 0x6c0158649005a 0x1ef2020c029002e 0x60442d802709ae 0xb4041804110d2)) (q (w 0xa400b801b0056 0x2f641328070804f 0xa8c0168f130062 0x9c00d802b004a) (w 0x1f6a014c019004f 0xa43d3402b818e 0x6c32787ce8053 0x9e01387ca8063))))))) (q (q (q (q (q (q (w 0x54c00780cf00f9 0x19c03680fb027e 0x9400d804f0192 0x1f9c2c8884a8083) (w 0xa400380310082 0x6c32780408063 0x3600687da8083 0x1f64003804109e1)) (q (w 0x65405440298052 0x132c3e740418cda 0x1f3a018c0290062 0x13c014803110d6) (w 0x10442d40318036 0x1f6c3c887ef00ea 0xa400d803d0096 0x1c01884ab004e))) (q (q (w 0x12c3ed808301ca 0xa401884ab007a 0x8a2003c0270036 0x1a9451d81b911f2) (w 0x50c03581bf000e 0x8640f88067007a 0x20c0278649062e 0xa40138099004a)) (q (w 0x1e01884ab0036 0x12c3ed80eb002d 0x33c01884ab007a 0x1c099800f00fa) (w 0x9c04c864900ce 0x5e00d8029009e 0x1c00b86a5150d 0x192418b82190506)))) (q (q (q (w 0x2640128083009e 0x1e00d8029004e 0x3a00bc98b0f95 0x3c4a00dc0bb0136) (w 0x38c017402581a2 0x5a013c033008e 0x1ec00d4017804a 0x13c18a82050416)) (q (w 0x193c0278026804b 0xa600387d2804f 0x5e3e780170f95 0xbe02f82711b95) (w 0xc600780e30071 0x193c23880f50035 0xe61998033809e 0x283c3c682690729))) (q (q (w 0x1061c08035002a 0x2ec02080c50061 0x5c0288039008a 0x21404d89fa8083) (w 0x17c01e804f0c9e 0x10602087cc808b 0x185423480ef0115 0x1cc29d86a9015e)) (q (w 0x1e3406b8269011e 0x2401a8015141e 0x2ec01840098702 0xe844688c52802b) (w 0x13e428080b90b7e 0x5419b867711e6 0x1f4c3e48009018a 0xe401984830cb6))))) (q (q (q (q (w 0x3a004c0070cda 0x5623880e30192 0x14402080090f99 0x142004c7d1002e) (w 0xce00b8031812e 0x2201ac0970f4d 0x263e880070066 0x2da019c051002d)) (q (w 0x196c27f89d504ba 0x202469f40398fb6 0x1964500862717ce 0x13d401d83af017a) (w 0x11544cf83ef04d6 0xbc3eb83a9019a 0xcc01c805f0052 0xaa017c0170012))) (q (q (w 0x34400a87a9010e 0xe01e83810006 0x1c3f580a10fe5 0xc24783bf183a) (w 0xc02287c88007 0x3443e44003891e 0x5c004802f0006 0x25404d80f28007)) (q (w 0x17c01e80530102 0xe00187d08013 0x5c3e880070061 0x1f32001c7cf0006) (w 0x131c3ed80290142 0x563e887cf0006 0x2722015c0430005 0xac3e786470282)))) (q (q (q (w 0x1f443e58003002a 0x1f5c0ef865c802b 0x131c001402b8c8e 0xefc16d87da805f) (w 0xc00a802b005e 0xe5a015c7d1000e 0x1a6402f839905d2 0x208c1bd87ea805f)) (q (w 0x5fc40e4031800e 0xbc27a8031019a 0x6441cb402f80be 0x131c34c805f0012) (w 0xac2638045005e 0x263e780150006 0x2400384cf0069 0xe3e787d10006))) (q (q (w 0x20a407b88eb0049 0x28c00987bf108e 0x264e880030fb6 0xd8c4b889b30009) (w 0x1c3e9865b0a82 0x13c1068c50800b 0x143e487d5002b 0x2f3421c8834800b)) (q (w 0xc00480051036 0x4c3ec400593a2 0x67c00e40098006 0x144e887cb0006) (w 0x13c0e740058012 0xa478e87d4803b 0x843e4804f0c92 0x27440028003004b)))))) (q (q (q (q (q (w 0x1f346e382fe800b 0x134091402b814a 0xbe32d89b3081a 0xda4017802d0f91) (w 0x2600480050f96 0x1eec1b4801d0f5d 0x8400184d50f72 0x273200ec0070012)) (q (w 0xbe0cf8003021a 0x19240cf806d0169 0x1400e802f0f92 0x2401587cb0012) (w 0x3b12002c7cb0006 0x260018005007a 0x43401089f50fa9 0xc002800900a2))) (q (q (w 0xe0018009004a 0x1f42002c0cf0119 0x11ec3c440038006 0x1fc0e58add0c5a) (w 0x36408140098d7e 0x9601b8396803b 0xc6c6f8820d0a8d 0x26c007848b026e)) (q (w 0x1c027864f08e2 0xae262881c801f 0x3c363820500f5 0x1f6c3e4804f0f86) (w 0x522007c36906de 0x1b474183a901a6 0x157c3e4802d1696 0xcc001800f06de)))) (q (q (q (w 0xa007c3690052 0x9c3e6402b8056 0x170c46540278056 0x367c1d48b1f06da) (w 0xbe1b18b490cb6 0xda40078029004e 0xcc000802a804f 0xda40148027005e)) (q (w 0x42c0884001801e 0x3e000800306f6 0x196c02d83730a95 0xa013c54112e2) (w 0x9c08a402b8abe 0xea458f83790b86 0x4007802b0052 0x40b38002801f))) (q (q (w 0x150405e400f801e 0x1f2a013c26b121e 0x74060402f8002 0x117403487c313ca) (w 0x1c64378874d004e 0x2c7c04e85c30d92 0xc29380dd0752 0xa4019800f1692)) (q (w 0x2b200ec02b005e 0x266c56f897f1be6 0xea458f8b210b86 0x3c5a4802f003a) (w 0xcc00185270056 0x3e3eb87cf0052 0x13c200ec36f0fc1 0x3c00184ab09a6))))) (q (q (q (q (w 0xbe3ec80278f4e 0x7677b83690039 0x8e25583690045 0x8c00a801f0355) (w 0x18b200fc00f0956 0x1c1423d82b700fe 0x16c1b681b51196 0x196c6cf83690a82)) (q (w 0x1f54014800f06c6 0x5600f898b002a 0x12ac293803f0fb5 0x8e1be898e803f) (w 0x6d44b88c530fc2 0x3b9432d854100b6 0x258a018c00f0052 0x1f8441281970572))) (q (q (w 0x26f433680311e32 0xc3538025001e 0x1e003801d04e2 0x1ae200ecca30045) (w 0xf246a8818f0466 0x743f180ad087e 0x1504183800f0006 0x16c0da89710052)) (q (w 0x3c014865b0a82 0xdd42068f02803b 0x8e0078197113a 0x1fb4353864d01e1) (w 0x189c4b840258fc6 0x94011cc6b0046 0xa40078003003a 0xc0858015000e)))) (q (q (q (w 0xc00a801f002a 0x1e3ec802f001e 0x2200ac013001d 0xa42a081b5056e) (w 0x1c24382800f0cb6 0x18400881568013 0x2415b8a030d76 0x3c28c806f0e0a)) (q (w 0x367c016836d06c6 0x1f241b480290cb6 0x1c00a802706d2 0x3c00f80028013) (w 0x643d340118012 0x314a00cc009002b 0x3b94036858d119a 0x7e0078029021a))) (q (q (w 0x2d7427786271b4d 0x7c0e2825d12e2 0x196c001806f0a4e 0x3c014810d1dca) (w 0x8c014401f8f92 0x147414023801e 0x1e4520818f00ee 0x8c3f187ed0d4e)) (q (w 0x7c0278003003a 0x4400c80030216 0x163ec80070012 0x1e0028e4f0005) (w 0x26f470d89f51191 0x220426886530042 0x1400386a103be 0x2072004c003001e)))))))) (q (q (q (q (w 0x3c1b489471b8e 0x1a840ef84d11102 0x206a008c003000a 0x44089882d1c52) (w 0x1344003800901ba 0x3c25581df1102 0x1e00180050d42 0xa41d485ef001d)) (q (w 0x13443e687a70faa 0x14010800709ae 0x1f3a002c7d70006 0x2c00b40018002) (w 0x1f2a003c7c90006 0x40018007001a 0x1406d802a8003 0x63e780010052))) (q (q (w 0xf8430540078026 0x28cc2aa86270706 0x1400080070b62 0x240df80648013) (w 0xa42d888f3066e 0x264c58007000a 0x1834058897d0ab1 0x2f9c001806f0a4e)) (q (w 0x1c2d8865b1932 0x3b9419080050002 0x16c44798009021a 0x540008007000a) (w 0x263e480090052 0x6c1058c510fa9 0x22bc2ef8417009e 0xa42d888f3066e)))) (q (q (w 0x432984ab000a 0x1552005c009000e 0x6fc10a8a1911ba 0x1f54032864d0036) (w 0x22bc2ee8417009e 0x87c00486530956 0xa459683370b62 0x1400380010016)) (w 0x28c76c40078fb2 0x600380010006 0x1f540008bab0009 0x70042)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h28 h31 h36 h44 h47 h52 h58 h59 h63 h64 h78 h92 h108 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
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
  have u95 := (R u31 Z1553 31)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2696052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4026,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z959 u17 17),(R u37 Z1906 37),Z2863⟩,⟨(R Z192 u100 100),(R u31 (R u21 Z1144 21) 31),(R Z2086 u33 33),Z3192⟩,⟨Z516,(R (R Z1338 u92 92) u122 122),Z2343,Z3517⟩,⟨Z755,Z1606,Z2636,Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4056,(R u65 Z63 65),(R u65 Z63 65)⟩,Z992,(R u101 Z1941 101),(R u57 Z2923 57)⟩,⟨(R Z375 u136 136),Z1199,(R u108 Z2154 108),Z3307⟩,⟨Z539,(R u31 (R u21 Z1449 21) 31),Z2421,Z3603⟩,⟨Z797,Z1712,Z2688,Z3911⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4116,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1041 u92 92),(R u101 Z2000 101),(R u121 Z2944 121)⟩,⟨(R u65 Z434 65),Z1223,(R u108 Z2205 108),Z3326⟩,⟨Z559,Z1513,(R u57 Z2490 57),Z3661⟩,⟨Z894,Z1765,(R Z2776 u53 53),Z3938⟩⟩,⟨⟨⟨Z155,Z4141,Z155,Z155⟩,(R u85 Z1104 85),Z2046,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R Z481 u14 14),(R u121 Z1271 121),(R u108 (R Z2275 u100 100) 108),Z3449⟩,⟨(R u108 Z609 108),(R u31 Z1556 31),Z2586,Z3756⟩,⟨Z925,(R u36 Z1819 36),Z2812,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4032,(R u65 Z19 65),(R u65 Z19 65)⟩,Z969,(R u37 Z1911 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R (R Z297 u69 69) u78 78),(R u85 Z1167 85),(R u121 Z2102 121),(R Z3206 u122 122)⟩,⟨Z520,(R u31 Z1352 31),(R Z2354 u14 14),Z3524⟩,⟨(R Z774 u95 95),Z1620,Z2643,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4062,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1971 37),(R u57 Z2927 57)⟩,⟨Z400,Z1205,(R Z2168 u122 122),(R Z3311 u127 127)⟩,⟨Z544,(R u31 (R u21 Z1462 21) 31),Z2450,Z3609⟩,⟨Z808,(R u36 Z1726 36),(R Z2697 u100 100),Z3919⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4122,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1060 85),Z2019,(R u121 Z3029 121)⟩,⟨(R u65 Z449 65),Z1227,(R u108 Z2253 108),Z3372⟩,⟨Z567,(R Z1524 u14 14),Z2541,Z3668⟩,⟨Z898,(R u36 Z1773 36),Z2792,(R (R Z3945 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4150,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1109 85),Z2053,(R u121 Z3150 121)⟩,⟨Z495,(R Z1282 u81 81),(R u37 Z2285 37),Z3473⟩,⟨Z656,(R u63 (R u31 Z1560 31) 63),(R Z2592 u122 122),Z3773⟩,⟨(R Z930 u81 81),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u63 Z2823 63),Z3972⟩⟩⟩,⟨⟨⟨⟨Z35,Z4042,Z35,Z35⟩,Z980,(R u101 Z1933 101),Z2897⟩,⟨Z334,Z1182,Z2122,(R u63 (R u31 Z3226 31) 63)⟩,⟨Z528,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2369,Z3547⟩,⟨Z782,Z1648,Z2674,Z3900⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4070,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1018,(R u101 Z1986 101),(R u121 Z2936 121)⟩,⟨Z405,Z1215,(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),(R Z3315 u127 127)⟩,⟨Z548,(R u85 Z1490 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3613⟩,⟨Z812,Z1732,Z2764,Z3925⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4129,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,(R u36 Z2024 36),(R Z3050 u127 127)⟩,⟨Z462,Z1235,(R u108 Z2261 108),Z3415⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1533,Z2560,Z3697⟩,⟨(R Z904 u17 17),Z1785,Z2797,(R (R Z3952 u14 14) u78 78)⟩⟩,⟨⟨⟨Z172,Z4163,Z172,Z172⟩,Z1129,(R Z2060 u100 100),Z3168⟩,⟨Z505,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3491⟩,⟨(R (R Z665 u69 69) u78 78),(R u31 Z1565 31),Z2610,Z3813⟩,⟨Z936,(R u37 Z1873 37),Z2838,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4048,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z985 u81 81),(R u101 Z1937 101),Z2908⟩,⟨Z344,Z1191,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3303⟩,⟨Z533,(R (R Z1390 u92 92) u95 95),Z2412,Z3557⟩,⟨Z787,(R (R Z1655 u92 92) u95 95),Z2680,Z3907⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4076,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1037 u92 92),(R u101 Z1996 101),(R u121 Z2940 121)⟩,⟨(R u1 Z415 1),Z1219,(R u108 Z2198 108),Z3321⟩,⟨Z555,Z1501,(R u108 Z2479 108),Z3641⟩,⟨Z823,Z1757,Z2768,Z3932⟩⟩,⟨⟨⟨Z149,Z4134,Z149,Z149⟩,(R u21 Z1081 21),(R u36 Z2030 36),Z3105⟩,⟨Z474,(R u57 Z1251 57),(R u108 (R Z2270 u100 100) 108),Z3428⟩,⟨(R u108 Z598 108),Z1544,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3743⟩,⟨Z921,Z1810,(R Z2803 u117 117),(R (R Z3958 u14 14) u78 78)⟩⟩,⟨⟨Z181,(R u31 (R u21 Z1140 21) 31),(R u57 Z2074 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z511 u78 78),Z1319,Z2332,Z3500⟩,⟨Z724,(R u63 (R u31 Z1571 31) 63),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3818⟩,⟨Z945,(R u101 Z1891 101),(R (R Z2856 u117 117) u127 127),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4027,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z962 u17 17),(R u37 Z1907 37),Z2869⟩,⟨(R Z193 u100 100),(R u85 Z1156 85),(R u121 Z2093 121),Z3193⟩,⟨Z517,(R Z1339 u122 122),Z2346,Z3519⟩,⟨Z768,(R u31 Z1608 31),Z2639,Z3825⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4057,(R u65 Z64 65),(R u65 Z64 65)⟩,Z995,(R u37 Z1959 37),(R u57 Z2924 57)⟩,⟨(R Z376 u136 136),Z1200,(R u108 Z2156 108),Z3308⟩,⟨Z541,(R u21 Z1456 21),Z2426,Z3604⟩,⟨(R Z798 u14 14),(R u36 Z1723 36),Z2691,Z3914⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4117,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1044 21),Z2011,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u65 Z437 65),Z1224,Z2222,Z3327⟩,⟨Z560,Z1515,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3663⟩,⟨Z895,(R u36 Z1770 36),(R Z2777 u53 53),(R (R Z3940 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4144,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1106 85),Z2047,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R Z484 u14 14),(R u121 Z1274 121),Z2276,Z3469⟩,⟨(R Z612 u92 92),(R u63 (R u31 Z1557 31) 63),(R Z2588 u122 122),Z3765⟩,⟨Z927,(R u36 Z1822 36),Z2813,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4034,(R u65 Z21 65),(R u65 Z21 65)⟩,Z970,(R u37 Z1913 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R (R Z298 u69 69) u78 78),(R u85 Z1168 85),(R u121 Z2106 121),(R Z3207 u122 122)⟩,⟨Z521,(R u31 Z1353 31),Z2358,Z3525⟩,⟨(R Z775 u95 95),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2644,Z3895⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4063,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1974 37),(R u57 Z2928 57)⟩,⟨Z402,Z1206,Z2170,(R Z3312 u127 127)⟩,⟨Z545,(R u21 Z1464 21),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3610⟩,⟨Z809,(R u36 Z1727 36),(R Z2698 u100 100),Z3922⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4124,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1062 85),Z2020,(R u121 Z3039 121)⟩,⟨(R u65 Z450 65),Z1228,(R u108 Z2255 108),Z3376⟩,⟨Z570,(R Z1525 u14 14),Z2547,Z3670⟩,⟨Z899,(R u36 Z1774 36),Z2793,(R (R Z3946 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4151,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1110 85),Z2057,(R (R Z3155 u117 117) u127 127)⟩,⟨Z499,Z1288,(R (R Z2299 u47 47) u173 173),Z3475⟩,⟨Z657,(R u31 Z1561 31),(R Z2593 u122 122),Z3774⟩,⟨(R Z931 u81 81),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u63 Z2824 63),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4043,(R u1 Z37 1),(R u1 Z37 1)⟩,Z981,(R u101 Z1934 101),Z2898⟩,⟨Z335,Z1187,Z2124,(R (R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z530,Z1381,Z2372,Z3548⟩,⟨Z783,Z1652,Z2675,Z3901⟩⟩,⟨⟨⟨Z87,Z4071,Z87,Z87⟩,Z1027,(R u101 Z1987 101),(R u121 Z2937 121)⟩,⟨Z406,Z1216,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3317⟩,⟨Z550,(R u85 Z1493 85),(R u108 Z2467 108),Z3632⟩,⟨Z813,(R Z1737 u33 33),Z2765,Z3929⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4130,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1077 21),Z2025,Z3052⟩,⟨Z463,(R u57 Z1239 57),(R u108 Z2262 108),Z3417⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1537,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3701⟩,⟨(R Z906 u17 17),(R Z1791 u33 33),Z2798,(R (R Z3953 u14 14) u78 78)⟩⟩,⟨⟨Z173,(R u21 Z1130 21),Z2064,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z507 u78 78),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2325,Z3495⟩,⟨(R (R Z666 u69 69) u78 78),(R u63 (R u31 Z1566 31) 63),Z2613,Z3814⟩,⟨Z941,(R u37 Z1879 37),Z2839,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4050,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z988 u81 81),(R u101 Z1938 101),Z2909⟩,⟨Z346,Z1193,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3304⟩,⟨Z534,(R Z1391 u92 92),Z2413,Z3560⟩,⟨Z794,(R Z1656 u95 95),Z2682,Z3908⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4077,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1038,(R u101 Z1997 101),(R u121 Z2941 121)⟩,⟨(R u1 Z420 1),Z1220,(R u108 Z2200 108),Z3322⟩,⟨Z556,Z1504,(R u108 Z2480 108),Z3644⟩,⟨(R Z825 u78 78),Z1758,Z2769,Z3933⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4137,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1083 21),Z2031,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z475,(R Z1256 u17 17),(R u108 (R Z2271 u100 100) 108),Z3430⟩,⟨(R u108 Z600 108),(R Z1547 u78 78),Z2574,Z3746⟩,⟨Z922,Z1811,(R Z2804 u117 117),(R (R Z3959 u14 14) u78 78)⟩⟩,⟨⟨Z184,(R u21 Z1141 21),(R u57 Z2076 57),Z3186⟩,⟨Z512,Z1331,Z2335,Z3501⟩,⟨(R u31 Z727 31),(R u63 (R u31 Z1572 31) 63),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3820⟩,⟨Z946,(R u101 Z1895 101),(R (R Z2858 u117 117) u127 127),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4030,(R u1 Z9 1),(R u1 Z9 1)⟩,Z967,(R u37 Z1908 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R (R Z272 u5 5) u14 14),(R u85 Z1158 85),(R u121 Z2096 121),Z3204⟩,⟨Z518,(R (R Z1340 u92 92) u122 122),(R Z2351 u14 14),Z3521⟩,⟨(R Z771 u95 95),(R u31 Z1609 31),Z2641,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4058,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1001,(R u37 Z1961 37),(R u57 Z2925 57)⟩,⟨(R Z377 u136 136),Z1201,(R u108 Z2158 108),Z3309⟩,⟨Z542,(R u31 (R u21 Z1458 21) 31),(R Z2429 u127 127),Z3606⟩,⟨(R Z800 u14 14),(R u36 Z1724 36),(R Z2694 u100 100),Z3916⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4120,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1046 21),(R u36 Z2016 36),(R u121 Z3027 121)⟩,⟨(R u65 Z443 65),Z1225,(R u108 Z2250 108),Z3328⟩,⟨Z565,Z1518,(R u121 Z2516 121),Z3665⟩,⟨Z896,(R u36 Z1771 36),(R Z2778 u53 53),(R (R Z3943 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4145,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1107 85),Z2051,(R u121 Z3137 121)⟩,⟨Z488,(R u121 Z1277 121),(R u37 Z2281 37),Z3470⟩,⟨(R (R Z639 u5 5) u14 14),(R u31 Z1558 31),(R Z2589 u122 122),Z3767⟩,⟨Z928,(R u36 Z1825 36),(R u63 Z2814 63),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4035,(R u65 Z25 65),(R u65 Z25 65)⟩,Z971,(R u37 Z1914 37),Z2886⟩,⟨(R Z326 u5 5),(R u85 Z1171 85),(R Z2112 u97 97),(R Z3209 u122 122)⟩,⟨Z522,Z1355,Z2361,Z3545⟩,⟨(R Z776 u95 95),Z1646,Z2645,(R (R Z3896 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4068,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R Z1983 u47 47) u167 167),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z403,Z1213,Z2185,(R Z3313 u127 127)⟩,⟨Z546,(R u85 Z1481 85),(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3611⟩,⟨Z810,(R u36 Z1728 36),(R Z2699 u100 100),Z3923⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4125,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1066 85),(R u36 Z2022 36),(R u121 Z3040 121)⟩,⟨Z455,Z1230,(R u108 Z2256 108),Z3385⟩,⟨Z576,Z1527,Z2548,Z3690⟩,⟨Z901,(R u36 Z1775 36),Z2794,(R (R Z3950 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4152,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1111 85),(R Z2058 u100 100),Z3158⟩,⟨Z500,Z1296,(R u101 Z2311 101),Z3488⟩,⟨Z660,(R u63 (R u31 Z1562 31) 63),Z2594,Z3810⟩,⟨(R Z932 u81 81),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u63 Z2826 63),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4046,(R u1 Z38 1),(R u1 Z38 1)⟩,Z982,(R u101 Z1935 101),Z2902⟩,⟨Z336,Z1188,Z2135,Z3301⟩,⟨Z531,(R (R Z1388 u92 92) u95 95),(R Z2379 u78 78),Z3550⟩,⟨Z784,(R (R Z1653 u92 92) u95 95),Z2677,Z3902⟩⟩,⟨⟨⟨Z88,Z4072,Z88,Z88⟩,Z1031,(R u101 Z1988 101),(R u121 Z2938 121)⟩,⟨(R u1 Z408 1),Z1217,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3318⟩,⟨Z551,(R Z1496 u95 95),(R u108 Z2468 108),Z3635⟩,⟨Z820,Z1755,Z2766,Z3930⟩⟩,⟨⟨⟨Z141,Z4131,Z141,Z141⟩,(R u21 Z1078 21),(R u36 Z2028 36),(R u108 Z3095 108)⟩,⟨Z469,(R u57 Z1242 57),(R u108 Z2265 108),Z3420⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1539,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3703⟩,⟨(R Z908 u17 17),Z1808,Z2799,(R (R Z3954 u14 14) u78 78)⟩⟩,⟨⟨Z175,(R u31 (R u21 Z1131 21) 31),(R u57 Z2067 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z508 u78 78),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2329,Z3496⟩,⟨(R (R Z668 u69 69) u78 78),(R u63 (R u31 Z1569 31) 63),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3816⟩,⟨Z943,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2842,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4054,(R u1 Z45 1),(R u1 Z45 1)⟩,Z989,(R u101 Z1939 101),Z2910⟩,⟨(R Z349 u69 69),Z1195,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3305⟩,⟨Z537,(R (R Z1392 u92 92) u95 95),Z2415,Z3598⟩,⟨Z795,(R (R Z1657 u92 92) u95 95),Z2684,Z3909⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4114,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1039 u92 92),(R u101 Z1998 101),(R u121 Z2942 121)⟩,⟨(R u1 Z421 1),Z1221,(R u108 Z2201 108),Z3323⟩,⟨Z557,Z1507,Z2485,Z3649⟩,⟨(R Z829 u78 78),(R (R Z1760 u97 97) u100 100),Z2770,Z3936⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4138,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1085 21),Z2035,(R u57 Z3111 57)⟩,⟨Z479,(R u121 Z1265 121),(R u108 Z2272 108),Z3445⟩,⟨(R u108 Z604 108),(R Z1550 u78 78),Z2580,Z3747⟩,⟨Z923,(R (R Z1813 u97 97) u100 100),Z2806,Z3963⟩⟩,⟨⟨(R Z189 u100 100),(R u21 Z1142 21),(R u57 Z2080 57),Z3187⟩,⟨Z513,(R (R Z1336 u92 92) u122 122),Z2340,Z3505⟩,⟨(R u31 Z730 31),(R u63 (R u31 Z1573 31) 63),Z2627,Z3821⟩,⟨Z956,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2859,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4031,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z968,(R u37 Z1910 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z285,(R u85 Z1159 85),(R u121 Z2100 121),(R Z3205 u122 122)⟩,⟨Z519,Z1341,(R Z2353 u14 14),Z3522⟩,⟨(R Z773 u95 95),(R u31 Z1614 31),Z2642,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4061,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1970 37),(R u57 Z2926 57)⟩,⟨Z387,Z1203,Z2161,Z3310⟩,⟨Z543,(R u31 (R u21 Z1461 21) 31),Z2435,Z3608⟩,⟨(R Z801 u14 14),(R u36 Z1725 36),(R Z2696 u100 100),(R (R Z3918 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4121,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u36 Z2017 36),(R u121 Z3028 121)⟩,⟨(R u65 Z447 65),Z1226,(R u108 Z2252 108),Z3351⟩,⟨Z566,(R Z1521 u14 14),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3666⟩,⟨Z897,(R u36 Z1772 36),Z2790,(R (R Z3944 u14 14) u78 78)⟩⟩,⟨⟨⟨Z158,Z4146,Z158,Z158⟩,(R u85 Z1108 85),Z2052,(R u121 Z3138 121)⟩,⟨Z489,(R u121 Z1280 121),(R u37 Z2284 37),Z3471⟩,⟨(R (R Z642 u5 5) u14 14),(R u31 Z1559 31),(R Z2591 u122 122),Z3769⟩,⟨Z929,(R u36 Z1831 36),(R u63 Z2815 63),Z3971⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4041,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z972,(R u101 Z1932 101),Z2894⟩,⟨Z331,(R Z1180 u95 95),Z2117,(R Z3210 u122 122)⟩,⟨Z525,(R u31 Z1358 31),Z2367,Z3546⟩,⟨Z777,Z1647,Z2646,Z3897⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4069,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1016,(R u101 Z1985 101),(R u121 Z2935 121)⟩,⟨Z404,Z1214,(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),(R Z3314 u127 127)⟩,⟨Z547,(R u85 Z1482 85),(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3612⟩,⟨Z811,Z1729,Z2753,Z3924⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4126,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u36 Z2023 36),(R u121 Z3041 121)⟩,⟨Z459,Z1231,(R u108 Z2259 108),Z3412⟩,⟨(R (R Z587 u44 44) u140 140),Z1530,Z2551,Z3694⟩,⟨Z903,Z1782,Z2796,(R (R Z3951 u14 14) u78 78)⟩⟩,⟨⟨⟨Z162,Z4162,Z162,Z162⟩,(R u85 Z1112 85),(R Z2059 u100 100),Z3166⟩,⟨Z501,Z1305,(R u101 Z2320 101),Z3489⟩,⟨Z663,(R u63 (R u31 Z1563 31) 63),Z2606,Z3811⟩,⟨(R Z934 u81 81),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R Z2829 u53 53),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4047,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z983 u81 81),(R u101 Z1936 101),Z2907⟩,⟨Z343,Z1189,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3302⟩,⟨Z532,(R (R Z1389 u92 92) u95 95),Z2409,Z3551⟩,⟨Z786,(R (R Z1654 u92 92) u95 95),Z2678,Z3903⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4075,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1036 u92 92),(R u101 Z1995 101),(R u121 Z2939 121)⟩,⟨(R u1 Z411 1),Z1218,(R u108 Z2197 108),Z3319⟩,⟨Z554,Z1500,(R u108 Z2474 108),Z3639⟩,⟨Z822,Z1756,Z2767,Z3931⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4133,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1080 21),(R u36 Z2029 36),(R (R Z3100 u92 92) u122 122)⟩,⟨Z473,(R u57 Z1245 57),(R u108 Z2268 108),Z3427⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1541,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3742⟩,⟨Z920,Z1809,(R Z2802 u117 117),(R (R Z3957 u14 14) u78 78)⟩⟩,⟨⟨Z179,(R u21 Z1133 21),(R u57 Z2070 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z510 u78 78),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2330,Z3498⟩,⟨(R (R Z669 u69 69) u78 78),(R u31 Z1570 31),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3817⟩,⟨Z944,(R u101 Z1889 101),Z2851,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4055,(R u65 Z62 65),(R u65 Z62 65)⟩,Z990,(R u101 Z1940 101),Z2911⟩,⟨Z373,Z1197,Z2152,Z3306⟩,⟨Z538,(R Z1393 u95 95),Z2417,Z3601⟩,⟨Z796,(R Z1658 u92 92),Z2686,Z3910⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4115,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1040 u92 92),(R u101 Z1999 101),(R u121 Z2943 121)⟩,⟨(R Z429 u137 137),Z1222,(R u108 Z2202 108),Z3325⟩,⟨Z558,Z1511,Z2488,Z3651⟩,⟨Z883,(R (R Z1761 u97 97) u100 100),Z2771,Z3937⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4139,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1103 85),Z2045,(R u57 Z3112 57)⟩,⟨(R Z480 u14 14),(R u121 Z1268 121),(R u108 (R Z2274 u100 100) 108),Z3447⟩,⟨(R u108 Z606 108),(R u31 Z1554 31),Z2583,Z3749⟩,⟨Z924,(R (R Z1814 u97 97) u100 100),(R u63 Z2811 63),Z3964⟩⟩,⟨⟨(R Z191 u100 100),(R u31 (R u21 Z1143 21) 31),(R u57 Z2083 57),Z3188⟩,⟨Z515,(R (R Z1337 u92 92) u122 122),Z2341,Z3506⟩,⟨(R u31 Z736 31),(R u31 Z1574 31),Z2630,Z3823⟩,⟨(R Z957 u17 17),Z1905,Z2862,Z4025⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
