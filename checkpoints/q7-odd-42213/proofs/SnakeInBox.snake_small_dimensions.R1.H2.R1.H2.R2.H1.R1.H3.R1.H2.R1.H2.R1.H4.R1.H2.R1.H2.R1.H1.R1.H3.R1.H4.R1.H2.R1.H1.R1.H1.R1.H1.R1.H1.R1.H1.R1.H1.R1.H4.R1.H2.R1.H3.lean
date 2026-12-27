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
private def s2696052 : Store4 := (node (node (node (node (node (lf 57349) (lf 35737416605737) (lf 1843297) (lf 1753174)) (node (lf 1812111379) (lf 68723839311931) (lf 7584211023) (lf 136354743648356)) (node (lf 720660063086346376) (lf 55531042021381) (lf 3252619) (lf 720660063086346376)) (node (lf 10847144907794660253702) (lf 101553901350691461298487312) (lf 3162443) (lf 10847144907794660253702))) (node (node (lf 11074084997) (lf 132504104607917) (lf 59380406698020) (lf 136350046027806)) (node (lf 10182836929063844724740) (lf 35738356244511) (lf 132507057660081) (lf 10182836929063844724740)) (node (lf 18144022437905) (lf 117661570228358) (lf 3277079) (lf 18144022437905)) (node (lf 97318121808009) (lf 50583239802948) (lf 3162467) (lf 97318121808009))) (node (node (lf 1122313) (lf 32988906012692) (lf 127558852591782) (lf 123157516910646)) (node (lf 47832447000599) (lf 106115691405471) (lf 1876149) (lf 47832447000599)) (node (lf 123705863954577) (lf 14631420108) (lf 3326247) (lf 123705863954577)) (node (lf 7315267629) (lf 16711950549) (lf 3187075) (lf 7315267629))) (node (node (lf 92919001325701) (lf 12282282134) (lf 62129722466349) (lf 125358553464916)) (node (lf 100615985488019) (lf 106115691323553) (lf 8255299647) (lf 100615985488019)) (node (lf 99517413531813) (lf 5302181903) (lf 3244349) (lf 99517413531813)) (node (lf 4228243471) (lf 68725987057755) (lf 98966247473176) (lf 4228243471)))) (node (node (node (lf 1106053) (lf 62126769446953) (lf 6510215200) (lf 1966192)) (node (lf 5570224147) (lf 68723839311917) (lf 13503521126143398363182) (lf 5570224147)) (node (lf 120409073868947) (lf 1630279) (lf 3326211) (lf 120409073868947)) (node (lf 127005875314855) (lf 132506252353681) (lf 3293515) (lf 127005875314855))) (node (node (lf 1543577607) (lf 132504104607889) (lf 1892455) (lf 123156577386536)) (node (lf 117110136316053) (lf 35738356146207) (lf 811091) (lf 117110136316053)) (node (lf 53328528793617) (lf 5436399625) (lf 3211553) (lf 53328528793617)) (node (lf 1044931881915957384) (lf 1761367) (lf 3178861) (lf 1044931881915957384))) (node (node (lf 2751537159) (lf 1499191) (lf 136905372803303) (lf 136351656640566)) (node (lf 47830836371463) (lf 105015911309471) (lf 8389615707) (lf 47830836371463)) (node (lf 123708011454609) (lf 7315529805) (lf 3260715) (lf 123708011454609)) (node (lf 15906250925) (lf 136354475983060) (lf 86871082516496) (lf 15906250925))) (node (node (lf 756688309946753156) (lf 4094124059) (lf 13429788193594314162220) (lf 138552693194836)) (node (lf 118209782145159) (lf 9445602264933595480224) (lf 901182) (lf 118209782145159)) (node (lf 125906229469349) (lf 1712209) (lf 3244351) (lf 125906229469349)) (node (lf 16040468655) (lf 68725987057741) (lf 117657945423896) (lf 16040468655)))) (node (node (node (lf 1409359877) (lf 91882494649641645491191824) (lf 6913040483) (lf 100066161770526)) (node (lf 1220629) (lf 11658900734477227950124) (lf 1974385) (lf 1220629)) (node (lf 34636831121435) (lf 6912925767) (lf 3178765) (lf 34636831121435)) (node (lf 26940786663461) (lf 5704933395) (lf 3162451) (lf 26940786663461))) (node (node (lf 2617434119) (lf 3557187603) (lf 61029808136231) (lf 105565196386356)) (node (lf 17044108140563) (lf 4228341815) (lf 2072825) (lf 17044108140563)) (node (lf 53330676293657) (lf 5369282568) (lf 3195173) (lf 53330676293657)) (node (lf 483375) (lf 5839044630) (lf 3342701) (lf 483375))) (node (node (lf 2751537157) (lf 34088551858214) (lf 1117024664621465828) (lf 123158187999296)) (node (lf 84023517438318590189256710) (lf 35738356260897) (lf 2072701) (lf 84023517438318590189256710)) (node (lf 29139809902597) (lf 6241755149) (lf 3211569) (lf 29139809902597)) (node (lf 8707709976289488437388) (lf 1794139) (lf 116557896908816) (lf 8707709976289488437388))) (node (node (lf 96217938927759) (lf 8254906427) (lf 139104396091597) (lf 131955757547606)) (node (lf 18143619768329) (lf 5704884293) (lf 141303419248833) (lf 18143619768329)) (node (lf 30239724216359) (lf 53331750412305) (lf 3178821) (lf 30239724216359)) (node (lf 16040583343) (lf 12839492372788973043788) (lf 136349643374616) (lf 16040583343)))) (node (node (node (lf 4630683653) (lf 132504104607919) (lf 59930162520101) (lf 123155906297886)) (node (lf 29138736029701) (lf 139101174472885) (lf 62129789829200) (lf 29138736029701)) (node (lf 105014032031895) (lf 56630687883271) (lf 3227925) (lf 105014032031895)) (node (lf 26391030841380) (lf 12470404365078758055954) (lf 3277149) (lf 26391030841380))) (node (node (lf 13355786375) (lf 1482805) (lf 60480052314150) (lf 138550545711156)) (node (lf 30238650343447) (lf 4228309023) (lf 2072805) (lf 30238650343447)) (node (lf 10625756967207516225552) (lf 181425459019852) (lf 3162407) (lf 10625756967207516225552)) (node (lf 12483674284) (lf 14430150809) (lf 3285391) (lf 12483674284))) (node (node (lf 2751668233) (lf 105015642742935) (lf 62129722662989) (lf 136352327729216)) (node (lf 118208171548823) (lf 35738289143840) (lf 68727664902204) (lf 118208171548823)) (node (lf 55528894275589) (lf 1695823) (lf 3326257) (lf 55528894275589)) (node (lf 7449485359) (lf 549489738181656602) (lf 138548129792016) (lf 7449485359))) (node (node (lf 2951695242168969052172) (lf 12819325083) (lf 1080994217999302828) (lf 131956428636256)) (node (lf 13745371906056) (lf 5704818693) (lf 3162371) (lf 13745371906056)) (node (lf 56627600613383) (lf 62128917192781) (lf 3162439) (lf 56627600613383)) (node (lf 26941189333009) (lf 123710025195735) (lf 1474612) (lf 26941189333009))))) (node (node (node (node (lf 155653) (lf 62125695672361) (lf 53332555735073) (lf 1835104)) (node (lf 5570207763) (lf 68723570860085) (lf 7584210991) (lf 138553766936676)) (node (lf 1270064576834289691) (lf 11953940565911115702276) (lf 3260675) (lf 1270064576834289691)) (node (lf 10847144912193109417990) (lf 132506252353743) (lf 3195211) (lf 10847144912193109417990))) (node (node (lf 11074117765) (lf 106114751733905) (lf 55531914428452) (lf 138549069316126)) (node (lf 10182981044251920580612) (lf 4362592315) (lf 1007715) (lf 10182981044251920580612)) (node (lf 35736342749209) (lf 126457663250566) (lf 3293463) (lf 35736342749209)) (node (lf 792726454291169416) (lf 50583239802900) (lf 3228003) (lf 792726454291169416))) (node (node (lf 1140924423) (lf 29140413874196) (lf 130857387475110) (lf 125356540198966)) (node (lf 30238650327059) (lf 106115691372719) (lf 1745077) (lf 30238650327059)) (node (lf 123708011454623) (lf 1679437) (lf 3162411) (lf 123708011454623)) (node (lf 4094009381) (lf 15101239449) (lf 3219847) (lf 4094009381))) (node (node (lf 92919001391241) (lf 104465886920854) (lf 68726792429645) (lf 126458065109076)) (node (lf 118209782145171) (lf 869299194305052832) (lf 999534) (lf 118209782145171)) (node (lf 95119098552453) (lf 7449731087) (lf 3309885) (lf 95119098552453)) (node (lf 7449600047) (lf 68725718605909) (lf 100065759117336) (lf 7449600047)))) (node (node (node (lf 1204357) (lf 62125695639569) (lf 53332488618016) (lf 2031736)) (node (lf 3025491222364862709779) (lf 68723570810925) (lf 132507192058063) (lf 3025491222364862709779)) (node (lf 102265185853586) (lf 5839118407) (lf 3350935) (lf 102265185853586)) (node (lf 127005875364007) (lf 1080978823360118928) (lf 3342667) (lf 127005875364007))) (node (node (lf 2617319431) (lf 8855234388183685070992) (lf 61029808365639) (lf 125355600674856)) (node (lf 954862087250813074) (lf 4362592303) (lf 811059) (lf 954862087250813074)) (node (lf 53330676293663) (lf 5436383241) (lf 3244321) (lf 53330676293663)) (node (lf 1044931881915941000) (lf 5839142982) (lf 3195245) (lf 1044931881915941000))) (node (node (lf 1140924421) (lf 34638307680279) (lf 132506789404841) (lf 138550679928886)) (node (lf 47832447049751) (lf 105015642808479) (lf 8389615675) (lf 47832447049751)) (node (lf 1351717) (lf 6241755205) (lf 3309867) (lf 1351717)) (node (lf 15906218149) (lf 1117015867253227672) (lf 92368640737296) (lf 15906218149))) (node (node (lf 1207006484530044932) (lf 8254890043) (lf 13429788191944442740780) (lf 123159664394326)) (node (lf 1253401) (lf 1153027620231053472) (lf 141304224686305) (lf 1253401)) (node (lf 125905424130181) (lf 6510223439) (lf 3277119) (lf 125905424130181)) (node (lf 12819226791) (lf 68725718556749) (lf 123155503644696) (lf 12819226791)))) (node (node (node (lf 2483101701) (lf 106114751783081) (lf 194620404039779) (lf 105563719991326)) (node (lf 29138736029715) (lf 106115557187765) (lf 62129856946257) (lf 29138736029715)) (node (lf 34636831121431) (lf 5839052807) (lf 3260685) (lf 34636831121431)) (node (lf 22542605918217) (lf 6107619411) (lf 3227987) (lf 22542605918217))) (node (node (lf 4764917767) (lf 3959873587) (lf 60480052543558) (lf 123157382692916)) (node (lf 30238247673875) (lf 4228341791) (lf 2040037) (lf 30238247673875)) (node (lf 53330676293649) (lf 5369266184) (lf 3227941) (lf 53330676293649)) (node (lf 163831125229612) (lf 122060220711062) (lf 3162479) (lf 163831125229612))) (node (node (lf 22541666230281) (lf 34088551858198) (lf 1117024664621465768) (lf 125357211287616)) (node (lf 84023517546408279781031942) (lf 35738356162593) (lf 68727732019293) (lf 84023517546408279781031942)) (node (lf 55528894308389) (lf 15906513101) (lf 3244337) (lf 55528894308389)) (node (lf 1433647) (lf 6241869907) (lf 117657408552976) (lf 1433647))) (node (node (lf 927837190414786694) (lf 3959840795) (lf 139104396091565) (lf 138552827412566)) (node (lf 18143619751945) (lf 6778626117) (lf 1157563659344281824) (lf 18143619751945)) (node (lf 56628003282983) (lf 6510223437) (lf 3227973) (lf 56628003282983)) (node (lf 8781505959783715618958) (lf 139103322218715) (lf 138548666662936) (lf 8781505959783715618958)))) (node (node (node (lf 4630814725) (lf 106114751766697) (lf 55531981545509) (lf 125354929586206)) (node (lf 46730922074117) (lf 139101174472877) (lf 62129789829168) (lf 46730922074117)) (node (lf 105014032031887) (lf 12027736550504854511622) (lf 3277077) (lf 105014032031887)) (node (lf 22542538801160) (lf 1744981) (lf 3293533) (lf 22542538801160))) (node (node (lf 11208351879) (lf 29140480991253) (lf 130857454854342) (lf 105565330604086)) (node (lf 47830836387863) (lf 4228243487) (lf 2072789) (lf 47830836387863)) (node (lf 88521357598865) (lf 1695949) (lf 3211559) (lf 88521357598865)) (node (lf 1417261) (lf 16711950551) (lf 3309935) (lf 1417261))) (node (node (lf 79790579942186610048679940) (lf 104465886920854) (lf 62129722662957) (lf 138551351017536)) (node (lf 100615582834823) (lf 35738289045536) (lf 68727664771132) (lf 100615582834823)) (node (lf 10773132750418941878276) (lf 5436465223) (lf 3227955) (lf 10773132750418941878276)) (node (lf 4228243495) (lf 122060556427418) (lf 1245208) (lf 4228243495))) (node (node (lf 6493974569610265067656) (lf 104466222637210) (lf 1957999) (lf 138553498501216)) (node (lf 17593863946248) (lf 6778560517) (lf 3187075) (lf 17593863946248)) (node (lf 56628540203047) (lf 7584096337) (lf 3211591) (lf 56628540203047)) (node (lf 62125695688745) (lf 123710025162959) (lf 1490998) (lf 62125695688745))))) (node (node (node (node (lf 155655) (lf 35737416605713) (lf 6510313552) (lf 1867876)) (node (lf 1812127763) (lf 35738221977645) (lf 7449927759) (lf 138553901154406)) (node (lf 120407194820755) (lf 125358554316997) (lf 3293443) (lf 120407194820755)) (node (lf 100617059377319) (lf 123709085573265) (lf 3244363) (lf 100617059377319))) (node (node (lf 13221601413) (lf 132504104607913) (lf 59380406452260) (lf 98967321215016)) (node (lf 10182981059645083369476) (lf 35738356211759) (lf 1007699) (lf 10182981059645083369476)) (node (lf 53328528793625) (lf 5436399685) (lf 3326231) (lf 53328528793625)) (node (lf 1044931881915957412) (lf 46734747664404) (lf 3309923) (lf 1044931881915957412))) (node (node (lf 22541666164743) (lf 32988905898004) (lf 136904835916005) (lf 126456051843126)) (node (lf 47830836371475) (lf 106115691372703) (lf 2039929) (lf 47830836371475)) (node (lf 106113677861009) (lf 5436448837) (lf 3195179) (lf 106113677861009)) (node (lf 7315234853) (lf 16711852185) (lf 83572547584016) (lf 7315234853))) (node (node (lf 756683911430455428) (lf 4228358203) (lf 68726792429613) (lf 131955623329876)) (node (lf 100615985488007) (lf 1153027620231151792) (lf 8188182590) (lf 100615985488007)) (node (lf 125905692598437) (lf 495439944778039310) (lf 3326269) (lf 125905692598437)) (node (lf 4058562945784431820814) (lf 53332555767885) (lf 105563317338136) (lf 4058562945784431820814)))) (node (node (node (lf 1204359) (lf 91880723694654925561987088) (lf 15101304993) (lf 2064508)) (node (lf 10403111059) (lf 11658630518499585720364) (lf 131407143362735) (lf 10403111059)) (node (lf 119857371898002) (lf 6912860231) (lf 3178761) (lf 119857371898002)) (node (lf 127005875298439) (lf 5839167571) (lf 3211601) (lf 127005875298439))) (node (node (lf 4764803079) (lf 3691421747) (lf 61029808365607) (lf 138549740404776)) (node (lf 954862087250813060) (lf 4362592287) (lf 679987) (lf 954862087250813060)) (node (lf 35736342700049) (lf 5369282628) (lf 3293473) (lf 35736342700049)) (node (lf 385069) (lf 5839142934) (lf 3244397) (lf 385069))) (node (node (lf 22541666164741) (lf 30239992635415) (lf 136904835915945) (lf 116561118134336)) (node (lf 47832446984199) (lf 1581121) (lf 1007707) (lf 47832446984199)) (node (lf 29140078370853) (lf 7315497029) (lf 3326251) (lf 29140078370853)) (node (lf 15906349229) (lf 136354475983000) (lf 100065222246416) (lf 15906349229))) (node (node (lf 112161729937549) (lf 4228341811) (lf 139104396091621) (lf 125358687682646)) (node (lf 18143619768341) (lf 1153027620096835744) (lf 141304224686273) (lf 18143619768341)) (node (lf 1026919682631073957) (lf 7583965263) (lf 3309887) (lf 1026919682631073957)) (node (lf 11745419407) (lf 12839366271999406669900) (lf 125354526933016) (lf 11745419407)))) (node (node (node (lf 4630585349) (lf 132503030849705) (lf 1876069) (lf 116558836432926)) (node (lf 46730922074131) (lf 139101174472891) (lf 62129856946225) (lf 46730922074131)) (node (lf 34636696870935) (lf 6912794631) (lf 3244303) (lf 34636696870935)) (node (lf 26940786663433) (lf 5839151123) (lf 3277139) (lf 26940786663433))) (node (node (lf 4765048839) (lf 3691405331) (lf 60480052543526) (lf 125356405981236)) (node (lf 47830433718291) (lf 34638307647519) (lf 2040021) (lf 47830433718291)) (node (lf 10625612834976808763408) (lf 647245) (lf 3309861) (lf 10625612834976808763408)) (node (lf 1433773) (lf 15101255893) (lf 3211631) (lf 1433773))) (node (node (lf 1677860873) (lf 30239925518358) (lf 1941613) (lf 126456722931776)) (node (lf 100615582834835) (lf 35738221944865) (lf 68726792364093) (lf 100615582834835)) (node (lf 55528088969221) (lf 13758931085) (lf 3260721) (lf 55528088969221)) (node (lf 3288719399) (lf 8255152219) (lf 123154966773776) (lf 3288719399))) (node (node (lf 2951623176328392572936) (lf 4501284810151336230938) (lf 139104127590605) (lf 125359358771296)) (node (lf 144128933447761928) (lf 5167947781) (lf 1157563659344281792) (lf 144128933447761928)) (node (lf 30239321546759) (lf 7583965261) (lf 3293509) (lf 30239321546759)) (node (lf 1450033) (lf 139103322218709) (lf 1294366) (lf 1450033)))) (node (node (node (lf 9463472261) (lf 132503030833321) (lf 59930162274341) (lf 126454441230366)) (node (lf 46732801155093) (lf 1564735) (lf 62129789599792) (lf 46732801155093)) (node (lf 8191210140627843072142) (lf 127008023109831) (lf 3326229) (lf 8191210140627843072142)) (node (lf 26391030841352) (lf 51132995624981) (lf 3342685) (lf 26391030841352))) (node (node (lf 13355901063) (lf 33538661720085) (lf 130857454854310) (lf 116560447045686)) (node (lf 30238247673863) (lf 96111964126363120197550110) (lf 2072757) (lf 30238247673863)) (node (lf 106113677910169) (lf 1794253) (lf 3227943) (lf 106113677910169)) (node (lf 3288703013) (lf 15101255833) (lf 3342703) (lf 3288703013))) (node (node (lf 92919001325703) (lf 12752183462) (lf 68727060930637) (lf 117661971955796)) (node (lf 118207768879239) (lf 35738154827808) (lf 68726725247036) (lf 118207768879239)) (node (lf 10773348923201055662084) (lf 7449747535) (lf 3309875) (lf 10773348923201055662084)) (node (lf 3154436111) (lf 1810525) (lf 86871619387416) (lf 3154436111))) (node (node (lf 7674638256168252850312) (lf 1548349) (lf 7584211047) (lf 126459138850916)) (node (lf 17593863929864) (lf 55531042086981) (lf 3195139) (lf 17593863929864)) (node (lf 56628540137479) (lf 6510223377) (lf 3227975) (lf 56628540137479)) (node (lf 35737416622097) (lf 123710025162911) (lf 1572928) (lf 35737416622097))))) (node (node (node (node (lf 141838207991812) (lf 62126769446957) (lf 6510313504) (lf 1884262)) (node (lf 3422740499) (lf 68723839311925) (lf 7449927727) (lf 138554572243056)) (node (lf 120409073901723) (lf 116561924366468) (lf 3318163) (lf 120409073901723)) (node (lf 100616656707719) (lf 123709085556881) (lf 3260747) (lf 100616656707719))) (node (node (lf 7231862348606289805445) (lf 132503030800529) (lf 1062977070777794724) (lf 117659019165736)) (node (lf 99516071190675) (lf 4362592311) (lf 1007667) (lf 99516071190675)) (node (lf 35736342749201) (lf 4765294601) (lf 3326235) (lf 35736342749201)) (node (lf 8560081976655523119240) (lf 50583239688212) (lf 3342691) (lf 8560081976655523119240))) (node (node (lf 1677795335) (lf 103366241058964) (lf 128108608659625) (lf 131953610063926)) (node (lf 47832446984211) (lf 106115691307167) (lf 1024123) (lf 47832446984211)) (node (lf 123708011454617) (lf 6241787981) (lf 3244331) (lf 123708011454617)) (node (lf 7315365933) (lf 16711950489) (lf 1179664) (lf 7315365933))) (node (node (lf 756688309946753158) (lf 4094124083) (lf 13429734148748914294828) (lf 136353669906516)) (node (lf 118209782210711) (lf 1153027620231151776) (lf 999486) (lf 118209782210711)) (node (lf 99517145063557) (lf 16040714439) (lf 3211583) (lf 99517145063557)) (node (lf 11879702695) (lf 68725987057749) (lf 116558433779736) (lf 11879702695)))) (node (node (node (lf 9798992004) (lf 91882494582086001678942224) (lf 9445746397716005126304) (lf 98966650126366)) (node (lf 84672462880915) (lf 11658900736126696767532) (lf 131957436039342) (lf 84672462880915)) (node (lf 119859250970779) (lf 5302181895) (lf 3211529) (lf 119859250970779)) (node (lf 1384489) (lf 6107603027) (lf 3293521) (lf 1384489))) (node (node (lf 1543626759) (lf 3959857203) (lf 56631493189671) (lf 100067638165556)) (node (lf 1237015) (lf 34638576148511) (lf 67076786634802) (lf 1237015)) (node (lf 53328528744465) (lf 4698177544) (lf 3178789) (lf 53328528744465)) (node (lf 483373) (lf 47834259308566) (lf 3309933) (lf 483373))) (node (node (lf 1677795333) (lf 34638307581975) (lf 132506789388457) (lf 117660629778496)) (node (lf 84022336846697872777953286) (lf 35738356260913) (lf 1007675) (lf 84022336846697872777953286)) (node (lf 55528357437477) (lf 7315628109) (lf 3178801) (lf 55528357437477)) (node (lf 15906218125) (lf 136354475966616) (lf 105562780467216) (lf 15906218125))) (node (node (lf 9961593105864873598982) (lf 4228341787) (lf 132507057823917) (lf 126458199326806)) (node (lf 13745439023113) (lf 1613893) (lf 141304224555201) (lf 13745439023113)) (node (lf 1368103) (lf 62128917192783) (lf 3350935) (lf 1368103)) (node (lf 12819226767) (lf 12839492374438441861196) (lf 131951596797976) (lf 12819226767)))) (node (node (node (lf 2483200005) (lf 106114751783057) (lf 59930162520133) (lf 117658348077086)) (node (lf 46732801122323) (lf 106115557138605) (lf 62129856716849) (lf 46732801122323)) (node (lf 88521357615255) (lf 56630687948871) (lf 3178773) (lf 88521357615255)) (node (lf 26940786647049) (lf 6107586579) (lf 3178845) (lf 26940786647049))) (node (node (lf 11208302727) (lf 11289668611578937106450) (lf 56631426072614) (lf 131953475846196)) (node (lf 17044108140551) (lf 4228309039) (lf 2039989) (lf 17044108140551)) (node (lf 10625756967207516225560) (lf 745551) (lf 3326245) (lf 10625756967207516225560)) (node (lf 1532077) (lf 16711868629) (lf 3244399) (lf 1532077))) (node (node (lf 2751602697) (lf 34088551759894) (lf 68727060930661) (lf 131954281152576)) (node (lf 100615985504407) (lf 35738289143856) (lf 68727664902236) (lf 100615985504407)) (node (lf 55528894341157) (lf 15906480269) (lf 3309873) (lf 55528894341157)) (node (lf 4228259887) (lf 6241869851) (lf 125353990062096) (lf 4228259887))) (node (node (lf 2951695233922430500872) (lf 12685107355) (lf 139104127590573) (lf 126458870415456)) (node (lf 17593863946260) (lf 6778691653) (lf 1157561459784024256) (lf 17593863946260)) (node (lf 56628540153895) (lf 5436448785) (lf 3342661) (lf 56628540153895)) (node (lf 35737416622121) (lf 139103322218701) (lf 1376296) (lf 35737416622121)))) (node (node (node (lf 10000343173) (lf 106114751766673) (lf 59380406698052) (lf 131951999451166)) (node (lf 46732801122309) (lf 35738356244535) (lf 62129655382064) (lf 46732801122309)) (node (lf 1318945) (lf 127008023044231) (lf 3211543) (lf 1318945)) (node (lf 26391030824968) (lf 51132995510293) (lf 3318163) (lf 26391030824968))) (node (node (lf 13356032135) (lf 32988906012708) (lf 1071984270166769830) (lf 117659958689846)) (node (lf 47830433718279) (lf 106115691405495) (lf 1876181) (lf 47830433718279)) (node (lf 106113677910161) (lf 1794255) (lf 3309863) (lf 106113677910161)) (node (lf 4094042157) (lf 16711868569) (lf 3252619) (lf 4094042157))) (node (node (lf 92918464454789) (lf 12752183446) (lf 68727060930605) (lf 123159530176596)) (node (lf 118209782161559) (lf 106115691421857) (lf 1153060608667254972) (lf 118209782161559)) (node (lf 10773348927599370608644) (lf 7449731143) (lf 3178813) (lf 10773348927599370608644)) (node (lf 7449468967) (lf 53332555817045) (lf 92369177608216) (lf 7449468967))) (node (node (lf 1543675923) (lf 35738222026805) (lf 62129856897103) (lf 131956697071716)) (node (lf 10268876937) (lf 46734412128261) (lf 3227907) (lf 10268876937)) (node (lf 10846928735012546469894) (lf 7583965201) (lf 3293511) (lf 10846928735012546469894)) (node (lf 62126769446959) (lf 122610245099679) (lf 1736788) (lf 62126769446959))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x139a344c3110755 0x1a3615c868b898e 0x1092347c38d0759 0x139a348c45705ee) (w 0x2741204693894a 0x94234bc22d0d2b 0x5740d982b702e2 0x13ec280852f0a8e)) (q (w 0x1a6600384f909fe 0x3ea34dc47d09c9 0x129c129469d80aa 0x12b41d6469f89ce) (w 0x1a8e11682528d43 0xe341d146a58196 0x1aa626384da8d4f 0x1aae1c680cb0759))) (q (q (w 0x19ec32d81430c45 0xb0416381b88d5b 0xb1e2e185828583 0x108a357c5c30a89) (w 0x131c27146b18952 0x1ad625284e28d67 0x131c27246b78756 0x1aee15384e68d73)) (q (w 0x2a42ff46bd898e 0x86c0dc46bf8bf2 0x1b0e11682428d83 0x942362c0130022) (w 0xb6a363c1e103ba 0x11b426f46c9854e 0x141e283852288db 0xce42a5859f0b11)))) (q (q (q (w 0x61c13045238366 0xd841b186b68d97 0xd8e14e825e86c3 0x15360d9850b0a99) (w 0x61e162818704b5 0x13a235bc4ab0845 0x142c29246cd88fa 0x11c426f4525819e)) (q (w 0x1b460c2825a8d9f 0x6aa369c3e70be5 0x115426f46d5844a 0x1b6626684e68daf) (w 0xe9236dc4a709cd 0x152c0d946dd895a 0x1b7e34983ac8a97 0xb6206ac0d5001d))) (q (q (w 0x8b412046e1854e 0x1b9626384d88dc7 0x8b4373c2a704a1 0x1bae25682408dd3) (w 0x122419c82c70b69 0x1b9c25386ba858f 0x1bbe15682da8ddb 0x1c2c285bf09fd)) (q (w 0x8b411f46f18672 0x1bd625184208de7 0x142237bc22d04a1 0x12a420f45098a16) (w 0x139237cc3a10a17 0x54c0cc46fb8912 0x1bfe1c683aa8dfb 0x1092380c4c709ad))))) (q (q (q (q (w 0xbdc329470382a6 0x1c1e13e82e88e0b 0xdec384c0590661 0x1c3606083b08e17) (w 0x17fa387c45f09b1 0xbdc1d044b5896a 0x1c4e25b85f88e23 0x131c1f3828709b5)) (q (w 0x151e2a381b28e2b 0x1c5e00384ff0a02 0x27438cc2f7074d 0x13fc003471b87ce) (w 0x1c6c30244ff8a02 0x1c6e38984b30a03 0x1c7612184ad0745 0x1c6e25a871b0bb5))) (q (q (w 0xcba38fc2f7065d 0xbdc31a472180b2 0x1c8e2a685bc8c6b 0x135a392c2f70c85) (w 0x1640ce4727869a 0x1cae04e83a68e53 0x17e2396c09d0d85 0x129c120472b8e56)) (q (w 0xe8c25284d68e5f 0x1cce251841e8e63 0x6e22c2c5850671 0xbdc19642938526) (w 0x1cde25284da8e6b 0x27412147398742 0x1cf609885fc8e77 0x102239fc09d0bf1)))) (q (q (q (w 0x1542e547418262 0x13e400345cb80b2 0x13ee05e84f989f6 0x18323a1c0590335) (w 0x1c6e38d87458962 0x3ea3a3c0af0761 0xa8c3914749817a 0x138c27381e30912)) (q (w 0x1d3611682548e97 0x1d06304837b0e81 0x135a3a7c05901f5 0x26407e475188ae) (w 0x1d560a9819a8ea7 0x1d5e12084a709b5 0x1d523a3c3090e8d 0xf84203475980b2))) (q (q (w 0x1d7610486088eb7 0x6ca3afc3e709b5 0x12222a2c5c30a8a 0xd7424987618e46) (w 0x1d961f385fe8ec7 0x1c6c3b3c3bf0c01 0x17fa3b4c3090dfe 0x1da438d876b878a)) (q (w 0x117c14584d88e37 0x1ce0f680728ed3 0x138a0f6c2970525 0x12ac21042938906) (w 0xc441d8476d8486 0xb9c10b81ec8edf 0xdfc198477185d6 0x1dd623e84e28ee7)))))) (q (q (q (q (q (w 0x1abe0d986af0a75 0x128c26b47778306 0x1dee20884348ef3 0x123a3bec14b048d) (w 0x121c291477f86ce 0x12a421b4781890a 0x1e1623e84328f07 0xb023c3c47d0935)) (q (w 0x1e2617382ed0442 0x1a2a3c5c45709b1 0x115c212478d853a 0x1e4605782608f1f) (w 0x15c3c9c37f0665 0x79e0f382ea8f2b 0x1e5e14b81ed0582 0xb9c176821f0581))) (q (q (w 0x85c03881f28f33 0xa5c0f687970582 0x8840dc41f38f32 0xb9c17682bf0586) (w 0x1e6e18484408f2f 0x6e23cec783075d 0x84123479f857e 0x2443be401f803e)) (q (w 0x199423e86628efb 0x1e8e18883ae8f43 0x1a229c44308a5 0x15c19945098a12) (w 0x1e9e10c81ec8f4b 0x2bc06f868f0ce5 0xbac16181ec8f53 0xa7412d47ab85da)))) (q (q (q (w 0xdfc24f47ad82de 0x50c16082ea8f5f 0xa6c14a81b88f63 0x1ed6162825a8f67) (w 0x1ede31180cb0c95 0x1eae3d587a70f2d 0x1ee614b822105d9 0x1ca3ddc2f70d05)) (q (w 0x3940c3403b8076 0x39605d876e80e7 0x7ca0c3c13f0f31 0x141400341f3827e) (w 0x13f627e80068a0b 0x6ca003c503000d 0x15240d945038a86 0x150e2ad82368367))) (q (q (w 0xce211bc55d046d 0x160c19c45498b02 0x15762c383388ab7 0xce22c0c5890671) (w 0x164c1cc43398b16 0x161e2ca83988b07 0x104a1ccc5910731 0x169c20945898b46)) (q (w 0x16462d284128b17 0x14e2209c5a10825 0x17042bc45398b82 0x164e2e085b28af3) (w 0x1522281c5c10a05 0x17041cc45498b82 0x104e2e084128733 0x16aa298c5c30a61))))) (q (q (q (q (w 0x170c27e45958b86 0x156e2e1855a89fb 0x14ca28cc5bf0a31 0x16fc29e45338b7e) (w 0x15ce2df85728a7b 0x150a2bec5bf0af9 0x16fc2c145438b7e 0x16262df85888b07)) (q (w 0x1552289c5b90a25 0x16e400345558b72 0x6ce2dc81b2800f 0x14b22aec5b90ab9) (w 0x167c2ba452d8b3e 0x15fe2cf857e8aeb 0x166a2c7c59f0b1d 0x167c282459b8b3e))) (q (q (w 0x16062cf85808a0b 0x149a29bc56f0a6d 0x15bc2a045278ade 0x14762b7851c8a83) (w 0x15622b2c56f0ac9 0x54c3b645598ade 0x54c35b823e8adf 0x1686143860c8b3f)) (q (w 0x168e118822f0e2d 0x1696122824102a2 0x1a922d3c1890881 0xab416c45ab8572) (w 0x7041a685228b67 0x13fa2dcc4210846 0xec41ca85bf8626 0x54c11f45c1875a)))) (q (q (q (w 0x85c10f879e8b87 0xbaa352c2ed05ce 0x1ecc10b876d8586 0x129c2e146a58d4a) (w 0x82416e47998f16 0x1de63bc84208f3f 0x1ef61c8838f0de1 0x17f23dfc37b0665)) (q (w 0x52c21147c18532 0xe8404884a9048e 0x1b7412047c3874e 0x5cc0bc87168f8b) (w 0x87c10b81b88f8f 0x1f2605984fe842f 0xce23e5c29d05c5 0x10243e6c36f06f2))) (q (q (w 0x138627084ae8f9f 0x1f343e8c4cd09c5 0x153420287d3892e 0x125c27447d58562) (w 0x3e40ca82568faf 0x1394267854c8fb3 0x1f6e36c84970f9a 0x1f7615c80b90d3d)) (q (w 0xa423efc2330e2d 0x1732148c5030abe 0x1c29047e1842e 0x11aa3f2c0d30fc7) (w 0x94a3f3c5810b5e 0x1fae05987e9846a 0x97a3f6c4cf09cd 0x1fc607387ef858a))))))) (q (q (q (q (q (q (w 0x102220bc417095d 0xf7c20347f386f6 0x1fde1ee86d68feb 0x3da3fcc41b095d) (w 0xe923fdc0950162 0x85c17147fd8f7a 0x2006003851a8fff 0x1e12401c2b909d1)) (q (w 0x107424f47858822 0xdec199819f100b 0x129c128480780b2 0x133c1f285229013) (w 0x13a427384050902 0xbdc199480b8db2 0x5d412a480d80b2 0x26c0ba87de901f))) (q (q (w 0x1fac3ec825704a6 0x1f7e3f885fa8fb3 0x204609285f50e7a 0x3ea409c2b309cd) (w 0x1f2240ac045016e 0x205e12a87c9817a 0x92c11a80a501f1 0x14640cd8155102e)) (q (w 0x138c138854c846b 0x102424b87d30fb6 0x94a138c20303f6 0xf9c38044978172) (w 0x80c0fd880a8a33 0x47c17647d38fae 0x100424884f303ea 0xa743ed84088faf)))) (q (q (q (w 0x7ec3eb81f505ca 0x100424884f30406 0x9c640882708faf 0x19843edc4c70f15) (w 0xf9c3ea480b8cd2 0x202c13887d30c1a 0x80c0fd87d704fa 0x146622b851884e3)) (q (w 0x9c432d86530c9a 0x157c14642718412 0x1f323e9c503051b 0x102c264826b0a9a) (w 0x1de23eac4dd09ae 0x9c23bcc45707ce 0x15241464271897a 0xdbc1bc84c904d6))) (q (q (w 0x53c24f84dd09ae 0xa361f3877908ae 0x183416682390c0a 0x19821b7c271097a) (w 0xdbe138836f100e 0xde6098828d0ca5 0x126c16d81e30fa9 0x1de422b828d029e)) (q (w 0x18341bc860507ce 0xf843e7428d8472 0xa240f1854d0faa 0xb7416d849b0502) (w 0x198432684570262 0x9c41b7828d0cd2 0x136a138c4c3097a 0x9c4300428d8996))))) (q (q (q (q (w 0xdbe22b870084e3 0x1f642a882b10a89 0x13921bcc1c10422 0x13a23bcc1d703b2) (w 0x66a3e7c1d703b2 0x1f5602280fb0062 0x15423ebc55b0b19 0x165610884690b2a)) (q (w 0x11a23ecc1c10692 0xba2403c5490b52 0x70440348198582 0x75440487789037) (w 0x1224271480983ae 0x16e42518411103b 0x16d410881af037a 0x153a2dcc55b0aa2))) (q (q (w 0x109240fc2110a06 0x20427e88218032 0x122407c83d90b6a 0x5dc0ba824f0952) (w 0x207c0de819b0842 0x133436c84e30562 0xdcc1b587d90b72 0x1fc43258809080a)) (q (w 0x12f432d862300b2 0x9c40988125025e 0x16e60e084688103 0x208e07d819504a9) (w 0x151a412c01901f9 0x101a2a1c26d0a86 0x156419c40818102 0x75c0ea8256904f)))) (q (q (q (w 0x122420884ae9053 0x11940df84dc9057 0x118c17e86f8905b 0x20c62ba8556905f) (w 0x207a400c8010149 0x1aa434587cf04ca 0x20b42038131025e 0x10da040c2710102)) (q (w 0x7543bd482d8066 0x26c07e483383b2 0x10442104835809a 0x20960268824906f) (w 0x154a416c0311059 0x1f64210483989fe 0x208c41481970956 0x104420f482381f6))) (q (q (w 0x1d0e0c187429077 0x1092410c1551041 0xe6241ec34b069e 0x20e1ce83d30106) (w 0x20aa2cac1c10b29 0x139c271854306ba 0x133c03f85930106 0x207c07d80fd0a9e)) (q (w 0x8e40de81970422 0x15043a145438f9e 0x138c1ae84890b7a 0x1f5441b84210946) (w 0x10243e787d90a86 0x2f405984fc8a87 0x84407d85510e87 0x20ae0de819702aa)))))) (q (q (q (q (q (w 0x12ac1cf8379083d 0x3e412b8255046a 0x8442a98191032e 0x8442a88743037a) (w 0xcc211ac1bd02aa 0x12242dd857f0636 0xde41af833086f3 0x65612a819502ea)) (q (w 0x654078824f0335 0x12ac25184e709c6 0x20f42ca88370842 0x20240978403046a) (w 0x16dc1ae8488832b 0x128c41284ff09c6 0x108421287d50166 0x1f644158823106e))) (q (q (w 0x65440842359012 0x65604082710472 0xdf420482350a85 0x65404082710812) (w 0x8d61a7881a832b 0x156c15185b50df5 0x108441b84a30a46 0x15342d84379907a)) (q (w 0xf7c05245438b72 0x16e61b585228b2b 0xa8c0d9851b0b2a 0x1fc123827d05b2) (w 0x55407d80fd0122 0x7dc11c814b032e 0x4c420483470402 0x8d415186d88b2b)))) (q (q (q (w 0x128c3a542358a86 0x8d611a8421106e 0xa8c25185430841 0x8d41ae84e909c6) (w 0x9c42048595068e 0x8040fb81310102 0xa8c3f64195832a 0x150e1a7841e846b)) (q (w 0x20b22cac4c30cd1 0x22407c47438822 0x106425783990106 0x207c136826509b2) (w 0x4bc108868b0a9e 0x131c3bc83e107ce 0xdc440e47d9837a 0x1554035821100ea))) (q (q (w 0x145c28d85930a26 0x2004052802f0e86 0x1f6407d80fd00fe 0xf9c0de819702aa) (w 0xbe263877907d2 0x141c06982b30d15 0x60c29d853f0a8a 0x208421181c10822)) (q (w 0x3f403f8801104a 0x131c3bc819b01f6 0xd7427140758faa 0x6fc26c42b38812) (w 0xac4345437188ca 0x1de40978811103e 0x93c37d4513898e 0x66c07d807502ee))))) (q (q (q (q (w 0x153c2da821100a6 0x144c15985490ab6 0xfa41f38239005e 0x131c1b8877907c2) (w 0x2942a48516805f 0x55407d80fd00fe 0xa8c16c4053832e 0xde429184d500eb)) (q (w 0xbc09882b300a6 0xf841f483e70472 0xbe26383710ef2 0x14e2698419095d) (w 0xcc2052c73309b1 0x1bd41b8419786d6 0xbc0ca437188ca 0xbe30282710102))) (q (q (w 0x1d22040c18b04c5 0x5c0cd418b808a 0xde61598522832b 0x10660aa804d033d) (w 0x17fa289c059033d 0x12f42ca451b8986 0x164e25e860c8aab 0xa74273459587ce)) (q (w 0x146e2ca851a8deb 0xeca2cac0e704c5 0x1aa201fc263007e 0xd2437c46fb84fa) (w 0x99439146f9868a 0x139c0f184310912 0xcbc199836b09c6 0x1aa426384d7083a)))) (q (q (q (w 0x1640cf814f033a 0x1f562db8488829f 0x1be41b580350de1 0x2034197838f0722) (w 0xbdc02c819d0742 0x1f6613284e68df3 0x1392400c2a905b5 0x53c2aa4811899e)) (q (w 0x9c428d84190df2 0x16bc233402f805e 0xbc302414f8b02 0x9c61f38406805f) (w 0x152a03ac28100e9 0x1802140c1f70402 0x8d4291402f805e 0x146e1c783a08833))) (q (q (w 0x1222164c2c90371 0xac42a545558b76 0x1fec41a84fe8df3 0x12dc01747fb902a) (w 0x20561b58408805f 0x206e1f283730815 0x7cc3b881f103d9 0x6e20f9c13f030e)) (q (w 0x17423b8c2210432 0xc241d9481d86fa 0x208e1bd86089043 0x9f439c48258812) (w 0x132426b47398f86 0x20ae15684e88f87 0x200241ec4c70d35 0x118c20f41fd83fa)))))))) (q (q (q (q (q (q (q (w 0x5ec128480185e6 0x952420c2a5107f 0x151c28287c902fa 0xd6c21948438a96) (w 0x17c007484586ba 0x6160c2825c80bf 0x13620adc1c502b5 0x16a42334847850e)) (q (w 0x148406748498a06 0xdf4204484b800e 0x11f4359484d825e 0x214622b849a909f) (w 0xb9a115c1c90455 0x8ac26f48538f66 0x1dc43b6422b85da 0x1dc63cb82950f66))) (q (q (w 0x1dc239cc2f70e71 0xc34219477189da 0x1e0c344447f88fe 0x2bc12d816f0f07) (w 0xc44345876f053a 0x10ee38d843a90ab 0x142238dc48109c5 0x170442bc0b5017e)) (q (w 0xd9242cc5850672 0x1204185836186c2 0x216e299858486cb 0x1ffa42ec2f70845) (w 0x1543c947ff827e 0x218605d868e90bf 0x1a923b9c0550ee5 0x3041d746a58292)))) (q (q (q (w 0x2196153825290c7 0x103a433c13101ed 0x125a1c4c4eb0712 0x18c0804497845a) (w 0xae424b413b8276 0x1bb60bb86ec892f 0x101a434c2c105c5 0xfe41ed486b824a)) (q (w 0x21be15382d690db 0x2192387c2890e1d 0x21ce0608871845a 0x127243ac37f0939) (w 0x115424f48778412 0x11b6275846c90f3 0x98243dc6f504b5 0x1a8412a487d8312))) (q (q (w 0x7a60f4848e90ff 0x148a109c2130d81 0x5fa247c2b1056e 0x1b06219843703be) (w 0xdd426b834b0659 0x27c284488188ba 0xa1c2354883812e 0xfcc436446b82a6)) (q (w 0x8c00e81a290db 0x8e2d18240803b 0xeb22d1c28b09b5 0x203c0ae48858176) (w 0x151c2828533019a 0x71426e48878a96 0xeba26ec28b047e 0x22260668255006a))))) (q (q (q (q (w 0x1e8a445c2ad0dbd 0xb0c0c2488d871a 0x22461ee86a8911f 0x6aa365c0e90d95) (w 0x1ad41d641ab8082 0x224e1a6832c8d6b 0x21a22c3c55d0b0d 0xd9c1904869827a)) (q (w 0x1740804367887a 0x9f436b40db81b6 0xd5c0e78478912b 0xd5e26684ae839f) (w 0x225e22b82870dc9 0x20ba3fbc27d0fed 0x49c0fe482f87d6 0x1a9627786a483fb))) (q (q (w 0xdc2235c1c308d5 0x240344371837a 0x2c056400980ce 0xdb41b2400b8156) (w 0x1a60a986c280cf 0x2ae1ef83e50671 0x167c38887f70e05 0x14242c584ae815b)) (q (w 0xc4c18880c70496 0xbe41d583ad0d16 0xe341d0838d05ee 0xd960ac82428497) (w 0x1c460bc80450335 0x3e23fbc0c10d1d 0xeba44cc0c100b2 0x226e1888395016a)))) (q (q (q (w 0x2276132826704a1 0x104444fc3110865 0x228e06080f89143 0xeac05a83170de1) (w 0x116420f48a58d1e 0xe8222cc4a905e6 0x282453c3eb0e4e 0x57a050c4f90a2e)) (q (w 0x30443f48a9837a 0x22b6345860c9157 0x1b7a457c4a90759 0x171a065c0cb0572) (w 0x1012094c5f50252 0x77c24e46df87a6 0x2742b748b183aa 0x94401880d09167))) (q (q (w 0x8bc34a48b584a6 0xe1c1c283408d2b 0x10241a38406870f 0x22e636d8240916f) (w 0x22ee282853f0301 0x14d245ec8830671 0x5fa45fc15d0a0a 0x1272460c5470a7a)) (q (w 0x54c12148c386f6 0x231e04e85fe918b 0x23262a4859707d9 0x5c45f43d787ae) (w 0xba2465c23f0482 0xeaa0e6c1cd0392 0x220c2c548cd8616 0x282467c3110626)))))) (q (q (q (q (q (w 0x76424440a180fe 0x234e17886f091a3 0x94a348c1530d21 0x1c7246ac22d0182) (w 0x54c0cf48d782a6 0x92e263824a91b3 0x3ea46dc1770ded 0x27407c48dd8242)) (q (w 0x238622f852291bf 0x98a455c1771155 0x12b443147478e8e 0xe5425748e384aa) (w 0x239e06383ac91cb 0x942474c1230ddd 0x70c2a248eb8db6 0x35c12d48ed8a76))) (q (q (w 0x23c611e83a691df 0x23ce0e181c70841 0x153247ac0d90201 0x1a2247bc27f050a) (w 0x8c43e348f98d26 0xc443c148fb845e 0xc64066879c8f07 0x23f609882da8f3b)) (q (w 0xb7247fc5330a8d 0xe341d24901847a 0xf843c0490385ee 0x1e161888784920b) (w 0x241e34484a9113d 0x1f12484c37b0809 0x12b4344490b813a 0x243e17b83a4921b)))) (q (q (q (w 0x244604c80931085 0x107a489c3e70e71 0x1bc20adc42302b6 0x8bc11f49158126) (w 0x246624284e2922f 0x246e04e82f70f89 0x146a1b8c3710e2d 0xeaa28dc2f707c6)) (q (w 0x1f9248ec3110726 0x1f5c1c0491f8462 0x55418084228faf 0xccc1a5840a82ab) (w 0x11c41c442386e6 0x204241cc20f009e 0xa0c34a49218546 0x249629681389247))) (q (q (w 0x13fa493c1db0339 0xb5a494c54702ea 0xa0c26c492b8412 0x24be291892d8996) (w 0xc8a498c4830a8d 0x81c16b493390fa 0x12740e08498926b 0x15742cc83ee926f)) (q (w 0xb401588e28b33 0x9bc08148e38182 0x9be169849c8207 0x117426b83470931) (w 0x1abe35781809273 0x24ee15582a30a95 0x229a49ec2c505d5 0xdfc458493f871a))))) (q (q (q (q (w 0x250e1af83389283 0x10d24a2c1bd047d 0x11f43ba89478946 0x252e1ae85229293) (w 0x2536281855f051d 0x1e724a7c0cd09fd 0x78c21a479d82fa 0x64411f495183b6)) (q (w 0x22d24a9c2d70dee 0x71c24f47e38fc6 0x1ac617b86b092ab 0x13fa499c9330765) (w 0x2fc07c4957813e 0xcc0504959808a 0xe3434783ab12b7 0x257e00d819e92bb))) (q (q (w 0x76c13281c30a95 0xb740ce819f0a0a 0x3b407780bf05b6 0x142418c83ae92c3) (w 0x9cc1ec496390ae 0xbf42a183a084e7 0x259e1ea84ae92cb 0x1aca452c38d1149)) (q (w 0x25ae1d5896986be 0x136a4b6c33707dd 0x25c61f1896f8992 0x14144b082350501) (w 0x26c3478961817e 0xce204ac903012a 0x13624b9c5090a36 0x2542fb497588ca)))) (q (q (q (w 0x129c1398236812b 0x18341f184c9095e 0x259428288a5097a 0x8e41c6841102aa) (w 0x55634780bf016a 0x192c32d87ef0c45 0x67c0ea818284e7 0x1f0412348a58336)) (q (w 0x22940a58091012a 0x2d404d84fd0a76 0x2fc0aa890301de 0x25a44b941558d1e) (w 0x26c0aa8273105e 0x2d405f80bb1206 0xe3434783ab015e 0x11407c4095812a))) (q (q (w 0x252022c8570a12 0x8da04ac5f70fee 0x2294257815f035e 0x216429d853507aa) (w 0x14142c580590616 0x2d4060885709fa 0x5561a583ab017e 0x8e4188838d05f2)) (q (w 0xe8c1d283ab0d1e 0x8042a34237871a 0x22940cf81d50a7a 0x55400a801b0336) (w 0x1f0605f80c1046a 0x60a4b2c4cb09b1 0x22a40af819d035a 0x2d44b0415f914a))))))) (q (q (q (q (q (q (w 0x25ce1c6868892c3 0x5561d5831102a9 0x14ec29a831102bd 0x26c07784fd0a0a) (w 0x30405a80bf046e 0x8e41c6868f0756 0x14d40af4095812a 0x8de27e85050a76)) (q (w 0x22a60cd88a90339 0xce204ac0950bed 0x25e61f1897792d2 0xfbc1ea893b09cd) (w 0xf8c19c497b8bfa 0xc2c452814d12f6 0x240c0aa83270622 0x13f4282859d0a76))) (q (q (w 0x2fc05a80c1008a 0xe941a583ab0d1e 0x2532022c38d0746 0x914117897b837e) (w 0x25fe318897d8e76 0x1f044c0c43109d1 0xeac16982d5048a 0xe941d1868f12fe)) (q (w 0x1bd23e0c1d5071a 0x18ec39d825b094e 0xb4c34546f58c62 0x67c0b787c10dea) (w 0x5400d88350336 0xe341d280450602 0x11634780c1015e 0x27404d89610c61)))) (q (q (q (w 0x11604a868f008a 0x9140e3822f051d 0x17e445981530e76 0x2d42828563059a) (w 0x1da37ac68f017e 0x152c0fc819d03ba 0x4e41ea84af045e 0x22940a683ef00d6)) (q (w 0x3f418883250b22 0x30437a8155064e 0x167428282cd0176 0x13f429d852910ae) (w 0xeac05a84f90a22 0xe941a5868f017e 0x25da035c38d0746 0xe9403583e30696))) (q (q (w 0xeac34788570746 0x78c15e406b871a 0x1aa4359868b04ca 0x1ae39f806a80ef) (w 0x556166897d0bf1 0x150435984311149 0xe341d581dd92f2 0xd7c29141f98336)) (q (w 0x7e40aa43258d66 0x6c0cd819f03aa 0x1341d183a50696 0x2fc022806b0136) (w 0x2541c6868f0182 0x215c1858338808b 0x6fc0ea894c80d7 0x9140cd819f045e))))) (q (q (q (q (w 0x4c4035801b0e76 0xf941f3832701fa 0x2741d183a507be 0xe3434783ab0bf2) (w 0x912022c095008a 0x250a035c28502ae 0x24ec27384e907aa 0x1142fb40958a0a)) (q (w 0x1a2c0f18324808b 0xf8c14581558d66 0xc96144897483f3 0x1614297853d02bd) (w 0x93445445118a92 0x15040af424d895e 0x57e209858b0a5e 0x57c25783d50a21))) (q (q (w 0x9320afc237010e 0x8de2c5853507aa 0x93617c830b0de1 0xe3417c830b02bd) (w 0x25cc19380330696 0x57e347838d0756 0x9342848505046d 0xc44193838d05f2)) (q (w 0x57c1a58033018e 0xe94347838d0756 0x57e481838d0746 0x176a04ac5090129) (w 0x544af4237808a 0x25243d686cc87ab 0x6360c684408a23 0x1bd615f82c30371)))) (q (q (q (w 0x440ca47ad84be 0x4400b819e832b 0x80439188d08f83 0x77c4ae87c10412) (w 0xa9c27488eb06be 0x8d41c683ab0dda 0x229415689808ddb 0x151c283853d019e)) (q (w 0x66c0fb82010502 0x1fc00880170f82 0x8d437680a10066 0xcc0af80450bfa) (w 0x286347838d0756 0x772067c53b1149 0x66c019860d07d6 0x57c4ae8011002e))) (q (q (w 0x1a3c1c683ab0472 0x93c45641dd808a 0x5c0cd84bd03ba 0x57c022895d0022) (w 0x12620eec2390d1e 0x256a376c35b06be 0x1a3c1d083ab0032 0x8e40af8045071a)) (q (w 0xa14122415f83ba 0xb3c36d41dd829a 0x6c1218245033e 0x77c2a34723802a) (w 0x13a411e82850332 0x212c14082ad05ae 0x27c04b84ff0a0a 0xd2c3918094906b)))))) (q (q (q (q (q (w 0x21ba04ac3a503ba 0x14142a38281050a 0x6fc122472389fe 0x133c40948a9829a) (w 0x22a43e785469027 0xd7c26683389167 0x67a468c4e909ce 0xaec2a3814d064e)) (q (w 0x22ce40988b311a2 0x22ca481c1c1033d 0x13fc1d183a50696 0xe341d580330a12) (w 0xeac019884b0d1e 0xb22459c68f071a 0x194a164c25f0596 0x153446842cb8972))) (q (q (w 0x16620fbc1f7059e 0x139c27484cd06be 0xc440c1819c859f 0xaac2a3853d064e) (w 0x7de11a81f7059e 0x9040a9814d0596 0xcc45982310486 0xd2c268868f0756)) (q (w 0xb2e1c683a3074a 0x1a6412682b10db1 0x31c3618153029a 0x1a3c1d58033045a) (w 0xe341d183a50696 0x2292165c2cb059f 0x151c32b853d0eea 0x9f40df81d508da)))) (q (q (q (w 0x194432984a7045e 0x90c122819f0336 0xc0400a80950d86 0xf74165800302a2) (w 0xeac01983a3074a 0x1b6a165c68f071a 0xa3c2a3823f0576 0x8d441a49438ac2)) (q (w 0xe341d580330bfa 0xd5a4a4c2cb0d1e 0xbdc178824d119e 0x1c8a4adc097071a) (w 0x17f411a86e902e2 0x1a3c1c683ab0066 0x25240508097013e 0x28602280a10596))) (q (q (w 0x17e2165c3f30681 0x544167415f82be 0x1e5c33f42cf8d86 0x13bc0a384b90c86) (w 0x1e5e16282e68e47 0x9f425c86430c36 0x314121824102a6 0x13bc34788b30462)) (q (w 0x1dd40c14949828e 0x7542a287230a76 0x129c117827d037e 0x90c122819f0336) (w 0x25240a88301002a 0xe9434783ab0066 0x402391c2cf071a 0x1f4419c4949828e))))) (q (q (q (q (w 0x22940cd83170862 0x2b417e89490082 0xbf6277838d02a6 0x12e432187710cfd) (w 0x120c2744949828e 0x204c2a382bb12bb 0xbf427f814d1292 0x25c04f84fd0a76)) (q (w 0xeac01980911106 0x257e34780af071a 0xc9c4b0c3111149 0x25c04f84fd0a76) (w 0x1a3c1c683ab0066 0x1f441a783ee92eb 0x6640c184310f0e 0x204c4a181ad0406))) (q (q (w 0x257c4ba83a11292 0x1344057884b05fa 0x167427f8091059a 0x27c27e853b1106) (w 0x1a3c1c683ab0066 0x20420d6c723012e 0xbdc05642fd8562 0x250e116895a815b)) (q (w 0x1a623f6c2b10fd9 0xba234cc22d029a 0x11e42eb82c10452 0x15c1a184b90c36) (w 0x66412786d907de 0x137c0dd81bf033e 0x1a6411f827d051e 0x250c1d083dd0fda)))) (q (q (q (w 0x6b4355822d015a 0x220c27f859d0ac2 0x51c391809f012e 0xcc02284ef046e) (w 0x1344347838d0756 0x2860af80a1059a 0x180a0d6c1530d31 0x7dc32d40a18142)) (q (w 0xd2c34783ab0066 0x9041c683a3074a 0xf8c141815483ef 0x8c412081f70453) (w 0xeac0a8814d1166 0xe341d183a50696 0x2540fc865a83ef 0x90c1228231045e))) (q (q (w 0x1a3c1d5803303ee 0xe341d183a50696 0x5bc193819c83ef 0xb14171825b03ea) (w 0xb3432586230d5a 0x314120827d0452 0xeac34780af0462 0xe341d183a50696)) (q (w 0x1acc14741f983ee 0x14f42af88a50862 0x75445485470a06 0x9140cd819f045e) (w 0xcc0a880150486 0xe341d2868f0756 0x90c0a681f88453 0xb3411488b30462))))))))) (q (q (q (q (q (q (q (q (w 0xf8c1ec41f783ee 0x229c08a835f0b0a 0x7e6263868b0d66 0x13fc40988350cb6) (w 0xcc04f80971096 0xd1c2668584846f 0x233c1d08333095e 0x404020830b12b6)) (q (w 0xe3433d85f3028e 0x27c04b84ff0122 0x204c45381548687 0x8f41a184c712e2) (w 0x2bc0a9814d0476 0xcc04f80971096 0x1a3c1d581f7046e 0x1044b04155871a))) (q (q (w 0x19ec2f981470202 0x14ec11b815503f2 0x25c27f84fd1096 0x2bc0fb8091013e) (w 0x1a3c1c683ab0066 0xa2c15b854682ab 0x8fc30681f78d16 0x27c27f87ed035a)) (q (w 0x55411680c7059e 0xeac01980a102be 0x286022838d0d1e 0x10220aac4bd0bc1) (w 0x7e6468835b0226 0x13a211bc4cf0fb1 0xa3c0ce893b03be 0x148c2b283270f9e)))) (q (q (q (w 0xf941ef80ab0b02 0x904185823707ce 0x5440a688b30462 0xe341d183a50756) (w 0x25411488b2864f 0xe8c19382430462 0x1a3c1c683ab0066 0xf940fc80aa812b)) (q (w 0x44c1a288d083f3 0x7e41d08407080a 0x27c04b88831096 0xe341d58033012a) (w 0x6fc0cc40958d1e 0x8a6153824f051e 0xd7c24483e51211 0x1bdc27488d102e2))) (q (q (w 0x8fc0fb822911b6 0x16f42b087ed035a 0xb3c04f888309fe 0x57c04a822d018e) (w 0xe341d58033008a 0x1522022c0a10d1e 0xd2c1f785970616 0x2862c08590812b)) (q (w 0x151a0afc30b0622 0x16120fbc20303f6 0x245a114c3eb07c6 0xaa42a342cf8506) (w 0xcd44b643278542 0xce42a08182866b 0x1b0a0c1c30b0622 0x1ba1a1c09f02a2))))) (q (q (q (q (w 0xc4c126406f83c2 0xd3424f41e185e2 0x22a126c7cd0672 0x31c3f4434d818e) (w 0x1a6600883328ac3 0x180a355c07f1095 0x13c43d54723828e 0x1f36104849e8f57)) (q (w 0x1123ecc2a50a95 0x76c35c4045831e 0x134c20b47e983be 0x17f409f85c6882f) (w 0x20d604e83a289a7 0x220c444c22d1111 0x8943dc87b0914f 0x50c2fa48a989e2))) (q (q (w 0x10c19848b38c06 0x233e01483308087 0x17d246dc2950425 0xafc1094917827a) (w 0x1db24a1c2ed05ce 0x250c14a87b30426 0x18bc04e85e28edb 0x229e1c688a69293)) (q (w 0x8fa4afc82d0d81 0xa142a54961894e 0x4b42e3496d84fe 0x25d618983ae92e3) (w 0x18de2f7809d0c6d 0x25d24bbc73f0bb5 0x40c1a64975819a 0xe9400d84ff0ac2)))) (q (q (q (w 0x222411688a70486 0x3a081c527071a 0x18b4311865b00e6 0xd360a1861080e7) (w 0x1b02293c1470bf9 0x236c49e462d8822 0x24f604f86aa91b7 0x13141d4839b0791)) (q (w 0xf624bcc4010793 0x13043dd44c98992 0xb64102832692fb 0x7f44b6812705ba) (w 0x7f602285f6824f 0xcba102c1db0301 0x5542f9497f85f2 0xea420083ca82ab))) (q (q (w 0x176a1e5c39b098a 0xd3432049818fee 0x260e25e85f2869b 0x192c3d680e100e5) (w 0x5840b384bd0c46 0x223c3254073848e 0x1ce039829903da 0x250a070c4bd0c95)) (q (w 0x8a403b488f91b6 0x176c04d84ff0ad2 0xd7c347803300fe 0xe341d584c709c6) (w 0x2ec12f85e280ef 0x2bc345829d00ee 0x1ca03bc9810d1e 0x244022815510c2)))))) (q (q (q (q (q (w 0x15a63fb898280e7 0x1ce0fe807700e6 0x105c257842b0b21 0x138c11b896504da) (w 0x3140f04077898e 0x16042b681e3057a 0xe341d584e306be 0x9b406381e084db)) (q (w 0x138c1af858100ee 0xfac1f183a50756 0x131c34586a70d1e 0x2bc1394077871a) (w 0x1cc03b84bd0d1e 0x9b4430815484db 0x1dc2b4807300ee 0x223a039c5fd00e6))) (q (q (w 0x183a0aac4ef0286 0x1dc31c815510c2 0x17843fb862f12ee 0xf2c03986330c62) (w 0x3543d6407383fa 0x57e0af84ae81ab 0x1ec2136c21b0581 0x9ce14d82950426)) (q (w 0xf2e03989790e45 0x68612381a105c5 0xc442c087930aa9 0x1aa42e383e3073e) (w 0xd7c0f181a104fa 0xeac359804100c6 0xa74057893f0202 0x131c34580770d1e)))) (q (q (q (w 0x7f403983cb071a 0x38406d80d4882f 0x356123816702c2 0x1edc08082c10341) (w 0x1a3c1238161015e 0x35606a8249097a 0x36e16187a90da1 0x1a1c2ec897d0f25)) (q (w 0x404454813b0082 0x36c34780af0f6e 0x35414c81ed0cf6 0x1cc1e58979082e) (w 0x1dc2c9407383fa 0x17e42fe80730122 0x1de0ef818080e7 0x1a6206ac2f911a5))) (q (q (w 0xbfc24483a506ea 0x15042ad84fd0b7a 0x10c40ef81810a76 0x13a447584cd06be) (w 0x11415386bb018e 0x1a3c1c683ab0066 0x38643e860681b7 0x139209dc1bd05b9)) (q (w 0xd1c19941678906 0x131c1f1815e8343 0x3842fd415f871a 0xeac3478311015e) (w 0x162c1ab40e1871a 0x36c07081fc83db 0x25dc1d2407380e6 0x3860398239071a))))) (q (q (q (q (w 0x8fa14cc23912ed 0x125416b42ff838a 0x13643b4893b09ca 0x103a1abc4c7050e) (w 0x196a1c1c4eb0706 0xb5a1e5c4f109d6 0x8c40af44178ef2 0x126a0afc2f703c2)) (q (w 0x13fc11441e18906 0xe941d08097013e 0x24fc1f1815e8aab 0x1acc1af8555098e) (w 0xe341d5803302bf 0x25c04f87168aab 0x1aa41d185a3046e 0x1acc01981e30aaa))) (q (q (w 0x131c345868f0756 0x6822aac073071a 0xab409388d100b6 0x624303412781d6) (w 0xa7412d83110ad3 0x164c0d088d08b27 0x49c29381010082 0x141427f85090a1e)) (q (w 0x27c01986ab09fa 0xe941d58091012e 0x1141c6868f015e 0x180a093c0eb00e6) (w 0xcc425850903f2 0xe941d58097013e 0x3ac039838d0d1e 0x38607085fb024e)))) (q (q (q (w 0x2542b484cd10f5 0xeac05783110802 0x3842aa838d0d1e 0x9140e2849e812b) (w 0x17ec04a83c881c3 0x129c08a83d8812b 0x23344ad80d511a2 0x220c04b83a105e2)) (q (w 0xe341d183ab0066 0x1a3c1d58033127a 0x2541c683a3106a 0xe340af409580e6) (w 0x49e3d9822a822b 0x57204ac09503f9 0xd1c196415f8386 0x116c0ab84248343))) (q (q (w 0x12bc24485470b16 0x13343e882b70562 0x16f4116859911a2 0x1bdc03b84e883f3) (w 0x1e40df894480ef 0xadc158806f0a8e 0xd44199805b00ee 0x14ec09b81f9068e)) (q (w 0x13f428a852b0a1a 0x27c45384ff09f2 0x16ac1168045074a 0x45418888cd01b6) (w 0x31c1c688890dfe 0x11604a80730d1e 0xbdc06a850903d9 0x2334188804505f2))))))) (q (q (q (q (q (q (w 0x1bfc1c68889045a 0x254039868f018e 0xf7c0818584808b 0x233402280ab07ca) (w 0x1cc3fb85ab071a 0x256c37f4045812a 0x8b402283a10746 0x254039838d1112)) (q (w 0x11341b38440808b 0x1be3bf843c80b7 0x1dfa039c0450c15 0x71c3e9407783e2) (w 0x2561a9840e80f3 0x1d4206dc3490659 0xf9c12541038e66 0x4de39283a4822b))) (q (q (w 0x227a0f0c77903c1 0x117447041ed88fa 0x7e60ef84e483e3 0xd020fec8b11175) (w 0xb02115c3f307ee 0xaac20b424b88ee 0xbdc399878a868f 0x11c07c435188ae)) (q (w 0xe3623d843e86cf 0x1f1202dc18900b5 0xac21b43c98036 0xf8c29143d9865e) (w 0x106c1d2441787d6 0x143e13e87ca8a1b 0xc9a28ac3e71211 0xf1c2ed432789fe)))) (q (q (q (w 0x1aca2aac6030a4f 0x181221dc43b08f6 0x5f438b45698966 0xe36184838c8b27) (w 0x904121828502b9 0x18be47f815c8c1f 0x18c62a5893b12b9 0x2532319c29f0fb1)) (q (w 0x1a66132868f8386 0x89423986f505c9 0x16661ba85988d4f 0x127a039c4b100e5) (w 0x9b417346ab85aa 0x9b60a1827305da 0x6b2139c8ed0301 0xdf43d241ad82a2))) (q (q (w 0x1bfe25e85f88d77 0x15be12288950add 0xba2391c13d0f2d 0x1bc22047338f66) (w 0x1cb40af869680df 0xe360b7838c82bf 0x25b23bfc4b10c15 0x160449d478b8a0a)) (q (w 0x1e9602c80fc8f2f 0x8fa3d4c1ff12d9 0x1240ce47b7829a 0x1f660a6854a8f97) (w 0x1a9a41ac3931109 0xc4c0c146a789da 0x9b6277826c8307 0x1bc61ba80510de1))))) (q (q (q (q (w 0x4b4425c05501f9 0x126e0e3849a90c3 0x1bc619686f1065d 0x176a43dc1510485) (w 0x6ec2a348858262 0x81c0ff854c9113 0x1cbe168872e840f 0xeac475838d09d1)) (q (w 0xf6e08383da911f 0x10223cdc79b0755 0x54c2b748958652 0x227e03985fe8adf) (w 0x8a453c2310485 0x1ae035824502b2 0xa02454c0bf0759 0x1ea416d48d384fe))) (q (q (w 0x12ec2ff47a985b2 0x22960a888a491b7 0x127a470c07311b5 0x169a476c1c5037a) (w 0x16e226805b007a 0xa7423d8747087d 0x1e6c252869309c6 0xf361d483cc8e8f)) (q (w 0x5641b282fb0d6d 0xe4c22c85848d6f 0x1e6e03383ad0b82 0x90247fc2c504b9) (w 0x11ec221493d845e 0x110e1d886b50612 0xadc15888e304e5 0x94c12a88a30dc6)))) (q (q (q (w 0x228e060822d0d86 0x1c3443f838d0d69 0x4ec122438d8182 0x1a4c447413b850a) (w 0x95401a83b08e1b 0x5041c4487f819a 0xe2609882d88283 0x1ad42e0835f0fa9)) (q (w 0x13f406747d58762 0x3ce0798332819f 0x1a4a447c5710605 0x1f5435a83ad03c6) (w 0x54c0a688868d6b 0x221e480819e8fab 0x10a3eac22d0fa9 0xe4c1d6404386fe))) (q (q (w 0x13e428b80a291c7 0x127423089308a2f 0x16140fb8375093e 0x13fc06485c088c3) (w 0x239e1ca88e69203 0x1bda498c07f0a2d 0x180a49fc2b702e2 0x33440749438786)) (q (w 0x203e0a38770819b 0x9524a2c22d0b85 0xeaa4adc22d02ee 0x8643d949658952) (w 0x1a2412786928433 0x17d24bcc7830ede 0x73423c497d8256 0x145e4738516839b)))))) (q (q (q (q (q (w 0x26063ba84a50d11 0x17062e080c51201 0x1222026c04d0ea5 0x1a4c244c4e303c6) (w 0xaec2744901894a 0x7be0f787b29307 0xc0a063c0c7129d 0x253e198832d002a)) (q (w 0x261604c80930a11 0x1c824c3c96d05b9 0x260430449898622 0x215c2bb498b8c0e) (w 0x2fc18c83b090af 0x1f3420e819e8633 0x26361bd82090f7e 0x2172099c1330b8d))) (q (q (w 0x1bac1d1485d82a6 0x263e04c84fe8dd7 0x2112494c1711251 0x24a440b496592ca) (w 0x205e11680930132 0x1ec20bdc17b0ef5 0x1e9e3dc87890f4e 0x42a0f3c1eb03cd)) (q (w 0x45e08b808d04ee 0x11e20f5c0730c01 0x12ec32642778972 0x13c116891e8f73) (w 0x3dc07e82410052 0x26461da85fe923f 0xb7c3d981170da1 0x42c0468932822f)))) (q (q (q (w 0x12e43658479036e 0x45e08b84df0d4e 0x9c00780e9007d 0x1b425c830502da) (w 0xcf408581b704f2 0x1bd404081b8804f 0x1b62e580fc807f 0x17b42ef82f70f29)) (q (w 0x25dc03685c50bde 0x137c25c847311b6 0xecc191803f0536 0x9c006808d0212) (w 0x52400581170012 0xcf419f811f0286 0xef443683f3097a 0x1b627783f9076a))) (q (q (w 0x206239829b09bd 0x4241d98323007e 0x24013800d011a 0x2c19e833f0716) (w 0xef443686a5097a 0xfe41f9840f076a 0x1cca004c4ef0eda 0x98a006c071042e)) (q (w 0x39c08e800d0076 0x2419f8107058a 0x1b41fc84ef10da 0x1802004c8e10c02) (w 0x7540cf400d876a 0x9e0a980590eaa 0x97c04782bf021d 0x72c0d5403b81c6))))) (q (q (q (q (w 0x11dc353845101fa 0x47c1dd840d09be 0xb84277873f0eda 0x21f412f87ad05be) (w 0x84a01fc4ef0eda 0x3d2036c2e504f6 0x1c60e581a30082 0x3c0b1801d03a1)) (q (w 0x1db408f8070803b 0x96400e84ef0e7e 0x1db403686f505c2 0x554277803b021a) (w 0xfc07480af0012 0x7617b883a8013 0x2416f81850f65 0x13bc3b684bd0016))) (q (q (w 0x18042ed88db0736 0x236a004c8db00e6 0x11ec229400b83d6 0xeec305403b8612) (w 0x1cac46b8634807f 0x1b62fb86050e7e 0x25dc2ef88d70bd9 0x236c25e806d0bc2)) (q (w 0x1782036c3dd0012 0x1c62ef85ed0ade 0x12f44bb856f0bf1 0x181427788db00da) (w 0xe9422a850a811b 0x23e485827d09be 0x234312862b05ee 0x236c277897700e2)))) (q (q (q (w 0x26004806d097a 0x22036c2bb02cd 0x79c12e40098972 0x1db435281270586) (w 0x240a384ef101e 0xbdc25c866c80e3 0x19c42e980570f26 0x1a9440780730c4e)) (q (w 0x240a384ef0eda 0x1c41fa88e10cba 0x13a2004c009077a 0x4407b40718902) (w 0xa2416e408d81f6 0xa6c16040e98402 0x42614587b681eb 0x10da085c3e10671))) (q (q (w 0x1d0c07d802b005a 0x43e41482da821b 0x3ec119802b0e2d 0x43c1298257011a) (w 0x1cc31e408d8fd6 0x114327410f8c7e 0xb5a08ec7b9022f 0x12ec32f4127850e)) (q (w 0x12a4487414780e6 0xd2c0d0415590ba 0x5b61a788c882c7 0x616422830d0659) (w 0x8b404b809f0fc5 0x6ae04b89568343 0x72e0be83150871 0x79e04b83910745)))))))) (q (q (q (q (q (q (q (w 0x552109c7370745 0xf843e14257813a 0x14141c988a884b3 0x26404e809307da) (w 0x1b5c20f42638b36 0x39c3da427987ba 0xafe02c88de84f7 0x292161c1250fe5)) (q (w 0xbdc4878425047a 0xb5e25283ae814b 0x13f216fc4810d65 0x1ac41d042e18126) (w 0xdcc1f4840a85cb 0x11c01880fa860b 0xcf6049898e8647 0xcfe0e381c105b9))) (q (q (w 0x24a21d0c0470e91 0x24c04c83f58506 0x95436186f30212 0xd1418143f9845a) (w 0x10de1b68598881b 0x11460df81bd0489 0x135a229c891081d 0xcca239c1f107da)) (q (w 0xadc3e94479809e 0x80c24f44bd8562 0x13c02384fe8407 0x94c29d82048adf) (w 0xa9c25e459984aa 0x17162b9894e897b 0x139a2e5c1250811 0xd7c19644898912)))) (q (q (q (w 0x177e1b584e30ba7 0xcb4199802d0635 0x18961b584048bc3 0x982313c1310dc1) (w 0x70c21240e381c6 0x18ae4a884e4884b 0x8dc29182890579 0x131c27386b303c6)) (q (w 0xb6a144c5810ada 0xa9c0468627037e 0x4bc34e408d8262 0x20cc08687168adb) (w 0xd5418346358822 0x142c4874025804a 0xb82183c2f708ae 0xd6c4b242e18132))) (q (q (w 0xe4c1ca86f086ab 0x1c3c253810886b7 0x26400986c28a17 0x12a44af469d8ea6) (w 0xc9a352c3b10756 0x13fa193c0b1016e 0x632353c0b1016e 0x38c007418d863e)) (q (w 0x1b2e0228600863f 0x17da368c1230be9 0x1cc2f44447888e 0x7ac2ff45e98bce) (w 0x1bc636585fe8daf 0x13261c783e30991 0x135c26d826500f1 0x1c3e256897480f3))))) (q (q (q (q (w 0x16e238bc0ed05b1 0x22dc203840907c2 0x94c10282548b73 0x1c0417a80da840b) (w 0x1e042a581630a0a 0x239c3448393090e 0xc443ce868b0562 0x119c17d832c81b7)) (q (w 0xbd62c0806706ba 0x58c38083491125 0xd7446784fe82c7 0xe4c1ca852305ea) (w 0x16c435983b10756 0xbd62a5854d0a8e 0x1a2c17dc1e30d65 0x1cae06b87ee872b))) (q (q (w 0xb92399c4f10f4d 0x24c45342e585ee 0x23e04e808e8e6f 0x18e62f9809d0c71) (w 0x1bca050c0a1095d 0x1cfe14586e5038a 0x15242cb84c708e5 0x45e08b864c88e7)) (q (w 0x10143c081e30ec5 0x94a2cbc68b0d66 0x198a3a4c26704ca 0x1aca3a9c0730976) (w 0xa1c16e435d86ba 0x1d8e25d860c8eab 0x1db60ed81e30871 0x1036198840d065d)))) (q (q (q (w 0x243a3cec3fd0c45 0x7743f347a7813a 0xe3c1c880d483bb 0x1a7a06ac3a70746) (w 0x1a743c5469f8572 0xa4413584e68f6b 0x23405e87b5037e 0xa9c3f586c91012)) (q (w 0xa9c34581310c4e 0x243c1a787bc811b 0x1f5a135c2f7074e 0x1b92148c3e307d6) (w 0x1fea3dac46511e6 0xc2c0cb47b78242 0x1e62638078832f 0x135a3e1c0bb115d))) (q (q (w 0x1f8e1f484050692 0x1cd23f3c45f0405 0x2f41b347359042 0x23723f7c0d506cf) (w 0x1aac26c47fb80aa 0x252a355c37508ba 0x204c45b8409037e 0x16cc41587cf0db2)) (q (w 0x203e156812b05b6 0x210a393c34b0e4d 0x133424448218166 0x8cc15882749053) (w 0x1c3c0664233899e 0x1c3e022866084eb 0x4c416e482b8976 0x21160f5860c9067)))))) (q (q (q (q (q (w 0x6b436180ef0335 0x256c15880b3017a 0x123a0bbc1770dee 0x131c39f868b0fc6) (w 0x20fe15b883e90bb 0x792448c69d0f91 0x1cc33241e59012 0xa0c14646658976)) (q (w 0xfe60a983f8851b 0x94c3a481db0d1d 0x76c2c9489384aa 0x164e11686a304aa) (w 0x1c72453c23111c9 0x1eac2fc48a9813a 0x1c9c1c7814e8f57 0x71c0a983a3074e))) (q (q (w 0x131c39884db0e3a 0x165c08884c88e3b 0x1a2c11b84070fc6 0xf9c38081c7098e) (w 0x1b940e282448223 0x143c35444c98516 0x1d4c337450f8d16 0x1d4e0a3866a8b2f)) (q (w 0xaf2457c3e91209 0x1a2c2b3c5450ace 0x235e04c8914919f 0x3f246ec27f0d29) (w 0x239602c8131013a 0x232e12080931195 0x10f2482c4a7108d 0x113412e85a700ee)))) (q (q (q (w 0x4da03bc5fb0312 0xa4c29141379292 0x169e03b85f684bb 0x17fa482c9050481) (w 0x18142fb891584ae 0x12dc2fc83c11267 0x149e03b84b30a4e 0x252632982570c99)) (q (w 0x18124a5c8e10c19 0xefc2ed425784ae 0x17d430482c312af 0x19324adc5fb0fe2) (w 0x20324afc059131a 0x169c4ab860906f6 0xbc47285f892cb 0xea425989650ca6))) (q (q (w 0xbe4ad89570b4e 0xedc017895f0cc1 0x169c30484b312b6 0xd43bb402f92ae) (w 0xcc43ac819f03aa 0xa2c0a9837b00b2 0x182421487990506 0x169c4a586008b4f)) (q (w 0x17ca2b4c02f0ad2 0x1a4442245a7878a 0xf8403385808d23 0xa4c202854b07d2) (w 0xa2c141837b098e 0x180425d85a70f32 0xbc2b486910bfe 0x17dc25986050c12))))) (q (q (q (q (w 0x180a017c71300ee 0x1792017c02f0a4e 0x24cc2ed40779292 0x17e41e383bb00b6) (w 0xf0425985fb096e 0x21f4499405b8c06 0x12dc2fc83c100b6 0xf1c2ed84b30c06)) (q (w 0x112421d85fb0c06 0xbe258860d005e 0x33a02dc6d70c19 0xc2c17a42938646) (w 0xc7421f430b8e96 0x2bc10243238916 0x40e22b81028783 0x101221dc38d005d))) (q (q (w 0x1da4497443f87c2 0x1acc24184810917 0xdec20283e107d2 0x68225bc457098e) (w 0x1ba412185278062 0x15a611682a710e2 0x8b4129852704a1 0xc1c1ce80a48a4f)) (q (w 0x180a052c4570206 0x8b44a941038776 0xfd22d3c287073b 0x45430643f58516) (w 0x1daa2f2c64d00e6 0x17fa348c3bf108a 0xf142aa802f022a 0x4562ed86910ece)))) (q (q (q (w 0x193a2aac20b033d 0x1df2348c64d00e6 0xd44183878f04fa 0x1af4306430785ee) (w 0x1d9e24081f086a3 0x9523b5c6bd0bf9 0x23123bec23f07ea 0x8b43be478f8132)) (q (w 0x211614585468efb 0x1d1438985010bfd 0x17d2280c3b7022a 0x12cc28044d389a6) (w 0x1662280c6010206 0x3ec07b804705c2 0x22622ccc0c1045a 0x9540b88547102e))) (q (q (w 0x223a0b8c22d0182 0x11141c645498a92 0x181408a8501005e 0x140421d81148e8b) (w 0x113622685f68877 0x24c494443b8876 0x4243c788c50506 0x1d1421d87990eb2)) (q (w 0x1c4c0178115045a 0x1ad221dc4b10c1a 0x1124222867f0f1e 0x3041168429071a) (w 0x45438985010876 0xbfc26c443b805e 0x11341c642ff8516 0x140408a802f0876))))))) (q (q (q (q (q (q (w 0x8b40848170805f 0x1b8c40b8546822b 0x19b20b8c22d0212 0x181a1c6c61b07fa) (w 0xffc1ed443b805e 0x9de13b84de87b7 0x17e21ffc563051d 0x26407c44458986)) (q (w 0x4443544449809e 0x864173411187ce 0x23241b7421985d6 0x12a4286873a889b) (w 0x1272258c09d0956 0x1222261c4830f9e 0x14061b5855b0b6a 0xbfa286c2870ead))) (q (q (w 0x1de424e4563895a 0x1f6c46547458906 0x131c3b48283045e 0x20627680808eaf) (w 0x13a434984310755 0x1e660e287868f1f 0xb7442381bd12c1 0x1f9a40bc285067e)) (q (w 0x11ce291847306f6 0x21f639383750665 0xd6c0508087075d 0xca419584ff0eda) (w 0x1d14230893910a2 0x131c241877902ce 0x286028804900ce 0x1534381858b114d)))) (q (q (q (w 0x11f410187cd0fa6 0x13fc393893906ea 0x7c4372846108e6 0x12403384c70142) (w 0x115c2c440a180a2 0x21c15e84af0f9a 0x14142e080c70ad6 0x1f9c2a585470366)) (q (w 0x26041ca83ad0652 0x2841c983ab0d16 0x21e0288049098e 0x17e2050c1610bf1) (w 0x2a42fc40c7852e 0x58612385f88153 0x17e2053c0a70bf1 0x5a42fc41b38982))) (q (q (w 0x7e00f85f882d3 0x17e20f8c1f30bf1 0x244c2fc41f38e72 0x91e11c86368407) (w 0x18e214bc7330bf1 0x8e409b435b8472 0x8e618385f8826f 0xc0618086dd06c9)) (q (w 0x4c1d284ad0e75 0xbc3314015802a 0x1f2407c43078cce 0xabc15a854a875b) (w 0x1c282852101a2 0x27c1e48244800f 0x5bc01d8426855f 0x52c22a849d0662))))) (q (q (q (q (w 0x1ebc1bf819d05de 0x82c02b87930aaa 0xee0c78491098a 0x6b20c7c14d0489) (w 0x26443d41ad8562 0x12ec03986148417 0x18540398616856b 0xebe44f865c85df)) (q (w 0xa2c0cc81c10dc9 0x22dc2c24199829a 0xf2604c80ed09fe 0x210c00d8013065d) (w 0x8b437186c30386 0x1032239c4cf090e 0x55c206449d91e6 0x210c2b8849d0de6))) (q (q (w 0x27404c80ef09f2 0x121c11684cf08e6 0x5f4218842d09ce 0x1ee2216c6f70d46) (w 0x12ec08784738012 0x19ca24ec3a9028e 0x1306334867b076a 0x11cc31e83b50c7d)) (q (w 0x1832239c4c10c06 0x1832239c473093a 0xd34429449d80e6 0x1eb2260c00909de) (w 0x15c2ea87ff036e 0x18a43d980e7033a 0x130433586190c82 0x22cc17141b7893a)))) (q (q (q (w 0x1ecc07387ad0436 0x86e33586190c82 0x88c32388750b99 0xd343d982e9044a) (w 0x6dc10d800909de 0x6de239860d093a 0x183434880e704bd 0x6dc309863b0736)) (q (w 0x75c0ed81e308e6 0x74c15582bb056e 0x1bc430541b7853a 0x75e0a982e483a7) (w 0x86210dc14d1205 0xd3c233434d89da 0xa1c26d884708e7 0x86407a87888983))) (q (q (w 0x78c37b40f589da 0x54c239421983be 0x11ce0d782cf125a 0xa5a290c7bd0f4d) (w 0x8dc4a642978286 0x175601685088aab 0xf840e0807506f1 0x4c41a382dd07d2)) (q (w 0x131c14386a9108e 0x140c17d86d88383 0x119c31285a9029e 0xd446042fb89aa) (w 0x119e13f893c86f3 0x1f8c13281c705f5 0x1a2c3af83e70e02 0x105c4b742fb898e)))))) (q (q (q (q (q (w 0x27443044d58a46 0x18a6155895c8bf3 0x18de372845f09a9 0x149a31cc1bd0de5) (w 0x15ec2f04527813a 0x1d1445889468c83 0x7544a346dd88fa 0xbc442d41d58ef2)) (q (w 0xe9c00d815d071e 0xbc604e88a90746 0x1c0e37b80310d45 0x1902184c3090e3d) (w 0xdec21b46418ab6 0x1c7e2ef8584886f 0x1092180c09f0601 0x23c41724425838e))) (q (q (w 0x128c28085e085cb 0x156c00e841f0af6 0x16b2280c3e5100e 0x107c18784690356) (w 0x177c1b584a3065a 0xcb2234c3e50a02 0xd02280c96906ba 0xfdc1f980d506b2)) (q (w 0x12e42eb473387ba 0x1ec239cc4ef030e 0xa5414d86e30fc2 0x24277873904fa) (w 0x1b3e1fb86ce8e73 0x2e436188930481 0xef437840b9845a 0x1e9e2ed84bb0f13)))) (q (q (q (w 0x12ec2f483bb0be1 0xef436b45e98f4e 0xbba2f4c4bb0bd2 0x22ac2fb826d0196) (w 0xfc2f484bb0c02 0xbc1dd866e84db 0x9b4183860b00e6 0xd9c13540738976)) (q (w 0x1b0c2588159083e 0x9b604e861b05ee 0x56417285430a41 0x22ea0acc2f70962) (w 0x120c216819105f2 0x127c37b87eb10be 0x115414e85d70932 0x19fc0e68369070a))) (q (q (w 0xf741c1840f09be 0x9f41b381590fde 0x8b427782410d86 0x50c1fd809d0676) (w 0xd642f484b904da 0x2e403988db0d96 0xb3426888db013a 0xfc00540738bd2)) (q (w 0x231c14c85e68017 0x137c13e86e3007f 0x56627783f708e2 0x186c17b84b1083d) (w 0x11b422a826d8172 0x13bc16684d109be 0xb2c34b827d013a 0x128440c429980e6))))) (q (q (q (q (w 0xb2c04084df081e 0x9f414c814307fa 0x176c03984ef0d2e 0x2c0ac88db0d96) (w 0x2e25d800b0f12 0xecc03d803900bd 0x73c0e681190236 0xe60828107042e)) (q (w 0x115420f84750c09 0x13bc1d383dd09be 0xe94254869704fa 0x1ce430d405f813a) (w 0x11dc33f80b910be 0x115420f805f04ee 0xe941ee84a909be 0x13bc16684d1074e))) (q (q (w 0x27434b827d0016 0x50c176405f8bb6 0x11dc0e480b90c36 0xd041f984df04ee) (w 0x1cc27782cd09a2 0x1a5c13e809d0016 0x50c207407b8bb6 0xd4c24b838d0c36)) (q (w 0x1ec1fb84df08ea 0x1a5c13e83a909de 0x25426f407b8bb6 0xe41c5408187ee) (w 0xfcc43684df081e 0x50c1fe80810682 0x274136403989de 0x107402f4081882a)))) (q (q (q (w 0x23142fb80390102 0x1a5c13e807b082a 0xb34268809d0e5a 0x176c0058073045a) (w 0xebc0f5803991b6 0xeba01cc4bb0072 0xe41de81eb0786 0x1c0c45d40398dfe)) (q (w 0xadc0fc86f680bf 0x16143eb85c480e7 0xd74242836080f7 0xcb400885d48103) (w 0x2cc27d40118666 0x237c0158204812b 0x14bc29c80950e9a 0x1cfc37c402b82be))) (q (q (w 0x1d9430640b9856e 0x18f4022863e820b 0xae116802a820f 0xbaa08cc0330fc9) (w 0x18fa08dc217027e 0x180209fc0390012 0xef430141438772 0x1a3430a41598c02)) (q (w 0x736082850e8393 0x73e0fa83b909a2 0x18040e7868d122d 0x1bec0b041cf82b2) (w 0x52c1dc876501fe 0x56430081cf033e 0x73207fc5f70082 0x11140328145043e)))))))))) (q (q (q (w 0x97c37a80c7003e 0x7e26885fb01be 0x37401b82610bf5 0x56430080ff003e) (w 0x1c641b5814e803f 0x71c1d1838f0a2a 0x84c20287310692 0x2a43b286bf0122)) (q (w 0x1e3412f403782b2 0x2a631e80df00cb 0x207420540dd8772 0x72207fc11f028a) (w 0x41407f810101b2 0x37626880dd0772 0x186a07fc13d11e9 0x3fc0d981110406))) (q (q (w 0x180400f803701ba 0x1bfc306401f82b2 0x101200fc01f006f 0x7cc30240dd9046) (w 0x113c3b285ff033f 0x56400f84450daa 0x67c0e480a8839b 0x1d94354827d10d2)) (w 0x73405081690153 0x7c3008445044a 0x1bc03702b2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1744443222983347055652775141621764),(4,139103321989303),(5,9335137992515239993397),(6,15101239382),(8,1842016232623218706),(10,3136185197056112009221),(14,59380540940373),(15,869287097327599668),(17,18135842856281024290144260),(18,14228693133),(19,454892702577008665),(21,252569994295902161458660843524),(23,2040039),(27,8892199922377853419572),(28,139103321989175),(29,1031390842704961553),(31,116558433525781),(33,62127104729095),(34,8120885333),(38,238713322386694149),(41,37782953708079925550268453),(45,14363033724),(47,2068959300762027352157247196250116),(50,12282151037),(51,7584014415),(52,454893802491289620),(53,30527775292244086690578438),(54,67077792981023),(55,1080991469421314214),(56,7583948862),(57,67073900716079),(58,68723839295520),(59,68916594002295811442384937),(60,4612100384781706362926),(61,2271877492634384626566694634569744),(64,563006584109260870),(65,1751951388109856789),(67,37783101218977171030482953),(70,53330676473881),(71,633901772789227628772026916889),(74,1751930493294796804),(80,95119098552372),(82,4612194980716322783285),(83,84122639949876),(84,37887359122879801308725909494623379508),(85,1837521980522930254),(86,77380586962747861326274601),(92,1819522973162725429),(99,106115557072948),(101,5838921759),(102,391843407506776071),(103,252556090025577527100190015492),(106,414377900196921350),(109,4612185974616713781292),(110,16106922076),(112,34155106153410185635667988),(113,118209782268051),(114,56630687555609),(116,562985690569449504),(121,360325355799781397),(122,1139543209829204127),(127,7932969233844632977544),(129,16711868512),(130,138552692973661),(131,963886880704634934),(132,562979093835259945),(133,15053106167432971141196),(134,3800484196624749502471),(135,1139528367697477686),(136,68725986992159),(138,37782141857665005685907481),(139,963886881375723584),(140,25994524802583868108587012),(141,9445602264933461123217),(142,1139528366354800704),(147,562985691710398512),(148,86871083065377),(153,79171347292193),(155,68915487017470571342905397),(157,292763115857379348),(159,1139534415145738326),(160,76473450434700800018342033),(161,14295441494),(163,139103254085719),(167,33853944789827131569438764),(170,454910295165706260),(172,10268442710),(173,88255311515560969450618884),(175,722987209224346665920328048644),(176,103365100077108),(177,8389238854),(179,67077793103919),(182,4021822604766240997454),(184,309503145848709327832360493081),(187,463901001746030617),(189,495452590638030895),(193,27204041017110589860069415),(194,56631426146372),(195,1153027620096696465),(197,247720521641435143),(198,1044962121572868231),(199,270245117720600596),(202,22542538678277),(203,53332153065480),(204,562979093499682854),(208,1744497694461101755688331256176646),(213,1787975784867209222),(214,19042611039491840274481158),(217,1876020),(219,68176163889199),(224,563003284097769497),(229,60480052191239),(233,16644751572),(234,60480052142127),(235,454914145603985449),(238,20605244964928205628136988629046468628),(240,67077793480751),(242,4058562949632722518030),(243,50583239565331),(244,131957436039345),(246,62129319985239),(247,1139516821416157327),(248,1153027618150424628),(249,563005484933226548),(251,1783487578738401321),(254,279805279438555332391464910852),(257,563005485268770868),(259,1842034374364053553),(261,238718270792998917),(268,61026586763311),(269,490921499461754888),(276,1783494178157273166),(277,139103322218702),(281,32989308706842),(282,532539),(283,499771),(284,563012082606972980),(291,8855121764102300934165),(293,9335119980315754881183),(294,123314603001751481291939888),(299,1026867447841759257),(300,68726725288027),(302,36876406867773700704780332),(305,1002760449472315026431040233493),(309,32946955209650384962371588),(311,4169459600602197123105),(312,68725986992160),(313,252558206272996199300352745478),(314,47832447131655),(316,77380587354569826074599492),(317,968380035039019167),(320,1819489987478298665),(324,37782252628212985899696158),(326,68725651234869),(328,309518863286488021993932832784),(329,16948752297899146146178560586592354308),(331,1085491218207727668),(343,46733271146501),(345,67076719501344),(346,139098824826910),(351,382835108136296470),(352,106115691282591),(353,62128916783129),(355,33854018585810625662386222),(356,100616857968790),(359,68723436593188),(363,67625804152854),(367,8389533775),(368,1769943792292634630),(376,247615816287224993892413014041),(378,309517956260005348253733601324),(381,563011532784148565),(382,7382458423),(383,563017027187785773),(384,55531041890309),(386,68725986926624),(388,109408185655304),(389,170161456459304729067118863106752651837484),(396,56630687506439),(399,968374536339767428),(401,8892375605649576943782),(402,563017030409134125),(403,19647369056666439204921348),(410,1567320846489067599),(412,224306412503116),(414,1787958190802116614),(415,59927746158624),(417,382836208453361669),(419,67074571862063),(422,1139543209829449888),(424,16911966263),(426,56630687965263),(427,1819522976518250549),(429,9297843628468399939605),(430,8389271631),(433,12282150975),(434,454892702778163205),(435,30238247649287),(439,68727060865116),(440,309515537338333352333466976260),(444,21460573363691889757585447),(451,123709689569425),(452,436884902144081945),(458,1024047),(460,14351972260597132320786),(462,2398355985748178935849),(464,30238717452295),(470,14646962506250126950404),(480,88861619117782906542817286),(484,1967616584337292349532083813761030),(485,1157557610485874752),(486,136354475475031),(490,37936372719621),(491,3542193743102302847003),(492,463924642387099655),(493,990912328974688415),(506,309503447969474753250602401796),(508,37782658352987170354176022),(511,14905527693099577851948),(518,11953940565910712549380),(521,213861857525859),(523,37782363340203724858834988),(524,3320765255824458498092),(529,53331481591816),(530,55529901105197),(539,558508482442772561),(541,2039910),(543,68725987041360),(545,127004733792278),(546,1744948),(547,128108608659496),(548,29138736037893),(550,309519165702423879936184533068),(552,29140346839060),(553,77379554490082913703403580),(556,62129185644621),(560,14610330262619115962409),(563,35738087759892),(564,1382798665592750286007014543414899185933451285),(565,901253294632539205489865859109),(569,110016861775403971802210345),(572,43985028718597),(575,62129319985231),(580,1648384541343924302),(581,2535603291982183741980529763196974),(583,3320765255824324354092),(587,30240126787609),(589,508967235126427693),(590,8322211925),(600,454917993894682649),(602,2039892),(603,563012082607071285),(606,283760315320401964),(608,901258132033129809411611992108),(609,7583957039),(612,68723033874452),(617,88514981249040),(618,309510702373046261654355296300),(622,563000534513369133),(624,499953440211329074),(636,213856219611140),(638,216055242866692),(639,218254266122244),(640,8389255236),(641,213858904293420),(642,222652312633348),(643,3318039),(644,224851335888900),(645,4612194960922965811241),(646,563000535318700052),(647,869291495844192348),(648,100615381196903),(649,26391030824985),(650,68727060832341),(651,26297235877333742808776708),(652,563012082607071317),(653,68726255476821),(654,3350805),(657,3320765255823988736044),(658,123614657439076978249580550),(659,25995041347460474903707669),(662,3318049),(664,3219749),(665,3252517),(667,3350821),(670,3252519),(672,3350823),(674,216057927548972),(675,217707194990636),(676,30226466282644251840389124),(677,222105241501740),(678,224854020571180),(682,558481542260047916),(684,3350833),(685,216060075294796),(686,220458121805900),(688,47832917008403),(689,563017029201076269),(690,3350845),(691,19345137664825822487609374),(692,212951378829076674853833261080),(694,53327991848977),(695,218254735982601),(697,3252549),(698,3318085),(700,3187015),(702,3252551),(703,3318087),(704,222657145061452),(705,14647120165776485146642),(706,217709342736460),(707,27204004159657838140555282),(708,218259904036963),(709,224307217989731),(711,3318097),(712,222108194734179),(713,255033179546553311831286497284),(714,968378385771577503),(715,139103657705574),(716,30830818381368988665118745),(717,3318109),(719,454900949786730537),(720,138542827675701),(721,563017029805056045),(722,18135842856281025699545094),(723,4611978786491718869033),(725,47832447229983),(729,35738154696735),(732,4612122899480167415840),(735,1787976885586771972),(736,218258896838660),(737,454896551270432809),(741,53331682910233),(745,61028264697924),(751,67076719501380),(752,12027736550504988786756),(754,7822284231713457963063),(764,382841706011369489),(775,722987208486467894123423760388),(786,6510313551),(787,436884902009823257),(788,7583834159),(789,549499634591744047),(790,88859848225856477404135430),(791,30225285519868054475153412),(792,1819516376227201068),(793,1819489987813892140),(794,2089338270595290063989420543066116),(795,309519165112046997085994041390),(796,270246217769164845),(800,30830929201459865328386116),(818,139104327958615),(836,6912925778),(837,1024062),(839,4575080794195117850661),(840,1139528367697559616),(841,679998),(842,382838957635182617),(843,382838957366747161),(844,4575080795294830805029),(845,67077793439806),(846,247727118711201797),(847,3691241494),(848,5838888982),(849,34088551882774),(850,10847149433936289382440),(851,1787946096174227460),(852,8389361724),(853,4612235519709501988897),(854,9297884160865784561694),(855,30829748429675369062522886),(856,55531042136100),(857,1024110),(858,504459239197163524),(859,55528894136325),(860,8389509182),(861,53330877685777),(862,8389140535),(864,88859848212345678522023942),(865,30240126828564),(866,30240126607365),(867,30239925592079),(868,35737819283488),(870,7584145470),(871,9445872508951267483836),(872,86865780940825),(873,9297843613625530097688),(876,745534),(877,507955),(878,62129319837743),(879,53332421533776),(880,35738154885152),(881,32989040254996),(882,8389492796),(883,35737819299878),(884,35737819324454),(885,414377898989232148),(886,62129655373895),(887,35737349390367),(888,14363033721),(889,32989040255012),(890,106115691372716),(891,34088551882790),(894,454892702644117542),(895,2072628),(896,8389492828),(897,34088551882759),(898,1026926273861558336),(899,9445602264932790042685),(900,43985163067417),(901,508960088904769561),(902,1044962112981942327),(903,1026937271394009175),(904,463893304023654407),(905,2039860),(906,563003285440045109),(907,2398355985746165424149),(908,55531511914516),(909,8188207183),(910,309518863138878036757067407380),(911,14610370798864858447940),(912,38487470710809),(913,9445602263833748168857),(914,1026920776303419446),(915,68727664648261),(916,26391030841369),(917,106115154305177),(918,382836208453320729),(919,4538191810746502094868),(921,9335065932714930765830),(922,8191322725117076349008),(923,29139474259987),(925,382835108740366361),(926,105559626096665),(927,68723168157741),(928,131947905425433),(929,56631627014151),(930,67077793251375),(931,1044962119425245271),(932,33539064520726),(933,4501510013223724130348),(934,30240126844950),(935,22542136057878),(936,563017031214735452),(937,139103255052384),(938,562985691106377760),(939,37783101092859337825787910),(940,454892702174330905),(941,68725987041312),(942,131945757810729),(943,563017030140862524),(944,33854018585804027250196524),(945,1745020),(946,116556621946973),(947,37783101327077308130345006),(948,563017031214342189),(949,12885925943),(950,56629546967087),(951,6912925718),(952,1139543209829392544),(953,62127104794641),(954,8188207207),(955,30829748465705265861550086),(956,8187682863),(957,60480052568102),(958,309501634506904309066553769988),(959,2072696),(960,4095641104608263618604),(961,6912925734),(962,62129320009815),(963,62129655570480),(965,19647295310230786880356356),(966,1564797),(967,56630687809575),(968,12282282007),(969,62126970511368),(970,62126970707985),(971,3320765255824458637356),(972,508963385963290661),(973,508962289068720132),(974,9298172445675748294686),(975,508942496047636512),(976,1080990368634101844),(977,56630687973398),(978,22542136057876),(980,14905478154053499658272),(981,8892344059559316553780),(982,106115154411670),(986,68726255534125),(987,14647097623035779424273),(989,1135032458745126981),(990,3136320334185749331972),(991,62128917086216),(992,26391030702085),(993,54431664300057),(994,382843355748802580),(995,31131979875570177766735876),(996,1787959290313760772),(997,26391030841351),(998,508966136890007593),(999,401455),(1000,901211),(1002,1764713253186938012756388855562244),(1003,33853465129440271045066768),(1004,14905230449475850674213),(1005,68727060865084),(1006,3691241497),(1007,118210453299254),(1009,68727664812109),(1010,25993897505195122300600324),(1011,563012081197359145),(1012,8388993063),(1013,34088551653395),(1014,483383),(1016,118210453495967),(1017,7584096288),(1018,53332421550112),(1019,47834460512281),(1020,4501460462632102674469),(1021,17044108132369),(1022,25692551701197325070286852),(1024,68726255534157),(1025,7382425631),(1026,4169419068205819101221),(1028,3691388975),(1029,9298185950420471021628),(1030,454910296977645593),(1031,6510092319),(1032,7382483003),(1033,483359),(1034,6510207008),(1035,562985691106353184),(1037,53332018831392),(1039,33852284393686771224117264),(1040,2089231806845254059076751081005060),(1042,16106922016),(1043,167681563672652),(1044,1648379043114606670),(1045,1139536058171293783),(1046,56631425687559),(1047,68726255427661),(1048,2662705),(1049,436884902009765913),(1050,50033617788953),(1051,59380540940324),(1052,2271751207637107473953484406128649),(1053,59380540940356),(1054,68727060881470),(1055,56628540227631),(1056,463906499438460975),(1057,2089231806845254059076751080964100),(1058,14610384289870383587374),(1059,563017030878896181),(1060,33853944789819433645621292),(1061,17593863929873),(1062,6509764625),(1063,8389533799),(1064,563012083211083824),(1066,100613703393367),(1067,1463717709329129476),(1068,3320805789321354485764),(1070,4612122917074501034037),(1072,35735805788177),(1073,391858252256043033),(1074,35737819299862),(1075,436884899660742676),(1077,53332488216601),(1079,35738154885168),(1080,35737819324438),(1081,391848905400557593),(1083,508967236401635369),(1084,130299711848496),(1086,563017031214538760),(1087,47832447205383),(1088,563017031214538822),(1089,1842018980395655174),(1090,83569393803297),(1091,19647000139804861551255560),(1092,217714912608302),(1093,47833118138390),(1094,56630687997974),(1096,14646962521644095184919),(1097,37479061866044756433608726),(1098,53331078938633),(1099,563012082606809141),(1100,391843406902665236),(1101,56630687506451),(1102,33539064520742),(1104,60480052568151),(1105,30830818381368988665061396),(1106,727939572700690847966047551493),(1110,2064446),(1111,37783027504065619404734508),(1112,62127776063527),(1113,106113677393950),(1114,688320656035437137980463185938),(1116,34088887427092),(1117,30829305680793252013326340),(1118,27203967239144242988359686),(1119,30224768984008543076139012),(1120,17531416839961858464342022),(1121,62129789739056),(1122,454892702778335252),(1123,116551789518869),(1124,3542193746401240399948),(1125,247606143699950350403966803974),(1126,5839142991),(1127,37781293307437064820981790),(1128,224305472921662),(1129,14905261979071758606377),(1130,391847256133115929),(1131,27203708975707365537128454),(1132,454892702644117512),(1134,382841706414252057),(1136,2072663),(1137,6107619350),(1138,3579051192005664514073),(1139,5838921747),(1140,35737349382169),(1141,4161200166),(1142,62127776047141),(1143,855784545655709849),(1147,1842007985816510510),(1148,6912925758),(1149,31131795439656287464644612),(1150,436884902143983641),(1151,106115154362527),(1152,1648379043114541134),(1154,4612172442925298786324),(1155,7382818903),(1156,7584096348),(1157,382843355748802585),(1158,6912925747),(1159,55531042127892),(1160,2089231806845364757556692634509333),(1162,954818649896853529),(1163,106113677860894),(1164,8188125263),(1165,454910295635566617),(1166,6912958551),(1167,25994118969711746852528148),(1168,7382507579),(1169,562996686625349657),(1170,14942295080455551303696),(1171,283753167957860360),(1172,17531453724441157293981700),(1173,508942496182009897),(1174,68726724976693),(1176,3099161103420054618116),(1178,508942496182009901),(1179,62129789599789),(1181,222105711403052),(1182,32989308690452),(1183,30240126918697),(1184,62125561405457),(1185,14295441504),(1186,454896551404675113),(1189,1015895),(1190,4575080794195117850668),(1191,11953940565911384195142),(1192,56631426015279),(1194,508950742452011053),(1196,391835709247488007),(1201,123616465476733266517180420),(1203,441403896880578610),(1204,8389255239),(1205,68725315878991),(1206,1819489987679658030),(1208,79169199546393),(1209,6912925781),(1212,6912925751),(1213,4575080794195117875246),(1214,86867928686625),(1215,46733941866501),(1216,7584145495),(1217,7382360095),(1218,1842001386330562566),(1219,14905261974673376526368),(1220,463918594938707993),(1221,16108011607),(1224,15101255764)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696052,get4 s2696052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8940b080a10151 0x28605381b3088a 0x89405080c70151 0x17400781b3088a) (w 0x180400f803700c2 0x7e37f860d02b2 0x37422286ff0209 0xb8a00fc159003e)) (q (w 0x213c21d40378f1a 0x11141d481d280bb 0x101a00fc713003e 0x9944084061820a) (w 0x29e11081d08143 0x1c0c054c0171261 0x37636885da818f 0x74a0acc8850c05))) (q (q (w 0x5861e183c7077a 0x5a60b0812b0c05 0xf1430e888d0bfd 0x2bc0b48621005e) (w 0x5a606f860101ae 0x4ac3a982ad1159 0x18520b0c16101be 0x58430b8045088a)) (q (w 0x35e06f80d702d2 0x35c37f80650c19 0x35e22286f080cb 0x35a0b0c7130c15) (w 0x19406e825f01ce 0xa7437f88ac80cb 0x1b3a032c16100ca 0x12ec08740d789d6)))) (q (q (q (w 0xacc3ad8418821f 0x76135801c82c3 0x1272047c2f7011d 0x146424e416984e2) (w 0x5ee243817a833f 0x1d9a0e4c1d903a9 0xa1c48241cd8906 0x7461f38290839f)) (q (w 0x2020e9c4c7068d 0x5443ea4081862e 0x5604d801483ab 0x4320d0c09d0341) (w 0x8742fb410d8822 0x7ae11185f683b3 0x17da0fac2250bed 0x89c2fb41f98896))) (q (q (w 0x84e10a85f6840b 0x17da031c0630bed 0x5942fb41898312 0x5ae0b585f682cb) (w 0x17da0d2c1a50bed 0x6a42fb41a38346 0x69e0d385f68353 0x856145821b0dc9)) (q (w 0x15ba10bc1f50351 0x624220421d8162 0x886243862a843f 0x2364167803106e1) (w 0x1640a98759004e 0xb140c4825a8447 0x1a407683f8844b 0x86010831e844f))))) (q (q (q (q (w 0x25fa12dc30d0039 0x2544494015802a 0x76410981b884d7 0x14bc001815c8373) (w 0xa14283850301a2 0x904121896d04fe 0x944293825302fa 0xff430a40d1845a)) (q (w 0xf412f41d98cba 0xf610f86f50642 0x16142bb836d129d 0x13c023856f0a12) (w 0x218c217874c8427 0x2292128c4a90182 0x1d5a12fc001010e 0xa0c00080990b4a))) (q (q (w 0x6243c8844284db 0x674189877684ef 0x82422e82f5010e 0x211c0e9850b0546) (w 0x184c26382870d16 0x672043c2b50c46 0xa143bb850500a2 0x24ac06280c912da)) (q (w 0xab444586290412 0x14f412f85c0818b 0x131c1ca87690a8e 0x204c062811d0cb6) (w 0x2292043c3a9010e 0x14f42e0800100a2 0x1eb4241888880a3 0x11843e888e3015e)))) (q (q (q (w 0x17d4124881300a2 0x19c1248277010e 0x17d42d585fa810f 0x26043038045010e) (w 0x90400b815c810f 0x1514141822f059e 0x5ac0d240c58a62 0x47614289348193)) (q (w 0x33a0b5c09f1175 0x3e411888fb0062 0x1640a988c50d6e 0xcc07c40cf8eb2) (w 0x7e40d4402d805a 0x77c37e41a98312 0x1b0a0efc1fb10a2 0x75200cc01b0032))) (q (q (w 0x75636186e30506 0xc0a12fc2831279 0x1e0435942918ae6 0xad617c88be8533) (w 0x2b60a986b10159 0x193401c80090c79 0xe4c1058858858b 0x1ea2165c689095a)) (q (w 0xbae19382e58a0a 0xce2177c4ab0c1d 0x61400e4207840e 0x34420882f70602) (w 0x76293822d1082 0x4604b839f0021 0xcca068c1bf12a9 0xe94009838f086e)))))) (q (q (q (q (q (w 0x27c00c86c3074e 0x27e3f582e48027 0x57e0af826b0a5d 0x6160ae85330b59) (w 0x259a135c13b1041 0x61426042e587a6 0x1a5c116815e830b 0x12c3c9415f8e5a)) (q (w 0xbc620b82f08097 0xbd600c86c50f7d 0x18ba180c89101ed 0x1b8c361825f0516) (w 0x62406f8260860f 0xbd41bd81fc84c3 0x29617b80a483fb 0xdb429d83c10e69))) (q (q (w 0xe4422c87bd09fa 0x1eec34183a506ca 0x4c0af4313845a 0x1a1c1b38313082a) (w 0xb62189c5f306b6 0x261a18bc2db11a6 0xc5c15082a90502 0x1fd440d88150b02)) (q (w 0x5e43e542818256 0xaa641687e48543 0xcc218fc1ab0045 0xc3e1b68049061e) (w 0xc8614184cb0ebd 0x79c27f828d0a8d 0xafc0598928864f 0x2cc1fa432d8e52)))) (q (q (q (w 0x7da19dc2bf0e52 0xcee15f833b0f92 0xee3ca803b0e49 0x21da1a3c0490335) (w 0x1641b6833106be 0x115c376848a8693 0x7c2f141df83be 0x16400343538c76)) (q (w 0x4240f383430052 0x24a43a6819d045a 0x8b419081e70212 0x422003c3e70686) (w 0x71c26b4359845a 0x7c2f641c789b6 0xeb42a3435b8ca6 0xa7c143817086bf))) (q (q (w 0x9ac433429f854a 0x9ae098822d1082 0x8a152c0551071 0x2c4027850512da) (w 0x4ec07b80fd016e 0x3dc05882ea86c3 0x3f405b804f0276 0x9fc13540b181ee)) (q (w 0x2de098869d0dc6 0x1fac37b870303f9 0xbae2b7832e84d7 0x1d320d1c0410345) (w 0x53c49643718f92 0xa7c2d34383835e 0x16444387a4853f 0x14143198316870b))))) (q (q (q (q (w 0x1d3c0c582010166 0x8b41058131070a 0xc5e28e85768317 0x70c0ed87c70eed) (w 0x144c16d87c104ca 0x1e94104879f0e52 0xcae19587fc8717 0xf3a1c6c40906d6)) (q (w 0x37c080438f81d6 0x24ec3e782da8203 0xf621d6c5810832 0x129c2558489062a) (w 0x220c1cf81bd047e 0xeb4142813b05ba 0x16042dd8339080e 0x206c3fa840906d6))) (q (q (w 0x1b0c34786e2875b 0x13fc03f860e875f 0x4f609e80f48777 0x1f41a681ef05d9) (w 0x18c102814509da 0x176c2e385fd0c1a 0xda41be836b03a2 0x12442048407075a)) (q (w 0x206c1c6407d904a 0x231c07e804f008e 0x137a03ec5ff00fa 0x51613e82d510f2) (w 0x51410380e10c61 0x9cc37140e18b02 0x13a4293801d0432 0x15a437482a70062)))) (q (q (q (w 0x7611a822d10ca 0x1b8c36181c3051d 0x13a20a2c5650022 0xebc0e8c2b70432) (w 0x30c0b583ae83df 0x86424288eb0e06 0x1fb440182b90d3e 0x1b6438188bc8187)) (q (w 0x5ae08882b9075e 0x147c1d3801909f9 0x8b438188b50a4e 0x8dc34a420783ce) (w 0xbe417b815e84e7 0xf9c44980f10666 0x1a5c11681310806 0x1c6415a415f8e5a))) (q (q (w 0x7ba15ac1e7074e 0x1aba0f7c3e70fda 0x2140fe42b9823a 0x133c13f82330d36) (w 0x21943748031054e 0x106c2f04085845a 0x12bc121857f0b16 0x22403f853f0a82)) (q (w 0xbf423e81fd0302 0x7f6458822d099e 0xbf4158847d04d5 0x1c4240826e869b) (w 0x131427b860901c2 0x38611a82cd0802 0x9be271872f09d1 0x6a2164c1bb0591))))))) (q (q (q (q (q (q (w 0x1e040708607040a 0xf7420183df07ca 0x4cc03187150c1a 0x9bc11a840102b2) (w 0x6a6168869281c3 0xb2407086eb0746 0x36403181010122 0x25f40ac81330bf6)) (q (w 0x181a06cc11f0802 0x1dc4304851104c2 0x4142ed85fd01be 0xe8c1b1869281c3) (w 0x37c03181010122 0x47c09485db00c7 0x1fc403185ce8203 0x384202810106fa))) (q (q (w 0x1f406c85fb023e 0x1004262838f0bb6 0x4ac098801c80c7 0x76031807d0752) (w 0x30c02080ff0be9 0x2441cf80ab0666 0x17f43f681ef028a 0x7420187650bb6)) (q (w 0x1832048c07d00c6 0x17d42878609027a 0xdcc304816b03ea 0x744202837b06d6) (w 0x2442fe811f0fda 0x176c03e8063003a 0xd9c0e182b4803b 0x231c34b873b02be)))) (q (q (q (w 0x1f4031822d003a 0x94213401d8bfe 0x962378165014e 0x187c38e8723048d) (w 0x189428a86570c8e 0x1aa413e81110e2a 0x2844a6406387ce 0x246187831e80fb)) (q (w 0xf7c1f2801103b9 0x4624089090156 0x151c15780910155 0x1014261894d0a9a) (w 0x21da048c37b1026 0x10541bd87cd0022 0x131427b85fd00c6 0x1cac2fa40118802))) (q (q (w 0x2460dd82cd0122 0x131426884f300c5 0x2443d640638802 0x441e7809181be) (w 0x18c2fd8401098a 0x24427b4011803a 0x95c30285db015a 0x17ec031860d0022)) (q (w 0x182400e8401098a 0x1e044c185228023 0x11a4212859e8123 0xf7c1f382f702aa) (w 0x2b625c8604814f 0xea400e8105014e 0x1832053c0110922 0x29c0eb8715015a))))) (q (q (q (q (w 0x1dc42fe40c3803a 0x183206cc407023e 0x17ec24880d905f6 0x4405380c303ae) (w 0x100c1984011803a 0x64447b82db11a2 0x1ba42b4839d0326 0xea4140893f054e)) (q (w 0x174a053c8e507ca 0xebc0b5839f06d6 0xf941f388031026 0x14240ba83468187) (w 0xf7c24780ab029a 0x6ac29540ab87ca 0x205419981350092 0xe7c35d80ab06d6))) (q (q (w 0x7bc04e80970a4e 0x12649f83430186 0x204c202837302d5 0xdf420240978c4a) (w 0xe74381878a8157 0x122061c93f054e 0x7400883a9014e 0x1cfc40f80068093)) (q (w 0xac405584b90c1a 0x30c48481d70c0a 0x1e49f834303ce 0x1c381852701a9) (w 0x30c312893f012e 0xea4024834303ce 0x2122003c01d0022 0x230a008c1090b86)))) (q (q (q (w 0x90a024c48303f6 0x177a04bc2410d32 0x5440a785750606 0x11cc16785c30b5e) (w 0x6bc117892d0506 0x29e1f083e9098e 0x1dfc30583b70209 0x30e21d860a8157)) (q (w 0x61206ac2e507dd 0x2ac08140d985f2 0x1b4c2f340ab8c16 0x386145818e81bf) (w 0x3fe186831511ad 0x90a080c01b0605 0x40e18181010132 0xc7400781e90191))) (q (q (w 0x87c0c680e3087a 0xbe423c400f8312 0x3e223800e8193 0x792071c4970bf5) (w 0x42615b86c71162 0x27a094c2831089 0x27e1538871017a 0xcc205ec81f0339)) (q (w 0x1c642ff412b806a 0x12cc1db8605007e 0x672055c60b0156 0x10e2099c1730392) (w 0x4dc31e413d82f2 0x182c1df80aa826f 0x51648a86048157 0x10f40da848d0079)))))) (q (q (q (q (q (w 0xf6223818900de 0x131c1f083e904b9 0x97c05d82bc80df 0x216404c84490dc6) (w 0x15742b583950d16 0x1a2c1ca8566829f 0x111c21e4155906a 0x5b426c41598312)) (q (w 0x3620afc4c70d52 0x1f1448d8245038a 0x1aca06cc287039e 0x3444a64165858e) (w 0x5b600485fa82d7 0x182a055c0ab0c01 0x27406c4173896a 0x5cc4b980c281b3))) (q (q (w 0x12fc30240ab8156 0x5ce15b862e8187 0x15bc27f812b04a9 0x9ac15b85470f92) (w 0x4ae116834d06f6 0x24c37980170c12 0x1c7a0bcc22d0482 0xf84029841d0b06)) (q (w 0x1aa437284c707d2 0x5e20c2c6f3045a 0x180c06186f302ae 0xd340b940c38bb6) (w 0x4aa0abc26b05ea 0x24c04c837b01a2 0x90a0b9c6090257 0xdec09580d102ae)))) (q (q (q (w 0x55e01a840c8257 0x8b425f812b0cfd 0x60444e412b8c06 0x13f4147853b0362) (w 0x224c04a80b30abe 0x1abc1b840958386 0xa0c039812902f3 0xd940e18095098e)) (q (w 0x25611683670486 0x151a095c12b02e6 0x4ac301417382f2 0x8b410c81088257) (w 0x30c09585da8213 0x30e05584c5079e 0x2024095c7030d5d 0x4c415386e90d92))) (q (q (w 0x4c4370828504fe 0x60638b824082f3 0x60413f81d10d5d 0x21943748703023a) (w 0x8b40bc8679054e 0x42438182b882f3 0xdec15380850dd2 0x30c0bc85ef0bd6)) (q (w 0x11f449b8842810b 0x5c41f837b069a 0x8b412080930de6 0xd340b540c38c12) (w 0x8b441f884f06f6 0x189a061c0c30c12 0x24c1d0850512da 0x21040b5c1310132))))) (q (q (q (q (w 0x2de11680c3016e 0xbf4116883f075d 0x151c19e884f08fa 0xbf40e5822d107e) (w 0x6fc24d40c388fa 0x21405b860282f3 0x83412640858bb6 0x108c3df812f016f)) (q (w 0x160445c80930ade 0x159c2a786d900e2 0x151c2a5854d0a06 0x83424f41818586) (w 0x17843f2841d0ada 0x13f42bd855106f6 0x192c13b8684831f 0x63c465419191c2))) (q (q (w 0x904049823f002e 0x12bc36f83988327 0x6ae0ae852f0826 0x12bc10686df104d) (w 0xbcc20e841b093e 0x1efc19880330ada 0x6ac1618193008e 0x8fc12080170126)) (q (w 0x604267822f0d2a 0xfa40a7419386f6 0x64c4848191087e 0xdec0c084cf0e36) (w 0x17ea0a7c37b0986 0x566303860502b2 0x12ac0ac845b0841 0x24dc23d88ed047e)))) (q (q (q (w 0x1efa0a7c37b029e 0x178200dc04f0036 0x15e42a9812f016e 0x14bc29b85330fe6) (w 0x1204241837b02ba 0x1fe205bc2430036 0x56607c87bf0112 0x15f410688050bc1)) (q (w 0x11642c085850aae 0x4bc0ac80f10116 0xb0c1bd818f0fe6 0x90c00d84810906) (w 0x11c01683308037 0x1b6400d80b68117 0x133c132826704d2 0x53c0688191129a))) (q (q (w 0x6e241837b0116 0x120c00d8283119d 0xdec0a780d10586 0x344261894c8037) (w 0x159a05bc0a106f6 0x2dc26386b90e8a 0xb0c00d80b78142 0x6e1bd814f01a2)) (q (w 0x53c1bd80d10aa9 0x21f429141598906 0x4a42b3856f0db2 0x12040ac84c70506) (w 0x53c06882c30906 0x2dc00d809306f6 0xdec161814f01a2 0x2de07382248037)))))))) (q (q (q (q (q (q (q (w 0x90c0a581a301f9 0x21400d860881cf 0x3e007803c8037 0x1dd200dc7410035) (w 0x24dc36e8181099e 0x20f201ec37b08fa 0xf4050894d0ace 0x11f416186dd126e)) (q (w 0x6c3a0860906f6 0x1a9c07d401b810a 0x24c2a3803d8ade 0x47413f81ff0132) (w 0xab42d986ef0162 0x176c00d8602810b 0xa6c160811a8037 0x231a08dc187052a))) (q (q (w 0x1243f683af0976 0x5c208ec01b0c1a 0xcec148414f8fda 0x89c0a782830252) (w 0x1fcc08e84c710fa 0x12402c87bf05ea 0x17fa08ec5fb0036 0x17d2003c0ab000e)) (q (w 0x18041bd85cb0fe2 0x53e08e860d11c2 0x159c0ef826d0a91 0x1efc484868b07c2) (w 0xdec3f380490b96 0x25a4263805910fa 0x9240a780630e16 0x17f4055801b023a)))) (q (q (q (w 0xfc41b588288093 0x16742de84070812 0xe84211809d130a 0x1822031c0590f4a) (w 0x1d741c240498092 0x6e00d80490262 0x133410586a708c1 0x139c36d88130902)) (q (w 0x180a024c11309d2 0x55c0cd401b8036 0x152c11e85750a0a 0x59a08ec28d09b6) (w 0x18da0a7c1fb124e 0x14a409c8349050e 0xafc12f80490a8a 0x53c43e8769013a))) (q (q (w 0x176a0abc059098e 0x165c342401b8036 0x1da4440848e82b3 0x218c16b847f0726) (w 0xc4406088d504a2 0x27e34e809e82cf 0x1a5a0b8c3b50035 0x60604e802b012a)) (q (w 0x6043344187858a 0x4da0c0c69d030e 0xe4417484df0496 0x247c3f2861104fa) (w 0x3f4027804701ee 0x23b41224137813a 0x130c2a340d181a2 0x1a9c04e80d104e6))))) (q (q (q (q (w 0x17340a481eb026e 0x212c07b84ef0012 0x34604e80fd009e 0x4de1b683750655) (w 0x11c027873301a2 0x6c162809d01fa 0x12b40f580e681a3 0x1eec42583a50bb2)) (q (w 0x19a40c4800f013a 0x17f406886850c96 0x3460b8801b0302 0x14d4209859b01a9) (w 0x243c1a5815d0a5e 0x1cdc1c881e7074a 0x32404587e50462 0x13c09b40d5813a))) (q (q (w 0x2c409d80d5008e 0x17fc04e80f701fa 0x6c20080d1013e 0x4c0c3409f82e2) (w 0x1e741894013858a 0x6c0098669092e 0x2c60b6860c8027 0x6c00980d18bfa)) (q (w 0x242c0d483a48027 0xbdc05640d5813a 0x4c30685ff01aa 0x4e3008171013e) (w 0x1de01c84b900ed 0xec308811b0b99 0x17f400484ef0092 0x27415f87a500ee)))) (q (q (q (w 0x2ac00d83b5058a 0xee09f864e8013 0x2600d80130012 0xc419686290eed) (w 0x1ca42ff82bf11ba 0x8242898151029a 0x6c0098009001a 0x1d5c0b940098c1a)) (q (w 0x1da41d0869d00e6 0x8742a34013898e 0xc612f80fd01ee 0x14b400c804b0271) (w 0x97c1b3854b02e6 0x12e26380730e7e 0x2e401a80431249 0x3b43a682531176))) (q (q (w 0x1cc02580990126 0x5ca021c22d098e 0x12e37183670516 0x211c3aa84950d65) (w 0x125c0214077898e 0x2dc2fa40438d7a 0x4a204fc6070bf6 0x18f4007880b007a)) (q (w 0x27404c80930cc6 0x17f404f806d0062 0x6c00684d10026 0x1dc00484c70ed2) (w 0x105c19340138012 0x3243a2808b12d2 0x131c3b4837f0ee6 0x27a01ec09d04be)))))) (q (q (q (q (q (w 0xb7c178408b8086 0x1da404e80a504be 0x9f401b409f898e 0x3c0f5880b006f) (w 0x27c331863d0ba2 0x17f4045812100da 0x34021811f09a2 0x131c00d84010026)) (q (w 0xe1c229400f8012 0x57c0ec85d107a2 0x74c15182df09aa 0x4b434586ab09ea) (w 0x3c16682870246 0x100426284c70ed2 0x6c004800d09a2 0x1bc4009811f0156))) (q (q (w 0x3e055801b001a 0x1e94009c3b5118d 0x27e12f835e8117 0x94c3be81750359) (w 0x27c04980ed0e9a 0x55a052c22d0416 0x6c20085ff007a 0x66c11d82e4807b)) (q (w 0x166c206803507da 0x152c2b9858909fe 0x47404980590a8e 0x24c02c887d0ed2) (w 0x22c0b8803c815b 0x180400780090036 0x8c43bd83ba8013 0x14f4180856f02fe)))) (q (q (q (w 0x2842a3894d0a66 0x3dc48f8047009e 0x1b32007c47d01fa 0x5e4007403d836e) (w 0xed42ff809d123e 0x3e23e8401007a 0x3f4023804f0045 0x11443cc82448117)) (q (w 0xca407f80fc816f 0xdd425184cd0866 0x2e623e86dd00da 0x17fc03e809d0115) (w 0x2e4042847d076a 0xed446380b6810b 0x3c04280b982f2 0x2400d860108fa))) (q (q (w 0x2161628668801f 0x129c117856709c9 0x11f4061807d0482 0x10cc1bc84348187) (w 0x11f413780c281ab 0x212061c401007a 0x4c06140e7876a 0x6c300847d0172)) (q (w 0x35205cc00f0012 0x1f412084ab045e 0x9042c083fe8187 0xdb41ba84a7099a) (w 0x30c0d886dd00da 0x19ca036c49708fa 0x5e405b403b8076 0x1b623e806d016f))))) (q (q (q (q (w 0xec036809d01cd 0x6c00780b90246 0x3e004884f0012 0xea036c3150279) (w 0x24c2ff838b076a 0x169205cc7a5013a 0x11f405b407d80fa 0x11f4036807c816f)) (q (w 0x1f605b8401007a 0x21dc3c3837508d5 0x34c39b807d0412 0x152c2a685070b62) (w 0x3e405b85a50142 0x11f4036817700b2 0xea03ec401007a 0x1f6428940a181ce))) (q (q (w 0x141405082091242 0x1f404e80990126 0x11f40368401007a 0xec15f80e6807b) (w 0x2e401e81230092 0x6c0bb847d00da 0x24427800f0012 0x13fa007c94b0013)) (q (w 0x17f201dc53d114a 0x181c2fd818911fe 0x21c055403d9146 0x124c199403d807a) (w 0x4041f687d10ade 0x74c2ba859b0a8e 0x2ac143804506ae 0x8c422e845708be)))) (q (q (q (w 0x73c2868241048a 0x97c200803d050e 0x4e44a08728807b 0x126295854703ee) (w 0x12439481db024d 0x2ec01d854703ee 0x22644ac80f9016a 0xf402c87a501c2)) (q (w 0x159a01dc25f0802 0x97c41e84c90eda 0xf601d81670622 0xa1c12084ab03d9) (w 0x3c01d80e5007a 0x166201dc0090036 0x16fc197403d8086 0x1d5a021c5490b0a))) (q (q (w 0x1da44718155017e 0x21f40214049898e 0x782021c0ab008a 0x1d5c2c2854708ba) (w 0x131c3b480470ade 0x21f4226804280db 0x11401e804900da 0xf60558067098e)) (q (w 0x98c117859105c9 0x11408e8043015a 0x1da403380930132 0x131c02c887d029e) (w 0x88c3cd40498156 0x24c04c803d0092 0x1aac13186a8807b 0xf4143835700ee))))))) (q (q (q (q (q (q (w 0x3c00d8401098e 0x10a00dc0090076 0x1e1448e81630426 0xc4402284c700ce) (w 0x215c206403d8156 0x3c01e801a8087 0x2401d80990126 0x3e07780428013)) (q (w 0x182200dc4a5121d 0x24fc05240098012 0xf6089868a8077 0x261414685b108e5) (w 0x10e44c8275022a 0x11cc1a782630b5d 0x1442a34049925a 0x16408e8049119e))) (q (q (w 0x131c04980990086 0x88c35a4049872a 0x26402c82150092 0xf407c40498126) (w 0x7241b0405181fa 0x148c3b686b880cf 0x24740b184c90f02 0x1b612f83110102)) (q (w 0x12b414684dd0531 0xce404c89631192 0x20448e816300da 0x176a03bc89b0622) (w 0x213430140098012 0x17d4276811a80fb 0x125c03e85c70c1a 0x234301407d8012)))) (q (q (q (w 0x197203ec07d0bfa 0x21e055865f003a 0x23602a812f01f9 0x3403ec07d0bf5) (w 0xecc0208308814b 0x2bc0b78683034e 0xb0412986f7004a 0x9f40a582e9053a)) (q (w 0x1ab434b872d07fa 0x7d400580850c46 0x8b420082cd09e2 0x12c413c402583f2) (w 0x2143828653074e 0x8141ed85c88083 0x69411583410372 0x1b9c430816f0646))) (q (q (w 0x13ac06b84b90082 0x125c01281f9045a 0x1b0c0a586e304fa 0x5bc10281a48083) (w 0x196c2fc86e70bb2 0x1b0c0a580410cd2 0x125c01281f9045a 0x18040528607007e)) (q (w 0x962fd807d0012 0x85c0d2818d0041 0x860c481f903ea 0x46419740418bfa) (w 0x74301407d81f6 0x18040558763014b 0x17fc0478604815b 0xc8c11584b909d6))))) (q (q (q (q (w 0x183400481f90312 0x940568607076a 0x6243a340258c02 0x964a58024811f) (w 0x25ea057c0f50be9 0x251446c80ed0e92 0x47c057865300d2 0x16424880630316)) (q (w 0x180c2fd8497127e 0xa4a031c0250012 0x1cdc3ac8059009a 0x9ec2fa404d82a6) (w 0x5bc02681250e7a 0x92425c86050eb2 0x9425c80630c06 0x12e40a240638c02))) (q (q (w 0x940318601076a 0x112435a40258c1a 0x964a5802480c7 0x1a626382b30911) (w 0x26404984030355 0x131c37186f30d52 0x2402057c73f045a 0x12a05ac583066e)) (q (w 0x12bc05a80030126 0x2bc14181290b12 0x8b406285b500d2 0x2be26380730e7e) (w 0x16d42db82e10601 0x612034c0690742 0x25605980ed012a 0x2ce198835d0911)))) (q (q (q (w 0x2ca057c39b015d 0x153402380350b7a 0x1a8c3a682b10d5e 0xe6c0578069012a) (w 0x131c03986bd0e7e 0xf9c1b382b4806b 0xd4043809d0e5a 0x1adc02540358e7e)) (q (w 0x9401a86028097 0xb1a01ac0090922 0x1a2c1f0835d03c6 0x21ac2e587e30d66) (w 0x161c0294095898e 0xa2c23286e480a7 0xd601a85fa815f 0x10630380410c01))) (q (q (w 0x165430c40b38382 0x194434582ad053a 0x19dc33581890042 0x9400480350166) (w 0x85401d80688043 0xb3c467403580b2 0x16410a8153004e 0x124401a85fa804f)) (q (w 0x180c01080250012 0x1de43f4819c806b 0xc84053403b898e 0x2540e088cf051a) (w 0x1a602c803b042a 0xa0c34a84bf0cbd 0x85401388cf0cea 0x124403480590076)))))) (q (q (q (q (q (w 0x9240348602812b 0x242488021006a 0xd7418d4021804a 0xac1b380c9002a) (w 0x15ec01285ff007e 0x131c039873f018a 0xfc0254015804a 0x131c03980150fda)) (q (w 0x180401083b5004a 0x10400440158bf6 0x131c06c4015802a 0xd624889910057) (w 0x15bc035802d065d 0x151c4248231083a 0x74c2648241048a 0x1aa42638847069e))) (q (q (w 0xcdc3a5402d850e 0xc942a6859d07da 0x1a2c15184bf0cda 0xd3c01580350cba) (w 0xa1c42386a903a6 0x131c0048491002a 0x560108401004a 0x8b4105803f013d)) (q (w 0x18f449188ce806b 0xec10a83b5006a 0x84012860101c6 0x17ea01ac01500b2) (w 0x9400a8035053e 0x104c04184ae806b 0x97c14684730b52 0x131c01388cf045e)))) (q (q (q (w 0x9e02c803b042a 0x14401fc3b5007d 0x242488601004e 0x5402c8021004a) (w 0x132010c0350492 0xa8c42488d905a6 0x211c34586a9069e 0xd41248021050e)) (q (w 0x5402c82150076 0x9426380090922 0x17ec0608062802b 0x8600a80090922) (w 0x233a013c0bb00c5 0x106264803584be 0x8400a82770c0d 0x9c02180948043))) (q (q (w 0x124020404b8922 0x16401d8045004e 0x12c20080ab0086 0x124400a80250042) (w 0x97c01640218012 0xc9425f8674804f 0x704131865f1276 0xa1c354834f0d16)) (q (w 0xac01384c7108e 0x23340af403b8922 0xbfc07684ad11c6 0xb4131893b102e) (w 0x1aa41a7868b0546 0xb62638847050e 0x1244015803b0802 0x1a4022802c8057))))) (q (q (q (q (w 0x5401088730056 0x9405580090922 0x1a5c13e82ec802b 0x2c00686ad0cd2) (w 0x7d41e58401092e 0x17f405680090162 0x3611689108017 0x200425783970531)) (q (w 0x11242c983070822 0x20fc39f84c7001a 0x21243804021845a 0xd9419983730806) (w 0x843e480f10032 0x20fc2a3800d0602 0x963f6873f045a 0x1c04359842b05c9))) (q (q (w 0xc341bb85811092 0x641b2832f0666 0xc043e480f10272 0x152c2a380210a5a) (w 0x1cfc116883f04be 0x12141eb4021892e 0xa3417e8233069e 0x2740068283125a)) (q (w 0x20fc39f80250042 0x9f4171400d845a 0x1ae4255829d0482 0x134c02084870442) (w 0x124400681f5098e 0x2c00a808d0012 0x1d6c1828090804b 0xae2638919024a)))) (q (q (q (w 0x54264825f004a 0x1c9c07940258016 0x1aca016c373060a 0x14c1c1403b890e) (w 0xb3c496828d07c2 0x15241754041845e 0x168c1f080ff0b0a 0x26404e8919015e)) (q (w 0x10e263802d0126 0x104021802b119d 0x24c04e89190076 0x3401284c7005a) (w 0x2424880150016 0x132401b8022801b 0x8e028804f008e 0x9624382bb0d71))) (q (q (w 0x1324011811f0061 0x343014023804a 0x24c3f68842801b 0x20fc39f80210132) (w 0x862008491045a 0x12ac12088b30e0d 0x121c35c829d12a2 0x97c2788401119e)) (q (w 0x7d401140258992 0x4c01081f5004a 0x54004800d0c02 0x9ba005c5fd0016) (w 0x64197800d8862 0x151c42183010ade 0x1ba43f581c304fe 0x20fc15386c30dc6))))))))) (q (q (q (q (q (q (q (w 0x138447e4013845a 0x183c10784110ef6 0x151446085330aa2 0xaac47e40198a8e) (w 0x22400c40218392 0x22c3f2827f0462 0x3dc0098861101e 0x3f402780470276)) (q (w 0x20b200cc0210262 0x34c000874305de 0x8e299856f01f2 0x96c012c9910c05) (w 0x14118860f0c5a 0x14cc29e80230006 0x542a585470a0e 0x6dc27440038016))) (q (q (w 0x242488019090e 0x4c001800b002a 0x119c00484910032 0xe30080150016) (w 0x16091806711d1 0x37430683fd0281 0x17fc1d183dd12e2 0x2c0048603076a)) (q (w 0x4ec3008241095a 0x640028003050a 0x2424880150016 0x16010816a8007) (w 0x1f431a85750605 0xa94151893b0846 0x26404e88330712 0x203c01081310126)))) (q (q (q (w 0x4342064013800a 0x15d4282856f062a 0x9fc4b680198a8e 0x24c04c809d0026) (w 0x1b02009c0210262 0x11c170853b112a 0x8415480fa8043 0x20cc0de823f0956)) (q (w 0x203c0028013050a 0x1609880930132 0x1414009c3150819 0xa9431a80218aea) (w 0xb740db82a31276 0x642a5402385b2 0x7240db82da8033 0x1802015c27f0032))) (q (q (w 0xc002809d004a 0x2424880150016 0x180401f86028007 0x2c00180270382) (w 0x25a001c0090922 0x1e0c47c84ad03b6 0x16188806d0756 0x212005c1470cf5)) (q (w 0xf22005c00b0ec6 0xc64483876f090a 0x2a012c91d1136 0x114002802500ee) (w 0x43c32540058156 0x9e036894a8017 0x1e8a011c02b0045 0x8fc41b84ad001e))))) (q (q (q (q (w 0xa1419f82dd037a 0x1dc04c889b0046 0x2ac1888045004a 0x3c076876e801f) (w 0xc2488005004e 0x902001c0150012 0x20b440f84ab046e 0x15542d240058542)) (q (w 0x144a002c005001f 0x12011c14d08a2 0x2340928131006a 0x5dc01180f90f4a) (w 0x3a002c0590266 0x1640998023062a 0xb540068728801f 0x1e9418a85a5001e))) (q (q (w 0x3602c81330046 0x169412084ab1059 0x8c0998555001f 0x79a012c05901f2) (w 0x13fc2068381066a 0x163c2cd82a107aa 0x25b416a85470aea 0xd14012886108ce)) (q (w 0x1e9400687090e42 0x4cc0078005019e 0x16407c802302ee 0xa0c02888ce800b) (w 0x4cc0078005050e 0x8c02c80f902ee 0xc00a80090922 0x40c4188210800b)))) (q (q (q (w 0x1f41be82a1021a 0x8bc40984090fca 0x4cc3a780190846 0x2f2006c17700b2) (w 0x10c4271400f8f8e 0x1544108819d0033 0x3c267831505c2 0x16404c80930266)) (q (w 0x156410882a08047 0x10342b8857709f2 0x8bc01182370b86 0x274006812f001e) (w 0x16409980930132 0x152c3ac8020801b 0x26404e80590f8e 0x284301400f8126))) (q (q (w 0x36248800d013a 0x16bc27c85750025 0xa342e184730b52 0x3c117800d0506) (w 0x24c04c809d0922 0x1032006c0590266 0x8fc2bb84a70032 0x66c41b81bf130a)) (q (w 0x53410d85130e22 0x16404c809d001a 0x5341008512801b 0x4cc0068235001e) (w 0x54004800500b2 0xd1416540058006 0xc4438483551312 0x176c00a8003000a)))))) (q (q (q (q (q (w 0xa1431c886e8007 0x26263830a800b 0xac416780c704a5 0x2434120400d845a) (w 0x131c2b183aa801f 0x56053828c8027 0xec402b803d0269 0x15144b481970a52)) (q (w 0x1acc00a85b90ec2 0x660558045072a 0x74c151834f0011 0x2634586e50d52) (w 0x1141ca80150a95 0x4cc29140158156 0x58c03d838300ae 0x54c16782988043))) (q (q (w 0x58c2c080150042 0x2ac022891d0102 0x5618880130622 0x1ba2010c05f0ded) (w 0x42a011c2a70256 0x118c41d402587d2 0xef400140278e4e 0xb630186010057)) (q (w 0xab40c488ef0c2d 0x1af4345863f053a 0xa018c66f0006 0xea437880359286) (w 0xa016c0ab005a 0x23c2fd40378286 0x2201dc037088e 0x2c14380af112e)))) (q (q (q (w 0xea401d82770c86 0x902004c0370852 0xc075823f0152 0xa9c3458762806f) (w 0x21fc28b40098012 0x8fc00b800301d6 0x13ca00bc22d0482 0x9f417182e703ea)) (q (w 0x1a2c00b8917053a 0x2ac0658401098a 0xe6c3b180178006 0x242fe84bb005a) (w 0x2413b85fa8013 0x1792004c0030286 0xc4327403b8d7a 0x24214802d0076))) (q (q (w 0x1cc00d866c8063 0x68423380230972 0x143868703010e 0x183434882a7101e) (w 0xb420081f90062 0x8200dc0090852 0x19942b082f50c52 0x148a010c2a7005a)) (q (w 0x1c40fe83e50212 0x21c338820706f6 0x1b9c38186d90042 0x203c153800510e2) (w 0x6c08b80310c1a 0x1004116800301d6 0x2ac0048429005a 0x2ac004802d003a))))) (q (q (q (q (w 0xb40228016800b 0x180426880050156 0xb400e800900b6 0x41a002c0ab0012) (w 0x24055800504ee 0xb4004801d0c02 0x2a412940058156 0x8b4120800301d6)) (q (w 0x1430340098de6 0x103418b80a28037 0x603f80010052 0x3c000890d006d) (w 0xc07583110ede 0x18ec39f80da8003 0x148a007c6b30caa 0x40408465123a))) (q (q (w 0xa1c00d8847046a 0x141ca87e3001e 0x601684c70736 0x1bdc0be85a10011) (w 0x564005865b054e 0x12ec1cd80050002 0x14ec48e855a8003 0xc4424281630d4a)) (q (w 0x1400b86450d66 0x425d839b005a 0x5644bc800a8003 0x6a000c0050002) (w 0x18043b1800110aa 0x163c788ea8003 0x600086f10155 0xc1dc83bd0149)))) (q (q (q (w 0x1a000c0ab0002 0xac30180030772 0x92004c601000f 0xeac4b580330a4a) (w 0x4425682310d42 0x1f8c15183e1039a 0x1a2c35986a90dca 0x3ac4078395098e)) (q (w 0x2e14380010006 0xc075800d04bd 0xec44b4885c801b 0x13fc0ca824f11c6) (w 0x34473854703aa 0x3341ac893f0d16 0xe6c0048001045a 0x60a006c763006a))) (q (q (w 0x4c0cc85a307c2 0xc07580150032 0x61ca84c70002 0x2ac378800d0bf5) (w 0x2c3014007800e 0x1d8c00480070492 0x2005c0030786 0x1c12484c70fc6)) (q (w 0x12fc30284b70012 0xf0c00586030ec6 0x24743c040018006 0x42ff40039142) (w 0x60558009008a 0x438940078366 0x2e00086fe8013 0x36000801f0bb5))))))) (q (q (q (q (q (q (w 0x18f2007c0010889 0x40f94011808a 0x5600082028027 0x12f200bc0010f55) (w 0x40ad40198002 0x7600080788037 0x8e2010c00103e1 0x414b40238002)) (q (w 0x7e000801e804b 0xd6a014c00100c9 0x41a9402b8002 0xb601285fc8003) (w 0xc631180390c25 0x741f583e302c9 0xd642786628067 0x17fa01bc1110c19))) (q (q (w 0x1c3024039801e 0xf6005860c8077 0x17f42fd803f8d7a 0xe6c00580608083) (w 0x180c02080290072 0x1f742fa40418bfa 0x71c00c868a8087 0x183426383e70ebe)) (q (w 0xda00cc0390016 0x43f885dd0016 0x188a000c01f059a 0x21ac003861b002a) (w 0x2c000839b020a 0x10401c80190fbe 0xd42000c6010c06 0x1c34086531056)))) (q (q (q (w 0x1a4415380048017 0x183425d80010752 0x1ed4457801c800b 0x1a2c359817b0562) (w 0x2c00286bd0822 0x7e438640058002 0xea43488663054e 0x183400284bb0002)) (q (w 0x18343328001093a 0x2002c76b0002 0x1f8c00140159296 0x104434582a30f6a) (w 0xe0038605098e 0xa413b81690cc5 0xe001800f0022 0x18ec42a82770ca9))) (q (q (w 0x5a433340038006 0x19643248029001e 0x1400080150006 0x3a40b040038012) (w 0x1626387e3072a 0x1af400280290bf5 0xe00a80030bfa 0x4001801f0799)) (q (w 0x1f0c3da40038012 0x8dc3f185230512 0x1acc0f187db04b2 0x115c263871b0d16) (w 0x1932008c03b000b 0x67c00540198d7a 0x1c3c340400b8032 0x9dc3d04019800e))))) (q (q (q (q (w 0xea402281070d66 0xa4138401d8922 0xde32c86670c92 0x1d4200ec00b003a) (w 0xa407482a300de 0x45c083868b003a 0x2c00c80370e36 0xea400a84c7001e)) (q (w 0x262a005c0030002 0xc005802f0922 0x842e3400b8002 0x13cc06080430ada) (w 0x1d8c006849109a2 0x4400080030016 0x2c0018001001a 0xc3b1805d0ec6))) (q (q (w 0xac06f836e801b 0x1c268801f059a 0x1c3fb8660801f 0x440cf85fe8023) (w 0x4400280188023 0x2c0068015001e 0x19f2002c0010006 0xd2005c007109e)) (q (w 0x14017800b033e 0x4001800d002a 0x26c35340018c06 0x176c1de86008007) (w 0x14043cb40058002 0xc94392868b0a36 0x1e003882f098e 0x146c15585010a45)))) (q (q (q (w 0x131c192868b05ee 0x1c0148075105e 0xfc01e803b0072 0x1f740168030800f) (w 0x2e00380050002 0x9c34582b10531 0x3620887b5098e 0xca007c9910001)) (q (w 0x146c15b8501001a 0x3c01d868b05ee 0x2005c0070016 0x36005800701a2) (w 0x32432084110035 0x1e00385fc8023 0x17d43fd800300a1 0x1634008838100aa))) (q (q (w 0x1404114855b0a66 0x9417b851b0026 0x3441780010802 0x3c003803b000a) (w 0x22cc00b85fa8007 0x14042c287d70f6e 0xc17b851b101a 0x3c006882f000e)) (q (w 0xec00280010802 0x630486010016 0x4001c0450071 0x3a000c0090c16) (w 0xf401d80010046 0x2430580030c02 0x0 0x0)))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h28 h36 h44 h47 h52 h58 h59 h63 h64 h78 h92 h108 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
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
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2696052 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1193,Z2435,(R (R Z3951 u14 14) u78 78)⟩,⟨(R u1 Z411 1),Z1504,(R u63 Z2814 63),Z4145⟩,⟨(R Z612 u92 92),Z1732,Z3322,(R Z612 u92 92)⟩,⟨(R Z959 u17 17),Z2035,Z3661,(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z64 65),Z1223,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3978⟩,⟨(R Z480 u14 14),Z1556,Z2901,(R Z480 u14 14)⟩,⟨Z782,(R (R Z1813 u97 97) u100 100),Z3427,Z782⟩,⟨Z1027,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3765,Z1027⟩⟩,⟨⟨Z141,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2644 u113 113) u123 123),Z4056⟩,⟨Z522,Z1582,(R u122 (R u121 Z2981 121) 122),Z522⟩,⟨Z812,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3506,Z812⟩,⟨(R u21 Z1080 21),(R u108 Z2261 108),Z3866,(R u21 Z1080 21)⟩⟩,⟨⟨Z181,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2769,Z4116⟩,⟨Z550,Z1640,(R u63 Z3226 63),Z550⟩,⟨Z920,(R u37 Z1971 37),Z3601,Z920⟩,⟨(R u21 Z1143 21),Z2332,Z3923,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1200,(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),(R (R Z3957 u14 14) u78 78)⟩,⟨(R u1 Z421 1),Z1515,(R Z2829 u53 53),(R u1 Z421 1)⟩,⟨Z663,Z1765,Z3327,Z663⟩,⟨Z971,Z2057,Z3668,Z971⟩⟩,⟨⟨(R u1 Z90 1),Z1228,Z2594,Z4025⟩,⟨Z501,Z1561,(R u57 Z2926 57),Z501⟩,⟨Z786,(R u36 Z1825 36),Z3470,Z786⟩,⟨(R Z1040 u92 92),Z2170,Z3810,(R Z1040 u92 92)⟩⟩,⟨⟨(R u36 Z151 36),Z1341,Z2678,Z4062⟩,⟨Z530,Z1591,(R u57 Z3111 57),Z530⟩,⟨Z823,(R u37 Z1908 37),Z3522,Z823⟩,⟨(R u85 Z1106 85),(R u108 (R Z2270 u100 100) 108),Z3897,(R u85 Z1106 85)⟩⟩,⟨⟨(R Z193 u100 100),(R u21 Z1455 21),(R Z2777 u53 53),Z4122⟩,⟨Z558,Z1656,(R (R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64) u191 191),Z558⟩,⟨Z924,Z2011,Z3609,Z924⟩,⟨(R u85 Z1159 85),Z2343,Z3930,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1206,(R u57 Z2490 57),Z3965⟩,⟨Z459,(R Z1525 u14 14),Z2859,Z459⟩,⟨Z727,(R u36 Z1773 36),Z3372,Z727⟩,⟨Z990,(R u57 Z2074 57),Z3697,Z990⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1245 57),Z2613,Z4035⟩,⟨Z513,(R u63 Z1566 63),(R u122 (R u121 Z2973 121) 122),Z513⟩,⟨Z796,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3489,Z796⟩,⟨(R u21 Z1050 21),(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3817,(R u21 Z1050 21)⟩⟩,⟨⟨(R u36 Z157 36),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2694 u100 100),Z4070⟩,⟨Z534,Z1609,Z3158,Z534⟩,⟨Z897,(R u37 Z1914 37),Z3546,Z897⟩,⟨Z1128,Z2276,Z3907,Z1128⟩⟩,⟨⟨Z334,(R u21 Z1462 21),Z2793,Z4129⟩,⟨Z570,(R u36 Z1723 36),Z3310,Z570⟩,⟨Z941,Z2020,Z3632,Z941⟩,⟨(R u85 Z1170 85),(R Z2354 u14 14),Z3937,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1217,Z2548,Z3972⟩,⟨Z473,Z1539,(R (R (R Z2880 u52 52) u64 64) u184 184),Z473⟩,⟨Z762,Z1785,Z3415,Z762⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z2086 u33 33),Z3746,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z118 65),Z1288,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4048⟩,⟨Z518,(R u63 Z1572 63),(R u122 (R u121 Z2977 121) 122),Z518⟩,⟨(R Z801 u14 14),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3498,(R Z801 u14 14)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u108 Z2253 108),Z3823,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u36 Z161 36),Z1384,Z2765,Z4076⟩,⟨Z545,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z3180 u58 58) u64 64) u190 190),Z545⟩,⟨Z903,Z1958,Z3551,Z903⟩,⟨(R u21 Z1133 21),(R (R Z2299 u47 47) u173 173),Z3916,(R u21 Z1133 21)⟩⟩,⟨⟨(R Z377 u136 136),(R u85 Z1487 85),(R Z2802 u117 117),Z4137⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u36 Z1727 36),Z3317,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z946,Z2025,Z3642,Z946⟩,⟨Z1188,Z2409,(R (R Z3944 u14 14) u78 78),Z1188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1195,Z2450,(R (R Z3952 u14 14) u78 78)⟩,⟨(R u1 Z415 1),Z1507,(R u63 Z2815 63),Z4146⟩,⟨(R (R Z642 u5 5) u14 14),(R Z1737 u33 33),Z3323,(R (R Z642 u5 5) u14 14)⟩,⟨(R Z962 u17 17),Z2045,Z3663,(R Z962 u17 17)⟩⟩,⟨⟨(R u65 Z67 65),Z1225,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3979⟩,⟨(R Z481 u14 14),(R u63 Z1557 63),(R u57 Z2923 57),(R Z481 u14 14)⟩,⟨Z783,(R (R Z1814 u97 97) u100 100),Z3428,Z783⟩,⟨(R Z1036 u92 92),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3769,(R Z1036 u92 92)⟩⟩,⟨⟨(R u36 Z148 36),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2646 u113 113) u123 123),Z4057⟩,⟨Z524,Z1584,(R u122 (R u121 Z2982 121) 122),Z524⟩,⟨Z813,Z1905,Z3517,Z813⟩,⟨(R u21 Z1081 21),(R u108 Z2262 108),Z3868,(R u21 Z1081 21)⟩⟩,⟨⟨Z184,(R (R Z1393 u89 89) u123 123),Z2770,Z4117⟩,⟨Z554,(R Z1653 u92 92),(R (R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64) u191 191),Z554⟩,⟨Z921,(R u37 Z1974 37),Z3603,Z921⟩,⟨(R u21 Z1144 21),Z2335,Z3924,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1201,(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z3958 u14 14) u78 78)⟩,⟨(R Z429 u137 137),Z1518,Z2838,(R Z429 u137 137)⟩,⟨(R (R Z665 u69 69) u78 78),(R u36 Z1770 36),Z3328,(R (R Z665 u69 69) u78 78)⟩,⟨Z980,(R Z2060 u100 100),Z3670,Z980⟩⟩,⟨⟨(R u1 Z91 1),Z1231,Z2606,Z4026⟩,⟨(R Z508 u78 78),(R u63 Z1562 63),(R u57 Z2927 57),(R Z508 u78 78)⟩,⟨Z787,(R u36 Z1831 36),Z3471,Z787⟩,⟨(R Z1041 u92 92),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3811,(R Z1041 u92 92)⟩⟩,⟨⟨(R u36 Z154 36),Z1353,Z2680,Z4063⟩,⟨Z531,Z1596,(R u57 Z3112 57),Z531⟩,⟨Z883,(R u37 Z1910 37),Z3524,Z883⟩,⟨(R u85 Z1109 85),(R u108 Z2272 108),Z3900,(R u85 Z1109 85)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u21 Z1456 21),(R Z2778 u53 53),Z4124⟩,⟨Z565,(R Z1657 u92 92),Z3304,Z565⟩,⟨Z925,(R u36 Z2016 36),Z3610,Z925⟩,⟨(R u85 Z1166 85),Z2346,Z3931,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1213,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3966⟩,⟨Z462,Z1527,Z2862,Z462⟩,⟨Z730,(R u36 Z1774 36),Z3376,Z730⟩,⟨Z992,(R u57 Z2076 57),Z3701,Z992⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1248 57),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4041⟩,⟨Z515,(R u63 Z1569 63),(R u122 (R u121 Z2974 121) 122),Z515⟩,⟨Z797,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3491,Z797⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2222 u105 105) u123 123),Z3818,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z158,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2698 u100 100),Z4071⟩,⟨Z538,Z1614,Z3166,Z538⟩,⟨Z898,(R u101 Z1934 101),Z3547,Z898⟩,⟨Z1129,(R u37 Z2281 37),Z3908,Z1129⟩⟩,⟨⟨(R Z349 u69 69),(R u21 Z1464 21),Z2794,Z4131⟩,⟨Z576,(R u36 Z1724 36),(R Z3311 u127 127),Z576⟩,⟨Z943,(R u36 Z2022 36),Z3635,Z943⟩,⟨Z1180,Z2358,Z3938,Z1180⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1219,Z2551,Z3973⟩,⟨Z474,Z1541,(R (R (R Z2881 u52 52) u64 64) u184 184),Z474⟩,⟨Z764,(R Z1791 u33 33),Z3417,Z764⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2117,Z3747,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z126 65),Z1296,(R (R Z2641 u113 113) u123 123),Z4050⟩,⟨Z519,(R u63 Z1573 63),(R u122 (R u121 Z2978 121) 122),Z519⟩,⟨Z808,(R u101 Z1889 101),Z3500,Z808⟩,⟨Z1076,(R u108 Z2255 108),Z3824,Z1076⟩⟩,⟨⟨Z162,(R (R Z1388 u89 89) u92 92),Z2766,Z4077⟩,⟨Z546,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z3181 u58 58) u64 64) u190 190),Z546⟩,⟨(R Z904 u17 17),(R u37 Z1959 37),Z3557,(R Z904 u17 17)⟩,⟨(R u21 Z1140 21),(R (R Z2325 u105 105) u125 125),(R (R Z3918 u14 14) u78 78),(R u21 Z1140 21)⟩⟩,⟨⟨Z400,(R (R Z1496 u89 89) u125 125),Z2806,Z4139⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u36 Z1728 36),Z3318,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z954,(R u36 Z2028 36),Z3644,Z954⟩,⟨Z1189,Z2413,(R (R Z3945 u14 14) u78 78),Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1196,(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),(R (R Z3953 u14 14) u78 78)⟩,⟨(R u1 Z417 1),Z1511,(R u63 Z2823 63),Z4152⟩,⟨Z657,(R (R Z1759 u97 97) u100 100),Z3325,Z657⟩,⟨Z967,Z2046,Z3665,Z967⟩⟩,⟨⟨(R u65 Z68 65),Z1226,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4017⟩,⟨(R Z484 u14 14),Z1558,(R u57 Z2924 57),(R Z484 u14 14)⟩,⟨Z784,(R u36 Z1819 36),Z3430,Z784⟩,⟨(R Z1037 u92 92),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3773,(R Z1037 u92 92)⟩⟩,⟨⟨Z149,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2675,Z4058⟩,⟨Z525,Z1585,Z3052,Z525⟩,⟨Z820,(R u37 Z1906 37),Z3519,Z820⟩,⟨(R u21 Z1083 21),(R u108 Z2265 108),Z3895,(R u21 Z1083 21)⟩⟩,⟨⟨(R Z190 u100 100),(R u21 Z1449 21),Z2771,Z4120⟩,⟨Z555,(R Z1654 u92 92),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z555⟩,⟨Z922,(R (R Z1983 u47 47) u167 167),Z3604,Z922⟩,⟨(R Z1154 u151 151),Z2340,Z3925,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1203,(R u108 Z2474 108),(R (R Z3959 u14 14) u78 78)⟩,⟨(R u65 Z443 65),(R Z1521 u14 14),Z2851,(R u65 Z443 65)⟩,⟨(R (R Z666 u69 69) u78 78),(R u36 Z1771 36),Z3351,(R (R Z666 u69 69) u78 78)⟩,⟨Z982,(R u57 Z2067 57),Z3690,Z982⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1239 57),Z2607,Z4032⟩,⟨(R Z511 u78 78),(R u63 Z1563 63),(R u57 Z2928 57),(R Z511 u78 78)⟩,⟨Z794,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3473,Z794⟩,⟨(R u21 Z1044 21),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3813,(R u21 Z1044 21)⟩⟩,⟨⟨Z155,Z1355,Z2682,Z4068⟩,⟨Z532,Z1606,(R u63 (R u57 Z3117 57) 63),Z532⟩,⟨Z894,(R u37 Z1911 37),Z3525,Z894⟩,⟨(R u85 Z1111 85),(R u108 (R Z2274 u100 100) 108),Z3902,(R u85 Z1111 85)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R u21 Z1458 21),Z2790,Z4125⟩,⟨Z566,(R Z1658 u92 92),Z3305,Z566⟩,⟨(R Z931 u81 81),(R u36 Z2017 36),Z3611,(R Z931 u81 81)⟩,⟨(R u85 Z1167 85),(R Z2351 u14 14),Z3932,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1215,Z2541,Z3970⟩,⟨Z463,Z1530,Z2863,Z463⟩,⟨Z736,(R u36 Z1775 36),Z3385,Z736⟩,⟨Z995,(R u57 Z2080 57),Z3703,Z995⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1251 57),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4042⟩,⟨Z516,Z1570,(R u122 (R u121 Z2975 121) 122),Z516⟩,⟨(R Z798 u14 14),(R u37 Z1873 37),Z3495,(R Z798 u14 14)⟩,⟨(R u85 Z1060 85),(R u108 Z2250 108),Z3820,(R u85 Z1060 85)⟩⟩,⟨⟨(R u36 Z159 36),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2753,Z4072⟩,⟨Z541,Z1620,Z3178,Z541⟩,⟨Z899,(R u101 Z1938 101),Z3548,Z899⟩,⟨(R u21 Z1130 21),(R u37 Z2284 37),Z3909,(R u21 Z1130 21)⟩⟩,⟨⟨(R Z375 u136 136),(R Z1470 u157 157),Z2796,Z4133⟩,⟨(R (R Z587 u44 44) u140 140),(R u36 Z1725 36),(R Z3312 u127 127),(R (R Z587 u44 44) u140 140)⟩,⟨Z944,(R u36 Z2023 36),Z3639,Z944⟩,⟨Z1182,Z2367,(R (R Z3940 u14 14) u78 78),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1221,Z2560,Z3974⟩,⟨Z475,Z1553,(R (R (R Z2884 u52 52) u64 64) u184 184),Z475⟩,⟨Z775,Z1808,Z3420,Z775⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2124,Z3749,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z129 65),Z1305,(R (R Z2642 u113 113) u123 123),Z4054⟩,⟨Z520,Z1574,(R u122 (R u121 Z2979 121) 122),Z520⟩,⟨Z809,(R u101 Z1891 101),Z3501,Z809⟩,⟨(R u21 Z1077 21),(R u108 Z2256 108),Z3825,(R u21 Z1077 21)⟩⟩,⟨⟨Z175,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2767,Z4114⟩,⟨Z547,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z3184 u58 58) u64 64) u190 190),Z547⟩,⟨(R Z906 u17 17),(R u37 Z1961 37),Z3560,(R Z906 u17 17)⟩,⟨(R u21 Z1141 21),Z2329,Z3919,(R u21 Z1141 21)⟩⟩,⟨⟨Z404,Z1500,(R u63 Z2811 63),Z4141⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1729,Z3319,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z956,(R u36 Z2029 36),Z3645,Z956⟩,⟨Z1190,Z2415,(R (R Z3946 u14 14) u78 78),Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1197,(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),(R (R Z3954 u14 14) u78 78)⟩,⟨(R u1 Z420 1),Z1513,(R u63 Z2824 63),Z4163⟩,⟨Z660,(R (R Z1760 u97 97) u100 100),Z3326,Z660⟩,⟨Z970,Z2052,Z3666,Z970⟩⟩,⟨⟨Z87,Z1227,(R Z2590 u113 113),Z4024⟩,⟨Z488,(R u63 Z1560 63),(R u57 Z2925 57),Z488⟩,⟨Z785,(R u36 Z1822 36),Z3449,Z785⟩,⟨Z1038,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3774,Z1038⟩⟩,⟨⟨(R u36 Z150 36),(R (R Z1335 u89 89) u92 92),Z2677,Z4061⟩,⟨Z528,Z1587,(R u63 (R u57 Z3106 57) 63),Z528⟩,⟨Z822,(R u37 Z1907 37),Z3521,Z822⟩,⟨(R u21 Z1085 21),(R u108 Z2268 108),(R (R Z3896 u14 14) u78 78),(R u21 Z1085 21)⟩⟩,⟨⟨(R Z192 u100 100),(R u21 Z1452 21),(R Z2776 u53 53),Z4121⟩,⟨Z557,(R Z1655 u92 92),(R (R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64) u191 191),Z557⟩,⟨Z923,(R u101 Z1996 101),Z3608,Z923⟩,⟨(R u85 Z1156 85),Z2341,Z3929,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1205,Z2485,Z3964⟩,⟨(R (R Z455 u89 89) u105 105),(R Z1524 u14 14),(R (R Z2856 u117 117) u127 127),(R (R Z455 u89 89) u105 105)⟩,⟨(R (R Z668 u69 69) u78 78),(R u36 Z1772 36),Z3352,(R (R Z668 u69 69) u78 78)⟩,⟨Z989,(R u57 Z2070 57),Z3694,Z989⟩⟩,⟨⟨(R u1 Z99 1),(R u57 Z1242 57),Z2610,Z4034⟩,⟨Z512,Z1565,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z512⟩,⟨Z795,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3488,Z795⟩,⟨(R u21 Z1046 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3816,(R u21 Z1046 21)⟩⟩,⟨⟨(R u36 Z156 36),Z1358,Z2686,Z4069⟩,⟨Z533,Z1608,(R u63 (R u57 Z3118 57) 63),Z533⟩,⟨Z896,(R u37 Z1913 37),Z3545,Z896⟩,⟨(R u85 Z1112 85),(R u108 (R Z2275 u100 100) 108),Z3903,(R u85 Z1112 85)⟩⟩,⟨⟨(R Z326 u5 5),(R u21 Z1461 21),Z2792,Z4126⟩,⟨Z567,Z1712,Z3306,Z567⟩,⟨Z936,Z2019,Z3613,Z936⟩,⟨(R u85 Z1169 85),(R Z2353 u14 14),Z3936,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1216,Z2547,Z3971⟩,⟨Z469,Z1537,Z2869,Z469⟩,⟨Z751,Z1782,Z3412,Z751⟩,⟨Z1001,(R u57 Z2083 57),Z3742,Z1001⟩⟩,⟨⟨(R u65 Z117 65),(R Z1256 u17 17),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4046⟩,⟨Z517,(R u63 Z1571 63),(R u122 (R u121 Z2976 121) 122),Z517⟩,⟨(R Z800 u14 14),(R u37 Z1879 37),Z3496,(R Z800 u14 14)⟩,⟨(R u85 Z1062 85),(R u108 Z2252 108),Z3821,(R u85 Z1062 85)⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2764,Z4075⟩,⟨Z544,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z3179 u58 58) u64 64) u190 190),Z544⟩,⟨Z901,(R u101 Z1941 101),Z3550,Z901⟩,⟨(R u21 Z1131 21),(R u37 Z2285 37),Z3910,(R u21 Z1131 21)⟩⟩,⟨⟨(R Z376 u136 136),(R u85 Z1481 85),Z2797,Z4134⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u36 Z1726 36),(R Z3315 u127 127),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z945,(R u36 Z2024 36),Z3641,Z945⟩,⟨Z1187,Z2369,(R (R Z3943 u14 14) u78 78),Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1222,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3977⟩,⟨Z479,Z1554,(R (R (R Z2885 u52 52) u64 64) u184 184),Z479⟩,⟨Z777,Z1811,Z3424,Z777⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2135,Z3756,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2643 u113 113),Z4055⟩,⟨Z521,Z1580,(R u122 (R u121 Z2980 121) 122),Z521⟩,⟨Z811,(R u101 Z1895 101),Z3505,Z811⟩,⟨(R u21 Z1078 21),(R u108 Z2259 108),Z3854,(R u21 Z1078 21)⟩⟩,⟨⟨Z179,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2768,Z4115⟩,⟨Z548,Z1635,(R Z3208 u125 125),Z548⟩,⟨(R Z908 u17 17),(R u37 Z1970 37),Z3598,(R Z908 u17 17)⟩,⟨(R u21 Z1142 21),Z2330,Z3922,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z408 1),Z1501,Z2812,Z4144⟩,⟨(R u108 Z606 108),Z1730,Z3321,(R u108 Z606 108)⟩,⟨(R Z957 u17 17),(R u36 Z2030 36),Z3649,(R Z957 u17 17)⟩,⟨Z1191,Z2421,(R (R Z3950 u14 14) u78 78),Z1191⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
