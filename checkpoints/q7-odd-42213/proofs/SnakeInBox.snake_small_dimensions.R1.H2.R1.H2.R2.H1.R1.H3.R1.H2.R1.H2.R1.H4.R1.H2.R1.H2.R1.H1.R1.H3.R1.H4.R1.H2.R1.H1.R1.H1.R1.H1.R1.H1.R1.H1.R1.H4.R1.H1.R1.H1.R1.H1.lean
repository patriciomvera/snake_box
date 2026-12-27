import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2693899 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131955623329876) (lf 57349) (lf 57349)) (lf 12819243183) (lf 1531274456545656852) (lf 1153060609606910140)) (node (lf 110512261243017) (lf 4228341811) (lf 1843297) (lf 3195179)) (node (lf 47830433718279) (lf 56630151028807) (lf 128108608430249) (lf 3342685)) (node (lf 125905692598437) (lf 7449747535) (lf 1657386792527724592) (lf 3441023))) (node (node (node (lf 10000375941) (lf 136354877866086) (lf 10000375941) (lf 10000375941)) (lf 11879702673) (lf 999917328870719638) (lf 17249018097)) (node (lf 6493974569610265067656) (lf 16980091061) (lf 1153045214430625952) (lf 3277117)) (node (lf 101715631349909) (lf 127008023109831) (lf 1941613) (lf 3457381)) (node (lf 127004935774343) (lf 53331750412361) (lf 811091) (lf 98966247473176))) (node (node (lf 10134560903) (lf 12550824083) (lf 68725987057755) (lf 3514795)) (node (lf 7748434236364146507923) (lf 17248493745) (lf 128108474179749) (lf 3424585)) (node (lf 990895282853200012) (lf 128107132035209) (lf 139104396091565) (lf 3285391)) (node (lf 8560118009301034107016) (lf 132505178595529) (lf 16712130775) (lf 126455112319016))) (node (node (lf 22541666230281) (lf 846776247694688404) (lf 139103322218709) (lf 3178789)) (node (lf 117110136283283) (lf 55531042021381) (lf 127008828350631) (lf 3391829)) (node (lf 15100813457) (lf 5436448837) (lf 132507192058063) (lf 3449251)) (node (lf 11879686309) (lf 6107603027) (lf 1024123) (lf 1884262)))) (node (node (node (node (lf 1204359) (lf 126458199326806) (lf 1204359) (lf 1204359)) (lf 12819226767) (lf 117112082825364) (lf 25636585582)) (node (lf 95117487743109) (lf 16845856923) (lf 1585320401323032608) (lf 3522861)) (node (lf 118207768879239) (lf 56629748359175) (lf 136904835899593) (lf 3440993)) (node (lf 125906229436549) (lf 12322920481182758518798) (lf 141303419347121) (lf 83572547584016))) (node (node (lf 13221666949) (lf 11879686289) (lf 1794139) (lf 3162371)) (node (lf 1204243) (lf 12685058221) (lf 15504023779) (lf 3547567)) (node (lf 828746454143238280) (lf 1035945575865442438) (lf 68727060930637) (lf 3408231)) (node (lf 26940786663461) (lf 53331750395977) (lf 2056439) (lf 123155503644696))) (node (node (lf 11208417415) (lf 29140480991253) (lf 68725987057741) (lf 3326221)) (node (lf 46732801122323) (lf 1153025970829459632) (lf 1044961022799544484) (lf 3195211)) (node (lf 4228079639) (lf 1044945627757707400) (lf 1080994217999302828) (lf 3408241)) (node (lf 163831125229612) (lf 123709085556937) (lf 3080313) (lf 109963242962996))) (node (node (lf 92918464454791) (lf 16711622837) (lf 16980386013) (lf 3162407)) (node (lf 99516071190661) (lf 117111747322053) (lf 9076843046387410583718) (lf 3539285)) (node (lf 15100813457) (lf 7315497029) (lf 131957436235982) (lf 3187075)) (node (lf 11611185293) (lf 12470404365078758055954) (lf 1007675) (lf 116561655005256)))) (node (node (node (node (lf 4630585349) (lf 126458870415456) (lf 4630585349) (lf 4630585349)) (lf 62125695688745) (lf 47834326425623) (lf 210014909087806)) (node (lf 1171471) (lf 1423171021246464044) (lf 123710025212065) (lf 3309875)) (node (lf 18143619768341) (lf 12027736546106405347334) (lf 136905372803241) (lf 3539297)) (node (lf 1026919682631049348) (lf 14027448463) (lf 9445818464107210014896) (lf 109960827043856))) (node (node (lf 1543577607) (lf 132503030800529) (lf 14967087323) (lf 3252619)) (node (lf 3422740499) (lf 1564735) (lf 55531981545509) (lf 3293509)) (node (lf 12550627475) (lf 44535120437257) (lf 68726792429613) (lf 3178861)) (node (lf 1333091880732508196) (lf 62128917192777) (lf 2056419) (lf 136349643374616))) (node (node (lf 13745036271623) (lf 1387137825643986964) (lf 12839492372788973043788) (lf 3375385)) (node (lf 46732801122309) (lf 1153024871049330848) (lf 61029808365639) (lf 3342667)) (node (lf 2214797329) (lf 745549) (lf 7584211047) (lf 3539313)) (node (lf 12483674284) (lf 123709085556881) (lf 3080313) (lf 131953475846196))) (node (node (lf 110512261111943) (lf 12416524441) (lf 16980353229) (lf 3326247)) (node (lf 14295408773) (lf 125907571875973) (lf 136904835916005) (lf 3473751)) (node (lf 29139809902597) (lf 15906513101) (lf 1974385) (lf 3416479)) (node (lf 1433647) (lf 14698602707) (lf 2072701) (lf 126457259802696)))) (node (node (node (node (lf 9463472261) (lf 131956697071716) (lf 9463472261) (lf 9463472261)) (lf 11215841098488869093392) (lf 188022327394326) (lf 141304224686305)) (node (lf 113261375774854) (lf 1548475) (lf 1013431976714698912) (lf 3506485)) (node (lf 1261025489527685140) (lf 113812943986823) (lf 8855486620552901755048) (lf 3342691)) (node (lf 1324083581899038726) (lf 16040845519) (lf 9445818463007429755056) (lf 125353990062096))) (node (node (lf 2617434119) (lf 3557187603) (lf 16846119067) (lf 3350935)) (node (lf 12013707411) (lf 17248542909) (lf 1603336999258325028) (lf 3293511)) (node (lf 12684796045) (lf 1477224663142154248) (lf 139104396091621) (lf 3342701)) (node (lf 128104447385737) (lf 101553310987325458780586000) (lf 1859763) (lf 109962437656616))) (node (node (lf 40133315338245) (lf 103915996881045) (lf 139103053766869) (lf 3490073)) (node (lf 99516071190675) (lf 55531042054213) (lf 1612349146651181094) (lf 3293521)) (node (lf 10805780625) (lf 1794253) (lf 7584210991) (lf 3252619)) (node (lf 4094009381) (lf 132506252353681) (lf 140754200477880) (lf 1736788))) (node (node (lf 110512261111941) (lf 1116994424494424216) (lf 123160269373654) (lf 3457321)) (node (lf 1677910035) (lf 1026932878649892996) (lf 132506789404873) (lf 3178845)) (node (lf 55528894275589) (lf 15906611405) (lf 62129722499121) (lf 3539325)) (node (lf 4228243495) (lf 51132995510293) (lf 1711436586065690684) (lf 117661971955796))))) (node (node (node (node (node (lf 141838207991812) (lf 136353669906516) (lf 141838207991812) (lf 141838207991812)) (lf 16040468655) (lf 117112149942421) (lf 1153060609606779068)) (node (lf 1207006482650996740) (lf 4228341787) (lf 53332555735073) (lf 3244331)) (node (lf 5838659603) (lf 43435608825863) (lf 136905372803301) (lf 3318163)) (node (lf 99517145063557) (lf 7449731143) (lf 132507192107241) (lf 3473791))) (node (node (node (lf 11074117765) (lf 138553901154406) (lf 11074117765) (lf 11074117765)) (lf 16174686383) (lf 1108007568553951382) (lf 17249018081)) (node (lf 7674638256168252850316) (lf 1548461) (lf 1859683) (lf 3309885)) (node (lf 6789122479188201341064) (lf 127008023044231) (lf 68727060930661) (lf 3506533)) (node (lf 95668787273862) (lf 62127843434569) (lf 811059) (lf 1245208))) (node (node (lf 11208302727) (lf 102266662445202) (lf 68725718605909) (lf 3547567)) (node (lf 1220629) (lf 17248493729) (lf 130307497435301) (lf 3457353)) (node (lf 990895282853150860) (lf 1044949476249747652) (lf 139104127590605) (lf 3309935)) (node (lf 385069) (lf 114912858284177) (lf 16577781975) (lf 131952670539816))) (node (node (lf 40133852274697) (lf 846777897163456660) (lf 15101305045) (lf 3227941)) (node (lf 10268876933) (lf 11953868503918762827780) (lf 9076870068535266394310) (lf 3424597)) (node (lf 1843361) (lf 6241787981) (lf 132507192058031) (lf 3473785)) (node (lf 12685025453) (lf 5704933395) (lf 8389615707) (lf 1966192)))) (node (node (node (node (lf 9798992004) (lf 131955757547606) (lf 9798992004) (lf 9798992004)) (lf 16040583343) (lf 990909030104334484) (lf 210014909087806)) (node (lf 11611021453) (lf 1548349) (lf 193520556703776) (lf 3178801)) (node (lf 83573018345606) (lf 56630687948871) (lf 136904835899561) (lf 3473761)) (node (lf 810742502202318980) (lf 14027448519) (lf 141303419314385) (lf 92368640737296))) (node (node (lf 13221798021) (lf 16174686381) (lf 6241869907) (lf 3187075)) (node (lf 1543675923) (lf 139100905971885) (lf 15436906723) (lf 3178821)) (node (lf 828750302635278472) (lf 1646665) (lf 68727060930605) (lf 3424615)) (node (lf 22542605918217) (lf 62127843418185) (lf 2023651) (lf 125354526933016))) (node (node (lf 13355901063) (lf 33538661720085) (lf 68725718556749) (lf 3522833)) (node (lf 29138736029701) (lf 1153025970829459616) (lf 1062975421309026468) (lf 3244363)) (node (lf 1288063580436119566) (lf 1044949476249747592) (lf 1135039063399170220) (lf 3441009)) (node (lf 1433773) (lf 132505178579145) (lf 3080313) (lf 123157382692916))) (node (node (lf 110510650499207) (lf 101716973658265) (lf 139103053717709) (lf 3211559)) (node (lf 117108257235077) (lf 125907840344261) (lf 9076870068535266164902) (lf 3359063)) (node (lf 1351717) (lf 7315628109) (lf 131957436235950) (lf 3219847)) (node (lf 15906218149) (lf 14430150867) (lf 16980599003) (lf 117661166649416)))) (node (node (node (node (lf 2483200005) (lf 131956428636256) (lf 2483200005) (lf 2483200005)) (lf 26941055115281) (lf 188022327492678) (lf 141304224751857)) (node (lf 113809185431687) (lf 1423205656064114740) (lf 141302345490641) (lf 3375413)) (node (lf 13745439023113) (lf 12027736550504854511622) (lf 132506789159081) (lf 3162467)) (node (lf 1368103) (lf 14966972615) (lf 8892402629997261095088) (lf 116557896908816))) (node (node (lf 2617319431) (lf 16174686353) (lf 14832853147) (lf 3260675)) (node (lf 5570224147) (lf 516155) (lf 59930162274341) (lf 3342661)) (node (lf 119859250946194) (lf 1477224663142154308) (lf 13429734148748914294828) (lf 3195245)) (node (lf 1333088032240467976) (lf 53331750363153) (lf 2056403) (lf 138548666662936))) (node (node (lf 22541666164743) (lf 11363464594523139899412) (lf 123709890978005) (lf 3408153)) (node (lf 10182836929063844724740) (lf 1613893) (lf 56631493189671) (lf 3359055)) (node (lf 6509830169) (lf 745551) (lf 62129856897103) (lf 3359091)) (node (lf 3288703013) (lf 132506252353737) (lf 3080313) (lf 136351522422836))) (node (node (lf 84122371432581) (lf 16711622825) (lf 9298167940976811344076) (lf 3375401)) (node (lf 14295670933) (lf 125908377247941) (lf 128108608659657) (lf 3490135)) (node (lf 55528894308389) (lf 14832738501) (lf 62129856946257) (lf 3441021)) (node (lf 3288719399) (lf 14430134419) (lf 68727732019293) (lf 131954818023496)))) (node (node (node (node (lf 10000343173) (lf 136354743648356) (lf 10000343173) (lf 10000343173)) (lf 11216124826914795126800) (lf 1540278906820018198) (lf 17249050865)) (node (lf 44533509398537) (lf 12685107381) (lf 1153045214564941984) (lf 3522869)) (node (lf 1261021641035644936) (lf 127008023060679) (lf 9150634525732254580904) (lf 3375461)) (node (lf 1324114368627269638) (lf 16040714383) (lf 1007715) (lf 131951059927056))) (node (node (lf 4764917767) (lf 1378133375302656018) (lf 9224371956933029675162) (lf 3416479)) (node (lf 10403111059) (lf 12685090977) (lf 1603340847750348836) (lf 3342663)) (node (lf 846764701211852940) (lf 1477224663142137864) (lf 132507057823949) (lf 3162479)) (node (lf 8560118009301034123428) (lf 101553901283135817486237712) (lf 1728691) (lf 117659019165736))) (node (node (lf 22541666164741) (lf 846777897163571364) (lf 14832853205) (lf 3522841)) (node (lf 117108257235091) (lf 46734143692805) (lf 1612345298024710182) (lf 3162451)) (node (lf 1319065) (lf 1794255) (lf 7449927759) (lf 3375481)) (node (lf 7315234853) (lf 8855446076609906966728) (lf 136905708339384) (lf 1753174))) (node (node (lf 92919001391241) (lf 1531963) (lf 123160269373646) (lf 3506473)) (node (lf 47830433718291) (lf 1026937276964839556) (lf 132506789404841) (lf 3244381)) (node (lf 10773348923201055662084) (lf 15906480269) (lf 1657386792662171728) (lf 3359103)) (node (lf 7449468967) (lf 1531274456545771588) (lf 1711436586065559612) (lf 123159530176596))))) (node (node (node (node (node (lf 1106053) (lf 138552693194836) (lf 1106053) (lf 1106053)) (lf 12819226791) (lf 120960574963908) (lf 1139548160517701820)) (node (lf 1207006484530044932) (lf 8254906427) (lf 193520556802128) (lf 3309867)) (node (lf 5838659591) (lf 56630687899719) (lf 132506789388489) (lf 3375457)) (node (lf 125906229469349) (lf 5302181903) (lf 141303419363561) (lf 3506559))) (node (node (node (lf 13221601413) (lf 136355548954736) (lf 13221601413) (lf 13221601413)) (lf 11879686313) (lf 1108003719927611542) (lf 17248952545)) (node (lf 7674638256168252850312) (lf 16980091053) (lf 6913040483) (lf 3326269)) (node (lf 720660063086346376) (lf 963883583378350214) (lf 62129722662989) (lf 3539301)) (node (lf 126455515504774) (lf 62128917192783) (lf 679987) (lf 109961363914776))) (node (node (lf 13355786375) (lf 1482805) (lf 53332555767885) (lf 3383707)) (node (lf 29138736029715) (lf 17248428193) (lf 1062977070778040516) (lf 3490121)) (node (lf 4228128795) (lf 936859236700815496) (lf 139104127590573) (lf 3342703)) (node (lf 483373) (lf 132506252353743) (lf 136356019618006) (lf 136350717116456))) (node (node (lf 40134926016521) (lf 12416622761) (lf 139103322218701) (lf 3309861)) (node (lf 12147957909) (lf 11953940561512800755716) (lf 9076870068535266394278) (lf 3473749)) (node (lf 10805780625) (lf 7315529805) (lf 132507191861423) (lf 3506553)) (node (lf 15906250925) (lf 6107619411) (lf 8389615675) (lf 2031736)))) (node (node (node (node (lf 1409359877) (lf 138552827412566) (lf 1409359877) (lf 1409359877)) (lf 8781505959783715618958) (lf 120960574849172) (lf 25636585534)) (node (lf 13758505101) (lf 68723570860085) (lf 1585320401323032608) (lf 3211569)) (node (lf 117657878806662) (lf 56630687883271) (lf 128108474212521) (lf 3490145)) (node (lf 1026919682631073957) (lf 14966989007) (lf 132506789224625) (lf 98965710602256))) (node (node (lf 7231862348606289805445) (lf 11879653521) (lf 8255152219) (lf 3195139)) (node (lf 5570207763) (lf 16980091061) (lf 1876069) (lf 3227973)) (node (lf 828750302635262088) (lf 44535120453701) (lf 62129722466349) (lf 3457383)) (node (lf 26940786663433) (lf 62128917192781) (lf 2023635) (lf 126454038577176))) (node (node (lf 13356032135) (lf 1387141674136125476) (lf 12839366271999406669900) (lf 3178773)) (node (lf 46730922074117) (lf 1153025970829394080) (lf 1062977070777794724) (lf 3260747)) (node (lf 1288063580436086798) (lf 1044949476249731208) (lf 1135037413527748780) (lf 3457393)) (node (lf 1532077) (lf 114912724066449) (lf 3080313) (lf 125356405981236))) (node (node (lf 92919001325703) (lf 136901614280873) (lf 14832804045) (lf 3227943)) (node (lf 117110136316053) (lf 125908377215173) (lf 9076870067985174806694) (lf 3408215)) (node (lf 29140078370853) (lf 14027432133) (lf 131957436039342) (lf 3375485)) (node (lf 15906349229) (lf 14698586323) (lf 16980598971) (lf 123158724870216)))) (node (node (node (node (lf 4630683653) (lf 138553498501216) (lf 4630683653) (lf 4630683653)) (lf 62125695672361) (lf 188022327492630) (lf 141304224751841)) (node (lf 113811198713999) (lf 1423205656064114732) (lf 141302345490593) (lf 3391797)) (node (lf 18143619751945) (lf 118211393167559) (lf 136904835670185) (lf 3228003)) (node (lf 56628003282983) (lf 16040714439) (lf 9445818464107209818288) (lf 117657408552976))) (node (node (lf 4764803079) (lf 1466419) (lf 14967070931) (lf 3293443)) (node (lf 10134659219) (lf 516143) (lf 1603340847750594628) (lf 3211591)) (node (lf 10805797013) (lf 12101424440460528091144) (lf 13429788193594314162220) (lf 3244397)) (node (lf 1333091880732508168) (lf 62127843385361) (lf 2056371) (lf 98967321215016))) (node (node (lf 40133852209159) (lf 1387141674136010772) (lf 139103322218715) (lf 3424537)) (node (lf 10182981059645083369476) (lf 46734412161093) (lf 61029808136231) (lf 3178833)) (node (lf 6509830161) (lf 181425459019852) (lf 62129856897071) (lf 3391859)) (node (lf 4094042157) (lf 123709085524113) (lf 140754200477928) (lf 138550545711156))) (node (node (lf 92919001325701) (lf 16711622809) (lf 123710025195735) (lf 3408169)) (node (lf 117110136283269) (lf 125908377182341) (lf 128108608659625) (lf 3539287)) (node (lf 55528088969221) (lf 15906480325) (lf 62129856946225) (lf 3473789)) (node (lf 4228259887) (lf 1744981) (lf 68726792364093) (lf 136352864600136)))) (node (node (node (node (lf 11074084997) (lf 138553766936676) (lf 11074084997) (lf 11074084997)) (lf 11879702697) (lf 135804653068439) (lf 17249050849)) (node (lf 44533509529617) (lf 16980091067) (lf 9445746397716005126304) (lf 3178813)) (node (lf 1261025489527685128) (lf 118210990497927) (lf 9150666052579047833768) (lf 3391845)) (node (lf 96218610196615) (lf 8781650092566125265038) (lf 1007699) (lf 138548129792016))) (node (node (lf 4765048839) (lf 12550840499) (lf 1810525) (lf 3449251)) (node (lf 12013756563) (lf 17248526521) (lf 130307766132933) (lf 3375433)) (node (lf 990879889287708812) (lf 128106595147913) (lf 132507057823917) (lf 3211631)) (node (lf 8560118005452542083208) (lf 101553901350691461298487312) (lf 1126035161941164210) (lf 123156577386536))) (node (node (lf 40133852209157) (lf 846777897163571348) (lf 16980353243) (lf 3326235)) (node (lf 12147925139) (lf 55530236715013) (lf 1612349146650951718) (lf 3277139)) (node (lf 15100813465) (lf 14631420108) (lf 7449927727) (lf 3408249)) (node (lf 7315365933) (lf 1728595) (lf 140754200363192) (lf 1835104))) (node (node (lf 110511187435657) (lf 4228358203) (lf 123160269340878) (lf 3522857)) (node (lf 1677910023) (lf 1630279) (lf 136904835915977) (lf 3277149)) (node (lf 10773348927599370608644) (lf 1695823) (lf 1657386792662171696) (lf 3383707)) (node (lf 7449600047) (lf 1531274456545771540) (lf 1711436585126035516) (lf 125358553464916))))) (node (node (node (node (node (lf 1204357) (lf 125358687682646) (lf 1204357) (lf 1204357)) (lf 16040452263) (lf 120960574963860) (lf 1153060608667254972)) (node (lf 9731940485) (lf 12550824091) (lf 193520556802080) (lf 3326251)) (node (lf 118207768879251) (lf 47833655336967) (lf 132506789388457) (lf 3408225)) (node (lf 125906229502117) (lf 7449731087) (lf 132507057856721) (lf 3539327))) (node (node (node (lf 11074183301) (lf 138554572243056) (lf 11074183301) (lf 11074183301)) (lf 132503030833321) (lf 1108007568553853078) (lf 1157563659344281824)) (node (lf 7674638256168252833928) (lf 2072765) (lf 194620404039779) (lf 3350935)) (node (lf 828750302635278484) (lf 1035941177416278150) (lf 62129722662957) (lf 3359079)) (node (lf 1384489) (lf 53331750412305) (lf 1666398938913718322) (lf 116558433779736))) (node (node (lf 10134610055) (lf 33538661834773) (lf 68725987057749) (lf 3260685)) (node (lf 46730922074131) (lf 855787295642878112) (lf 1062977070778040484) (lf 3162443)) (node (lf 4228128791) (lf 8560226109437932765320) (lf 130307497500845) (lf 3375473)) (node (lf 483375) (lf 123709085573265) (lf 2039929) (lf 1474612))) (node (node (lf 40134926082057) (lf 12416622745) (lf 15101305037) (lf 3326245)) (node (lf 14295441557) (lf 11953940565911115702276) (lf 8781695141208057757862) (lf 3490133)) (node (lf 15100813465) (lf 6241755205) (lf 131407143362735) (lf 3539321)) (node (lf 12684992677) (lf 5839151123) (lf 1007707) (lf 2064508)))) (node (node (node (node (lf 2483101701) (lf 125359358771296) (lf 2483101701) (lf 2483101701)) (lf 1450033) (lf 1761367) (lf 25636487230)) (node (lf 918828891648401540) (lf 68723570810925) (lf 141302345490653) (lf 3260721)) (node (lf 1253401) (lf 12027664488512367419398) (lf 136905372803273) (lf 3514795)) (node (lf 1026915284316102788) (lf 16040730831) (lf 9445818464107210014928) (lf 1179664))) (node (node (lf 1105927) (lf 16174686377) (lf 12765696388745191374874) (lf 3227907)) (node (lf 1812127763) (lf 16980091053) (lf 59930162520101) (lf 3260741)) (node (lf 1270064576834265106) (lf 40136939708425) (lf 68726792429645) (lf 3506535)) (node (lf 26940786647049) (lf 53331750395921) (lf 2023603) (lf 131951596797976))) (node (node (lf 1122313) (lf 1387141674136125460) (lf 12839492374438441861196) (lf 3277077)) (node (lf 46732801155093) (lf 1153025970560958624) (lf 1892455) (lf 3293515)) (node (lf 1318945) (lf 647245) (lf 1957999) (lf 3482023)) (node (lf 1532079) (lf 132506252353741) (lf 3080313) (lf 126455917625396))) (node (node (lf 110511187370119) (lf 136901614280857) (lf 16980353237) (lf 3309863)) (node (lf 12147925125) (lf 117111478853765) (lf 132506789404901) (lf 3424599)) (node (lf 55528357437477) (lf 14832771277) (lf 131407076245678) (lf 3391869)) (node (lf 15906218125) (lf 14295916691) (lf 138555311210682) (lf 125357748158536)))) (node (node (node (node (lf 4630814725) (lf 126459138850916) (lf 4630814725) (lf 4630814725)) (lf 62125695639569) (lf 1540278906820018198) (lf 17249050873)) (node (lf 95667176464518) (lf 12685107381) (lf 1153045214564942032) (lf 3473717)) (node (lf 10330320810210796666888) (lf 127007486189767) (lf 9150666052579048063144) (lf 3309923)) (node (lf 56627600613383) (lf 13893165199) (lf 9445818464106941382832) (lf 123154966773776))) (node (node (lf 1543626759) (lf 3959857203) (lf 14967070875) (lf 3326211)) (node (lf 10403094675) (lf 12819316910) (lf 1603340847750594596) (lf 3227975)) (node (lf 14832607393) (lf 1477220814650114056) (lf 13429788191944442740780) (lf 3309933)) (node (lf 1333091880732491784) (lf 62128917192721) (lf 1859795) (lf 1376296))) (node (node (lf 40134925950983) (lf 101716973740181) (lf 15101305051) (lf 3473689)) (node (lf 10268876947) (lf 55530505183301) (lf 1612349146651181126) (lf 3211601)) (node (lf 53328528744465) (lf 1695949) (lf 7584211023) (lf 3539315)) (node (lf 7315267629) (lf 132505178546321) (lf 1153058410315186360) (lf 1638472))) (node (node (lf 110511187370117) (lf 136901614182553) (lf 123710025162959) (lf 3424553)) (node (lf 1237015) (lf 954875284611965060) (lf 136905372803303) (lf 3391835)) (node (lf 55528894341157) (lf 13758931085) (lf 62129856716849) (lf 3506557)) (node (lf 7449485359) (lf 51132995624981) (lf 1711436586065690716) (lf 138551887888456)))) (node (node (node (node (lf 13221568645) (lf 131956831289446) (lf 13221568645) (lf 13221568645)) (lf 132503030849705) (lf 1108007568553951430) (lf 141303956250849)) (node (lf 82209907356971112272592904) (lf 1548469) (lf 1153045214564843680) (lf 3244349)) (node (lf 1261025489527668744) (lf 127007083520135) (lf 9150666052578913616040) (lf 3424613)) (node (lf 127005338443943) (lf 1712209) (lf 1007667) (lf 92369177608216))) (node (node (lf 9597689991) (lf 12148170899) (lf 53332555817045) (lf 3482023)) (node (lf 14161240211) (lf 12685025441) (lf 130307766132901) (lf 3408201)) (node (lf 990895282853200020) (lf 128106595131529) (lf 139104396091597) (lf 3244399)) (node (lf 8560118009301034123400) (lf 123709085573321) (lf 16712130791) (lf 125355600674856))) (node (node (lf 40134925950981) (lf 828761849185206420) (lf 123709890928845) (lf 3522847)) (node (lf 14295408787) (lf 55531042086981) (lf 128108608413863) (lf 3375445)) (node (lf 1319057) (lf 1679437) (lf 13503521126143398363182) (lf 3424633)) (node (lf 90673421238059478307602444) (lf 5839167571) (lf 2056315) (lf 1867876))) (node (node (lf 110512261177481) (lf 8254890043) (lf 122610177982670) (lf 3162411)) (node (lf 5838675991) (lf 47834058006599) (lf 136904835915945) (lf 3293533)) (node (lf 99517413531813) (lf 5436465223) (lf 1657386792661942320) (lf 3408255)) (node (lf 11879702695) (lf 1531270608053633044) (lf 1153060609606910172) (lf 126458065109076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x104a414c3050825 0x11bc302482b8616 0x19543b08708905b 0x98a417c4870cab) (w 0x1832418c0ef0306 0xf7c20a48338bc2 0x17dc2ce83fa906b 0x18fc3b986e5106f)) (q (w 0x12ec38f87210c7a 0x183231fc52305b2 0x14041a348398b3a 0x1bc03b800a9077) (w 0x20fe3b8871c907b 0x194432286eb0831 0xddc0474841823a 0x2116067824e9087))) (q (q (w 0x211e14f826704b9 0x1af4424c77d0dd5 0x21363b8876e9097 0x21462fb884f8e0e) (w 0x14bc2248853890e 0x14c02d800290ab 0x21662a8860a90af 0x101c29c802905f1)) (q (w 0xfb42f585ff080a 0x2176424865090b7 0x2a42fc5a50829 0x101c014886181be) (w 0x16cc2034863880a 0xff2433c5ff10cb 0x1df43bd486987be 0x109a436c76d10d7)))) (q (q (q (w 0xc54210c4210b5a 0xbbc204442788ee 0x21343a4486f81ea 0x21ce2bd85f710e3) (w 0x184243ac0ff0831 0x188c40a46118b36 0x129426b48778c2e 0x1dec3be875a90f3)) (q (w 0x3b4203487b8b9a 0x18f43af85ce90fb 0x1df436f487f8e12 0x184426b48818dd6) (w 0x220e13a85dc8c23 0x1f12442c76b0d91 0x1c12443c27504e2 0x222e3bd88898efa))) (q (q (w 0x22041ff488d8916 0x19143a985a6911f 0x1cb43a786f08ea7 0x224e28a85dc9123) (w 0x225e3f288958fae 0x182244cc5a10971 0x1b8244dc6450ef6 0x227e383889d8ee2)) (q (w 0x1eda450c50d0989 0x22963d188a384e2 0x104c444c8890dd5 0x22a618d84e8914f) (w 0x1092386c70f0e19 0x9cc3d848ab8636 0x1822443c8870f3e 0x1d8437148ad8bc2))))) (q (q (q (q (w 0x190434c8250915f 0x167430448b18dce 0x1a7245ac4131167 0x1c1c24648b78ed2) (w 0x101245cc6e10c76 0x1d742e748bb85d2 0xffc370863b117b 0x230618e8420917f)) (q (w 0x972461c50f0bb9 0x8940e848c58b5e 0x231e174840c844b 0x1282464c22f05a1) (w 0x1df43a348cb87a6 0x233e29c8606919b 0x122a468c5b50c01 0x1c0c367487f90fe))) (q (q (w 0x234e0e483550d0a 0x97246ac5c10bb1 0x236607088d7847e 0x22d246dc0e10015) (w 0x176a1c2c385070e 0xc7400543878a2a 0x23761508602916b 0x1a1e0e486390d0d)) (q (w 0x237e34a87710eb9 0x12e2470c3eb080d 0x17b40e848e38b46 0x239e2a8860e91cb) (w 0xd72474c46f080d 0x23b622d88eb88da 0x23be1a4836d0695 0x1a52478c1e103a1)))) (q (q (q (w 0x14fc30348f38ee2 0xffa47bc47111eb 0x1d3c37248f99162 0x12e41ff88fb8e42) (w 0x22e645c840091fb 0x1eca373c70f0dcd 0x59c3e548ff888e 0x240e29086069203)) (q (w 0x2302482c89d0eb9 0x1df439348c188ea 0x241e2f3860c8e4f 0x10ea484c59f0c19) (w 0x35c005490b8bd6 0x243e22e835c921b 0x722488c5a507fd 0x23343bd46858d0a))) (q (q (w 0x182a489c57f119b 0x6840df4915919a 0x11a446e49178a02 0x1dec41c84149233) (w 0x246e38286450dd6 0x24760ad80e50259 0x247e289822f037d 0x24860ad82a705a1)) (q (w 0x1dca491c8ed10c5 0x3d446d49258ec2 0x249e1f5892291b7 0x11b417480f10819) (w 0xfb41f7835d0016 0x11b446349239246 0x24a606d800a918f 0x38c486492b81d6)))))) (q (q (q (q (q (w 0x24b62f085f8921b 0x1f1a497c43d0bf5 0x148c400493184de 0x17e422387fd0c42) (w 0x7fc16349338bf6 0x38c0964935840a 0x24e61ba854a926f 0x104a49dc2ed0991)) (q (w 0x93a49ec6450dd6 0x73c2f7493f8b4a 0x221439e49418346 0x1bba39ec55f06aa) (w 0x104c3c088858ec2 0x25163b086c09287 0x252619c89478e12 0x1d64317494b8916))) (q (q (w 0x253e0018683129b 0x152a4a8c1a70345 0x254e26284c903d6 0x19de3a587610ced) (w 0xd54001894d0d95 0x21464288484929b 0x12344aac84f0bf5 0x25663ac86ca92af)) (q (w 0x1b7a4adc59b096d 0x1dc435f493d927a 0x150c262495d8dc2 0xa7415781d092bf) (w 0xabe238890e853b 0x1832487c1730971 0x18e431b49619116 0x7942c489388c6f)))) (q (q (q (w 0x61426381c10992 0x168425a458984da 0x1b8438e83fb0c73 0x1c34242471d8c76) (w 0x1c3c37949398f0a 0x235e06e88d68de7 0x18324b1c8310016 0x6c24b2c2b10bbe)) (q (w 0x17842fb496782e6 0x25ae2f585bc92d3 0x121a4b6c1730975 0xa2c16648a7914e) (w 0x1f7c29187e292df 0x25ce1d8848c92e3 0x163a4aac955090d 0x163c2a6859703ca))) (q (q (w 0x25de375887492eb 0x3fc42049798c8a 0x1b124bec15312f7 0x16fc2ea497f8e1e) (w 0x196a4c1c4df1303 0x261608f865b8c86 0x259a4c3c0670671 0xedc2454989841e)) (q (w 0x26362df85d69317 0xb643ed831b0fad 0x263e1fe840107be 0x1f1a4c8c2d907f5) (w 0x22bc3b9499384da 0xb4c2fb8401115f 0x265626384c90a42 0xa4c7c98f0fbd))))) (q (q (q (q (w 0xcd24cbc6310c5e 0x47a19ac40112ba 0x24f41fe49998ca6 0x16941fe493d87be) (w 0xb324cec2511337 0x47a102c20503fe 0xdc42a6482f905e 0x165a4cfc5910b2e)) (q (w 0x148c3f949a1873e 0x18408e49a38fde 0x269e015818a934b 0x1f324d4c067066d) (w 0x1d124d5c7c905b2 0x3dc08c49ad8d0e 0x1f7c16c87d6935f 0x26ce1b485f69363))) (q (q (w 0x26d63dc82d90f7d 0x2a33ec6430cf9 0x18843e849b7847e 0x1f0a4dcc7cd0a46) (w 0x1efe3df86210a46 0xb1c4ddc2b10c15 0x6d40a7820f0aea 0x1dec384867b091a)) (q (w 0x1b14322863d0c82 0xec419c86bd0d82 0x178429187ef00ce 0xb643f94641888e) (w 0xce2320c6411032 0x1b16033867b8762 0x1f8c1d881530919 0x18ec38387d70c42)))) (q (q (q (w 0x131429085f70ede 0x1a6a3bdc4470bc2 0x8b405346438c86 0xddc3c789bd8f6e) (w 0x55c027806706da 0x22e419a82f7029e 0x1f8c4ca83b10056 0x1f1c3eb8621019e)) (q (w 0x178417e877b05a6 0x17da19ac44707ea 0x1b8c4b8863d0ee6 0x7223bdc98f0c42) (w 0x33c3bd48b9929e 0xcca3bdc4470bc2 0x1dbc1d8863b0d7e 0x26ac31085f70fa2))) (q (q (w 0xcd43bd87c91372 0x178427084df05fa 0x260c3d184470636 0x1dee1bc8142866b) (w 0x98c12e8189136d 0x263e1ba82f6929f 0x162426384c9003e 0x25042de4589830a)) (q (w 0xbdc1f9823f06b2 0x1314263802b0016 0x18844a94941809a 0x68c0e785ef06b2) (w 0xfcc11f85bd0be2 0x16fc26481890016 0x72c310854a932b 0x16244ca83750346))))))) (q (q (q (q (q (q (w 0xfd427084df009a 0xcd44c185f10636 0x131c0c289408b13 0x137c2df83350b12) (w 0x17c418d83f509c2 0x25064a3848c8b13 0x7224cac3b10665 0x22bc1fe46838d06)) (q (w 0x16742fb49b78bee 0x26fe2cd84b49373 0x26a433d82d91031 0x17dc3df89a300ce) (w 0x18ec31e86bf0ee6 0x1b8e22386e10dc6 0x24cc2fb828b0c81 0x19ec35f863b0ede))) (q (q (w 0xfd403382d91032 0x190613485e1088e 0x68c49a814f023d 0x1b2c1aa47bf853e) (w 0x18bc2ab86310d97 0x1efc0d788570afa 0x194c3a4871f096e 0x1dbc3b9863b0c7a)) (q (w 0x1fcc4d182df0bee 0x9a40c986410fde 0xf8c1f085a10802 0x111c2f086e307fa) (w 0x111c3718401136a 0xa7c4b1462f8bc2 0xcd431082690c5e 0xc6c3d1804d05fa)))) (q (q (q (w 0x1f7a317c5891306 0x5ac3f187d70c7e 0x111c134829f04c6 0xaa414d81d08c63) (w 0xcd431086308537 0x30c2c489830636 0x16742fd43358c5e 0x18ec370876f07f6)) (q (w 0x18be3a7874c8b13 0xb6419946318e16 0x19062da82608c7f 0x79c0c546e391ba) (w 0x1dbe41f86be8e9b 0x1a54370891104a1 0x25fc199463b8c76 0x1efe41f86748d2b))) (q (q (w 0x9420f3c1e704b9 0x9cc2eb4857819e 0x184c3f149338c2e 0x1b0e3a786c2926b) (w 0x2f412149638cae 0x258e4b1811e817b 0x1e424dac95d07fd 0x24ca4e0c3b1076e)) (q (w 0x50a499c5bf09be 0x54c24549c3810e 0x1b0431e8709138b 0xec43da80670cf6) (w 0x19c4b1867a938f 0x8124b1c0cf0f6e 0x271c4b1814f054e 0x185c2eb82690346))))) (q (q (q (q (w 0x137c02685bf05fa 0x1232499c9330f46 0x131a4b1c11f0caa 0x24cc3eb49c78a8a) (w 0x24d42ea49338636 0x24ce49984df0b7e 0xa49ac89d0ca5 0x1f9a314c62b0c52)) (q (w 0x19e219ac3351266 0x3fc08c462b8e9e 0x111c067893c8cf3 0x24f632188569267) (w 0x27261fe89350231 0x157c14888b70e75 0x9f40fe83810ae6 0x17dc419860903ba))) (q (q (w 0x1db43c084850bf6 0x1bbc322863d0e0a 0xbf42f084130dd6 0x24cc1ef8447099e) (w 0xcd43f387db05fa 0x54c08e43358f46 0x175430b83348c7b 0x19e219ac4df0b7e)) (q (w 0x11bc3034679829e 0x122c4bc87048ddf 0xcd43ec48b78762 0x24ce30b8982866b) (w 0x1f6c3eb88b70fc5 0xbd426448b785fa 0x134190892692f3 0x272e015800a924f)))) (q (q (q (w 0x47a4e6c0670239 0x5cc0d949cf8196 0x249e493833493a3 0x254c3eb82d31329) (w 0x15c417e8357062e 0x248c19249958d7a 0x137c02689951247 0x138619a893309c2)) (q (w 0x25de3ed82fd12ed 0x292491c04d1245 0xce43c7820f009e 0xec40a781570b02) (w 0xe2c18b87d7116e 0x13844b88923072e 0x25dc32286bd0e8e 0x24cc3f383350ae2))) (q (q (w 0xcd649382fd0f46 0xcd619a86210fc5 0x17ea270c08b0145 0xbd420646458b3e) (w 0x248e03389d0916f 0x1c4219ac3351305 0x249e24380c3130a 0x284052808d07b5)) (q (w 0x25de4d384c49267 0x176a4c1c3f106b9 0xcd426f85bf04ea 0x12dc47d83fc866b) (w 0x261629185f689bf 0x16f24cac9ad0abd 0x17e2144c289050e 0x4b24d3c52b051e)))))) (q (q (q (q (q (w 0x176a4d6c2770102 0x1ddc4c249d384de 0xa6415181d093ab 0x1824466857c8533) (w 0x23362ac82110547 0x10324ebc59d07fd 0x22bc1fd49d985a6 0xfac20449db8bfa)) (q (w 0x277e3be871a93bb 0x9444f0c5a3096d 0x1d8434d871f13c7 0x1a6e3bc87730d52) (w 0x15f24f2c0670369 0xc1420c4915922a 0x27a62d084d693cf 0x78412d49eb882e))) (q (q (w 0x7860f286010b6a 0x18224f6c5510c11 0x1d843c049139226 0x25764ae833a93df) (w 0x1c7a4f8c62311a9 0x11dc20f49f3924a 0xfc423a841e93eb 0x27e61f9842493ef)) (q (w 0xff24fdc59b0bed 0x132a4fec8351102 0x63c12d49ff85a6 0xb42500c1cd047a) (w 0x1dc43944a0382c6 0x281e0b58262940b 0x28262ad855d11a5 0x176a425c84b066d)))) (q (q (q (w 0x1d843a54a0b89fa 0x28362a884d68e97 0x135a507c5510af9 0xf242504a118b36) (w 0x1d8438f4a1388ca 0x285647d84b48e3f 0x1caa50bc5210c01 0x178448949ef93de)) (q (w 0x1cb63a7872c9227 0x127a370ca050dc1 0x1282502c3c508ee 0x115c24d4a1988ce) (w 0x148c2fc4a1b88ea 0x287e17e84ec943b 0x176a390c74f0e41 0x98a3a7c5bf09e2))) (q (q (w 0x1d2c3604a2181ca 0x1941da833b0b02 0x180c2da825c8d83 0xffc21e80c31447) (w 0x285c25d4a2587f6 0x98c12e816b0b6a 0x17ec492875e942f 0x289e2f089258b92)) (q (w 0x172420a88490eb5 0x180a515c3df1453 0x21ec4194a2d88d2 0x28c616984b8945f) (w 0x28ce00d801d04c5 0x281a51ac54f09c5 0x24141fe4a378186 0x28e61ef89058b92))))) (q (q (q (q (w 0x1ffa51dc5390c01 0x1baa51ec8010aa2 0xb6420b84b913be 0x2462375c4a5060a) (w 0x80447849df8c3a 0x28fe02284e891e3 0x974131823d11e1 0x3b42044a4185a2)) (q (w 0x29162a889129487 0xcea523c5b904b5 0xed419d4a4985a6 0x29362dc825e9497) (w 0xa527c3710941 0x170c27446378c6e 0xcea528c4a909de 0xac41654a5380ca))) (q (q (w 0x129426c4a558516 0x296618f834a94af 0x1d7a0f3c1e704bd 0x14086474b8e96) (w 0x26d419b475f800e 0x281e1458a06936b 0x136a52dc0230285 0x297e1828a5d894a)) (q (w 0x298629085df0c09 0x298e3c482170f5d 0x29963c982171001 0x101a395c7610e55) (w 0x12a4271476188c2 0x27f61ef89fc94cf 0x4b4534c01f0811 0x197a535c5ad01d6)))) (q (q (q (w 0x2564356465f8d52 0x132a4acc2e506aa 0xb2a536c5ff0b62 0x2072520c2a11482) (w 0x432537c7f705b2 0x7a40c74a71847e 0x9442140238046 0x29ce2e085d49087)) (q (w 0x176a05ec2870179 0x187c46142878b82 0x211e072884694eb 0x245a48ec2671239) (w 0x16fc505491780e2 0x279e07f89e69417 0x1b020f0c2ab03c1 0x18d400146c1842e))) (q (q (w 0x18b631680028c6b 0x722001c6330005 0x1a040e446338cfe 0x77e34481de8393) (w 0xd5211dc6910475 0x1b241aa467f8d8e 0x1a2636683548d03 0xd52348c6cf06a9)) (q (w 0x1b4c1c443558da2 0x1b1e36e83e88713 0x10ba1f4c6db07d1 0x1c54253442f8dee) (w 0x1b3638c84a68d93 0x129a367c717094d 0x1d542d344a78e26 0x169e3ab85a68da3)))))))) (q (q (q (q (q (q (q (w 0x10ba1c4c77d0711 0x1dc4368442f8ee2 0x196638786588da3 0x77a325c6a90c95) (w 0x1da433441df8d52 0x1aa63b4873a8cd3 0x19fa319c7690c65 0x1da41f4467f8ed2)) (q (w 0x129e3b484a687d3 0x18b2369c76b0e65 0x1dac0e4462d8ed6 0x1a063b586808393) (w 0x19b2331c7590cc5 0x1d64356466d8eb2 0x1ade3ac86b68d5b 0x1aba364c7590d91))) (q (q (w 0x1d0432346af8e82 0x1a3e3a0868e8c8f 0x1a22001c7410005 0x1c0c35846898e82) (w 0x1ae638186b88d63 0x1bfa36cc7030db1 0x1c0c31a46db8e06 0x1a4638186908c6b)) (q (w 0x1972333c6a70ccd 0x1a9c338465d8d4e 0x1a9635386a48ce3 0x216a324c6a70c91) (w 0x5cc4f146a786b2 0x5cc471824c8dbb 0xfbc177800a8def 0x1bfe2308407081a)))) (q (q (q (w 0x1c0e11c82371171 0x1c3e12a824f02e2 0x97c0f3801d031d 0x23cc41f86f68e27) (w 0x1c564f0824c8def 0x1de43b986430e3e 0x1c5e0b985230bf2 0x1c662a481ed0c05)) (q (w 0x101c20683750b66 0x1cee230873390ce 0x1d062e588df049d 0x10641f38307132d) (w 0x15443e74755882a 0x1c642ff47578fa2 0x1d661f7800a8e33 0x16023a5c74b0b01))) (q (q (w 0xedc0db86778cee 0x12da3b4c21700c2 0x166c3b5c6970e42 0x148c0b98717049a) (w 0x1df621e84868ee3 0x1dc242dc2d30815 0x109238bc7170b3e 0x9c12d477181ee)) (q (w 0x238e500823d11bf 0xb2c0f0820103a2 0xb8a0f0ca4105a2 0x19fc0ba89e18d56) (w 0x50a4f1c4b7096a 0x12da500c2630046 0x27ee41f884d13f6 0x29061f183e11299))))) (q (q (q (q (w 0x100253bc3b10675 0xcea49ac11f126a 0x5ac25c49419282 0xfec06185a104c6) (w 0x7ac2a44a798802 0x227441f8a7894f7 0x29f61bc8a7a94f3 0x16bc300860304b6)) (q (w 0x24441274a7f8b52 0x2392540c8f3113a 0x2396303860303ca 0x2a0e0ca81971171) (w 0x63a0f0c2a103c1 0x96c12e802703d6 0x2a1630386030b6a 0x238e11e88e304b9))) (q (q (w 0x2a1e114822103a1 0xd52544c2b1058d 0x1822545c3a5075a 0x16d43024a8d8bce) (w 0x22c04682610a92 0x15ea547c1430046 0x2a345454a918a4a 0x17a43434a938aee)) (q (w 0x241c2bb8a8b0c16 0x1d4632d8750952b 0x77a54bca870f1d 0x149c0b7805b0106) (w 0x1924343811f0526 0x2a3c54580c30d4a 0xacc243843d087e 0x15c40d38245056a)))) (q (q (q (w 0xedc3b3865b0be2 0x1d94386848b075a 0x122c1db878f0fbe 0x1e3a041c7650e1a) (w 0xedc04181df82be 0x174c3b2870d0916 0x20e3ec81530fca 0xa4e34887370a6d)) (q (w 0x122a324c3e107f9 0x222c2434a999516 0x2a7621f89071537 0x31c54fc0fd0c6d) (w 0x2a8608f811d019a 0x3e408c4aa38cb6 0x14c31b8aa5818e 0x1c3454c8aa300b6))) (q (q (w 0x1d9c3b28a9d0cb6 0x20c0a987e50ba6 0x18ac3b140838fb2 0x26be0a789ae8ba7) (w 0x121a54ec43f07f5 0x66c0d84aa7887e 0x10f448144b18962 0x21ac41c83fc9553)) (q (w 0x121c3838705113a 0x14c55289969557 0x1b2c5458aa300b6 0xeb41d2865b154e) (w 0x2ab602781b69547 0x2a62557c5ed0c05 0x7bc4214ab1954e 0x18140a1840b151e)))))) (q (q (q (q (q (w 0x210e2da846f01e6 0x3cc0a1802304c1 0x3cc5474ab388de 0x2aca547c79508de) (w 0xc32748439086 0x210e1f588428007 0x2ace33f86f908a1 0x11bc55ac0f3080d)) (q (w 0x1f6c04183eb156f 0x2ae623588ba8107 0x1602506c4a51419 0xec419d81b70966) (w 0xab404144b380ce 0x298653086088107 0xb6419d4abb8af6 0x1a1c5584abd80ce))) (q (q (w 0x122c2bb86090bd2 0x2afe1d6848c9563 0x21ac10a82111561 0x17443b2870d0eb6) (w 0x17a4159860c9563 0x14c07e811c9583 0x1f6455880829587 0x210c5474ab182a6)) (q (w 0x85c2b881a7029e 0x1a1a421cab10106 0x2a4c54a8609050a 0x15ea142c48b0aee) (w 0x8441424a8f8aa2 0x1c343ad886b042a 0x20c42185d10eca 0x21ac3284083855a)))) (q (q (q (w 0x20e04187e4850b 0x1f9c4b8844712d1 0x148c25a48438fb2 0x1d7442688429527) (w 0x2872421c5710ba2 0x1a741484a958bc2 0x9fc562c6331563 0x9fc3438a8a958f)) (q (w 0x17f42fb848d0bc6 0x148c22389fa9593 0x210e04188429597 0x178c13f867f1561) (w 0x17f42fb83a5075a 0x2b2c291816f0b02 0x122a13fc447109a 0x1d9c3b2870d1546))) (q (q (w 0x278a551c1530ba2 0x28ba4f1c59b0bc6 0x30c2034ab184fa 0x17f456385f69597) (w 0x2b361f58ab4958f 0xbe2567c2b10599 0x50c2058377004a 0x10f45664ad181e6)) (q (w 0x2b242bc848c95a7 0x15e421e8ab48af3 0x84410a87e702a6 0x1d743b2870d109a) (w 0x210c1f580830ba2 0x12ec02d82e28af3 0x2ac43434ac9836e 0x2ac40e382909563))))) (q (q (q (q (w 0x1a943558ac902de 0x11042418a990cfe 0xeb44f18a1d0bee 0x148c2598581074a) (w 0x25fc3ae884d107e 0x1d9c33e87650e1a 0x5be2e887630c5e 0x1f7a148c5e50bf5)) (q (w 0xfd42bc87e702de 0x12ce12280831086 0x9842bcc5bb080d 0xa7c0af81430046) (w 0x10f422387f901e6 0x84410a8795158e 0x148c0d38245042e 0x9fc0b74843900e))) (q (q (w 0x12cc403880d1086 0x1d743b1884d0c5e 0x1f9404182450ba2 0x5be38684868107) (w 0x25a213fc84d12d1 0x7dc30544b38a46 0x7dc307480783ea 0xe40d9484383ea)) (q (w 0x19f432d8053023a 0x2a660a9848693c7 0x2ac62e887650e1a 0x2b1e33f87310a69) (w 0x1d92564c1d706ca 0x18220b7c5d102de 0x18cc3454ad58abe 0x12ea56cc21b15af)))) (q (q (q (w 0x19fc36a4adb802a 0x107a56fc3bb15bb 0x14d2570c5c30636 0x18dc3594ae383ae) (w 0x54573c2e315cb 0x2bae00a811e95d3 0x2bb629782df0e39 0x136a001c00301a9)) (q (w 0x7cc52b4aef8076 0x33408f4af183ee 0x1c843b14af380b6 0x12942e784b715eb) (w 0x100416f8a4095ef 0x16c5754af987fa 0x2bbe01c8aee95d7 0x47457dc65b0ecd))) (q (q (w 0xd841714afd8b9e 0x2c061b28ae295ff 0x1cd43598aff0976 0x12d239ac9970c6e) (w 0x5d456d4b03894a 0x2c1630d87e295b7 0xdac25d4b078fce 0x2b41f44b0986ce)) (q (w 0x2c1a056c3f70856 0x77c1664b0b8106 0x180c2ef860d0562 0x10f410787e70542) (w 0x2c362e8875b10d6 0x1f9c587c2a10dc5 0x2c46030811f0186 0x2b6c25d83f90e69))))))) (q (q (q (q (q (q (w 0x241c15986328e6b 0x1cd45808ac90e62 0x10f4588816b13c6 0x2ac1d383b30426) (w 0x196c030811d023e 0x20c421848b161a 0x1d7441f87671562 0x1d94386875b10d6)) (q (w 0x1cd60a98b0b0ba2 0x2b8c564c6870e71 0x2c061b584b495c7 0x138a585cafb0ba1) (w 0x12945774b0d8636 0x2c4e1f5840a9623 0x17fa58ac4a3096d 0x2cc08d4b178a42))) (q (q (w 0x12bc36883e9015a 0x2b64140827d0bf2 0x55c10d8a2f0d16 0x1d9c32d8441088e) (w 0x1784403875d109a 0x74c2e8875b10d6 0x27c1d38ad4815b 0x191c34780850436)) (q (w 0x2c44326864f0d52 0x2ac00180d5006e 0x5d4056811d023e 0x112422381d3035e) (w 0x1c9c3b3864b0cb6 0x1d6c43585e1100e 0xacc51740378ba2 0x12940cd866b0392)))) (q (q (q (w 0x2bac56d84b903ae 0x47408f80ab0006 0x20fc33e865b0366 0x21ac2f088070eba) (w 0x17443b389e30eb6 0x122c1c08608810b 0x14c40ea85f8813f 0x86c0308084815b)) (q (w 0x54c04f867f0d16 0x11242238245006e 0x201c3b2870d0882 0x1784056875b10d6) (w 0xde2e8875d109a 0x2162f984af0ea5 0xce206ac9bf0bf1 0x12943a941af8742))) (q (q (w 0xfa647087d8874f 0x2b2257c3b30675 0x1cd2056c53112b6 0x1f7c0418ab1006e) (w 0x191e2a0818e806f 0x6da325c0130365 0x22aa327c17500b6 0x3cc1f4468f87d6)) (q (w 0x4621f4c43d0fb2 0x174c0db46a99616 0x1cd60b585d38ba2 0x7424adc97f0ec9) (w 0x150405282cd0412 0x181c1eb82330bda 0x1f5c3c781df11ba 0xa7c3f18b070fce))))) (q (q (q (q (w 0x826027806700c2 0xa7c58386e30fcd 0x82408f80c30e6a 0xdc0418b0b087a) (w 0xde0a983e9088e 0x12ea041c0f70841 0xdc0b7420982d6 0x1f8c119878e806f)) (q (w 0x1cd639f855e87d3 0x182a01bc153006d 0x1cb43b149e38bd2 0x2a944a64ad58b9e) (w 0x2b6e5798aa71586 0x2bae34887370a65 0x1f6a585c39f0695 0xcea01bc7e5006e))) (q (q (w 0x12324a3c48b128e 0x65c26d49499292 0x2c6e1f083fa9633 0x1c1a3dfc7bf0365) (w 0xfac5704b1d94f2 0x2c8617e8420963f 0x2c8e14582b10591 0xd2a592c35708f5)) (q (w 0xf2c1ae4b278636 0xdcc17c43cb8782 0x1802594c4070812 0x2a6c4194b2b8bda) (w 0x2a9457989969537 0x17844aa4ac39586 0x2a761f08a9c95e7 0x1014204843d124d)))) (q (q (q (w 0xbf43b8492787d6 0x23523b8c9a9023a 0x742596c2690c42 0xda115c22b0446) (w 0x111c4294b2d965a 0x1fa43fb85e11346 0x47c32a848a9347 0x2cc622387e6965f)) (q (w 0x2cce01b826911a9 0x1c2432d89450ee1 0xb4c56984870e22 0xfac3eb8067124e) (w 0x2c7424347718b82 0x209c16c829f088e 0xec00149279002 0x196c08e811f0156))) (q (q (w 0x252c16c82dd0e22 0x249c1d889470916 0x1f7c30b8269048a 0x185c3b889a300ce) (w 0x16d453e86008007 0x2cb40018b328ee3 0xa2c2c44003806e 0x148c38e492794f2)) (q (w 0x8cc16849a3888e 0xe0a9800294fb 0x1222569c31506b9 0xfac4374b1d8c62) (w 0x2cb6035834a90df 0xd22599c3c30695 0x68a59ac8ef05f6 0x68e27484e3040e)))))) (q (q (q (q (q (w 0x2cde03583d70695 0x2ce61a5801f0685 0x102259dc2fb0685 0x227c1fe4b3d81c2) (w 0x237c12e4b3f890e 0x295c0d4857c91bf 0x2d0631781a9896e 0x1e043c1883f0e56)) (q (w 0x12942f086090efe 0x1f9c5a1c5230aa2 0x1f8c3ef87e1168b 0x2d261f9800a968f) (w 0x222e243888b0c11 0x176430b8621168d 0x170413485db09fa 0x972001c003006e))) (q (q (w 0x1f6a01bc0f30536 0x191c12d40038006 0x16a42d7860111be 0x12942a881a88c8f) (w 0x237e1c7856c8353 0xbe2257c063095d 0xf41874b4b86ea 0xb943588736969b)) (q (w 0x1c8c37383fa969f 0xe041bf84d696a3 0x10025aac48b16a7 0x1d925abc2e1019a) (w 0x18842ee4b598e1a 0x122a5aec50f16b7 0x12225afc1570766 0x39412e43af875e)))) (q (q (q (w 0x2d8e1df849e96c3 0x21ce2a885e110e5 0xa8e2a885e10545 0x24525b2c6150bb1) (w 0x2a48ac5230bc2 0x4ac06c8b6780de 0x3a40964b69824e 0x18642ff4b6b80ee)) (q (w 0x2dbe230840c96db 0x18425b8c5390bfd 0x12f438c4b738562 0x2dde317857e96eb) (w 0x28fa497c28b125d 0x7c0054a3f8086 0x2dee182894a96f3 0x121c38288490829))) (q (q (w 0x2dfe29084b496fb 0x17625c0c3b110fd 0x184c2ec4b838c2e 0x2e1e28485da970b) (w 0x2e262118393064d 0x2e2e2e083f3084a 0x2e362a9830109ad 0x29fa58ecb1d0afd)) (q (w 0x10409646478c8e 0x1aac1724b8f824e 0x2d642424b918c52 0x61c2634b598b92) (w 0xcd427241878a7a 0x22044c8433589c6 0x12a4263453d9052 0x2e5628185d69727))))) (q (q (q (q (w 0x2a5cbc3eb0849 0x184c5ca40dd81ba 0x14841cf8594972b 0x25864b084869733) (w 0x16fc27884a90669 0x2e7630b88d49737 0x18da5cfc5570c11 0x1d545d0c0fb0202)) (q (w 0xe225d1c6cb06aa 0x155c17f8385870a 0x135a1c4c86b1092 0x2e9620c88919122) (w 0x1b2a549c4a51525 0xc6c1a14ba78cc6 0x2eae1f584049753 0x2eb625282d911f9))) (q (q (w 0x292a5d7c2ed0809 0x1c9c4f54bb180c6 0x3fc51549eb9092 0x2ed635e83389767) (w 0x16625dbc4610c0d 0x28541ff4bb987a6 0x2ef616c84009777 0x3725dfc4a5096d)) (q (w 0xf945be4bc181de 0x21ec3054bc38882 0x127a5e3c5e1178b 0x2bd42e44bc987a6) (w 0x232613288c89797 0x2f362028029080d 0x272a5e7c075126d 0x272e131825d047e)))) (q (q (q (w 0x262a5e8c61711b9 0xf4c24b4bd382aa 0x3c4177840c97ab 0x172c57a84b497af) (w 0x9ac0c2826295eb 0x2f6e2e18b0c97b3 0x2f762e6895b066d 0x62a5efc5c30849)) (q (w 0xa9c3034be183d6 0x2f96117892097c7 0x102a455c5c31155 0xbb42044be78986) (w 0x2cee59c8b3a97d3 0x2ee65dc83d30a7e 0x4925f5c277070d 0x6607181430032))) (q (q (w 0x127a5f6c6151231 0x190c3924bef878e 0x108c1c9842497e3 0x2fd60b3812697e7) (w 0x17042114bf784ea 0x2fee137825c97f3 0x23525fec26904b9 0x13f44c04bff84ea)) (q (w 0x101c1b984089803 0x9d431185dc9807 0x16fc27b85d4980b 0x30262788980980f) (w 0x108a605c45f0819 0x1522606c41f0096 0xfac6064c0f86ea 0xe344c14c118b82))))))))) (q (q (q (q (q (q (q (q (w 0xd2c47784250842 0x23be02180490b82 0x260e2e0861f0ba9 0x62a609c539098d) (w 0x16a45f645478a8e 0x14e429f82f897db 0x305e1f58ab8982b 0x23a260cc1571315)) (q (w 0x30761f58c1b81ce 0x121a60fc3c10699 0x3032610c43d029e 0x181a611c5a90b66) (w 0x118c2034a4f949e 0x309e1178598984b 0x1282614c2ed0819 0x23041ae4c2b82ba))) (q (q (w 0xfbc20348c1884e 0x2cae29c8b2a985b 0x2fa2617c1ef0a95 0x12a42644c3187de) (w 0x242e23a890a9867 0xdc420285b30bfd 0x1dc1a24c3586da 0x30e60f6854a986f)) (q (w 0x13a2455c3f31155 0xc6c2e081a311de 0x223430748ef89fa 0x1c4e04087129877) (w 0x175a61ec08d014d 0xab44674c3f84d2 0x310e1c785909883 0xd0a622c46f0809)))) (q (q (q (w 0x5ac2664c4785da 0x312e2b285909893 0xd12626c1a70a35 0x424210806f071a) (w 0x31461768baa989f 0x108a592c3591649 0x2f842624c5387e2 0x31562db8be18992)) (q (w 0x30c262bc3d30699 0x18644674c3181b6 0x12d421e8b1698b3 0x317612486d098b7) (w 0x11ea62fc6130bad 0x11842024c618862 0x7c014812898c7 0x319e21e860498cb))) (q (q (w 0x31a60c280d904bd 0x4a2635c0810255 0xc8c5a441298e26 0x1c4e2e184210846) (w 0x96a5a4c2030ad9 0x892636c185047a 0x6ac19b4225843a 0x1a3a0d5ca5f060a)) (q (w 0x7ec0cc468f8b86 0x2bd252fc4d709b6 0x17844454c6f8a46 0x186c3034c71888e) (w 0x34431b4c73854e 0x111c2c44c758192 0x11541f8890a8b13 0xefc1e4835c9217))))) (q (q (q (q (w 0x2e412b824298ef 0x1c0e381824e84af 0x122a63cc28f0bf5 0x22ea63dc3b302aa) (w 0xdfc18848bb88be 0x1bae1ef86ea98fb 0x25f6033830512f9 0x47a4a4c3b11291)) (q (w 0x102a57dc5cd15f6 0x148425b4a319462 0x3206459841498ff 0x47a641c15f058d) (w 0x16ec12f4c8580c2 0x32261f58be8990f 0xcca586c4a91619 0x1a243634c8b86d2))) (q (q (w 0x32362f089ec8d8f 0x31b2434c44710d1 0xc9214bc265052e 0x22b2647c4e5072a) (w 0xbb42054c918a9e 0x32561b884c49927 0x1522481c28b1205 0x2afa0f7c37b03de)) (q (w 0x1abc3504c97888a 0x180a350c29505ca 0x30c4ec46af88de 0x326e1c684a09933) (w 0x104a64ec36308a1 0x27e04f837f0b3a 0x2e0a64fc0c311d1 0x5941684ca184ea)))) (q (q (q (w 0x2aa61458aa89947 0xbda455c1071155 0xf3c2cc4ca58056 0x11945274ca78a7e) (w 0x32a61f58760949f 0x27b247bc2a711ed 0xdec61749ef93de 0x2fe61f58bf886f7)) (q (w 0xcd247bc61b11ed 0xdbc61a43358b7e 0x30d61358c68985f 0x2bb2353c4590d4d) (w 0x245c54aed8896 0x2b60e980ac9717 0x11f25dcc6191771 0x13aa23cc47906b6))) (q (q (w 0x30d223ec4e70b56 0xe8c1c444e7847e 0xd240148b348713 0x27e605a89f889d7) (w 0x30d621f844506a9 0x2b62487c4a5121d 0x3102634c28d051e 0x16cc5f34c4188d2)) (q (w 0x2f9e30186070dc6 0x11bc079886511b9 0x2f2e5e5890e9957 0x25b2656cc5d07fd) (w 0x20fc37b89911552 0x32be2e7875d113a 0x181c658c1ef0285 0x173c540875c9967)))))) (q (q (q (q (q (w 0x5e60bc8250996b 0x32de0cb80530365 0x12e262fc51118bd 0x1b0c3908cb98356) (w 0x264436f86e50e4e 0x181a65dc4a507be 0x153c4d04cbd86ea 0x32fe1ea84a09343)) (q (w 0x12e2652c3731949 0x20d25f8c25117e2 0xbe242ec11910ba 0x135a260c02b0982) (w 0x330e2528cc1860a 0x104c19983dd10b5 0x1d944bf875b1092 0x15041558606998b))) (q (q (w 0x331e01981988557 0x2ba25b0c26b16c1 0x332608f811d0156 0x1282665c0fb0829) (w 0xf4c2318ccd82c6 0xc2c4a64ccf8c4a 0x20d420980fb19a3 0x3356182841699a7)) (q (w 0x168416b85250969 0x112c4d983fa99af 0x34a66cc84d113a 0x49a069c6290c9a) (w 0x74c0be426b84d6 0x41c06c81268c9b 0xedc1d987f299b7 0x326e64d849a99bb)))) (q (q (q (w 0x111c24288891069 0x7cc0fd857e9113 0x337e41f86dc83f7 0x15ec2bf81d70525) (w 0x223644689ec99c3 0x338e02080450841 0x12dc1b4852711a5 0xc6c4fb4ce58972)) (q (w 0x3fc6404ce78b86 0x33ae07f841499d3 0x1d92676c6bb0621 0x211234ac5cd0d2a) (w 0xf1c1ae4845846e 0xd8c24343c787a2 0x184c2ea4cef8916 0xe844694cf18b82))) (q (q (w 0x2e162e08b8499e7 0x176c67ac5bf0fc1 0x327434486fc99ef 0x1bf62798b0c8d13) (w 0x136a586c66f0331 0x2040e04c9d8612 0x19b40cc4cf98a2a 0xec42bf4cfb8d06)) (q (w 0x33fe036812a99fb 0xb32501c2991405 0xdcc65e4d0182be 0x32f60b9825086e7) (w 0x340e0df801d0375 0x341633f86f90899 0x1cc54380890141 0x7b40f282cc950f))))) (q (q (q (q (w 0x2dae1338b6a9a0f 0x34263ad886b173d 0x1b32685c2ff0825 0x3436182830718ea) (w 0x34a687c0ff10b9 0xb544a640d38156 0xbbc075840c9a23 0x287e0c98a1e9a27)) (q (w 0x1d74321889d1339 0x114192499d8ece 0x34560b981b6864b 0x9744e585bb1485) (w 0x138a4e5c0ed171e 0xc42521c4e5009a 0x47a68bc6cb0d6e 0x216268cc06302a2))) (q (q (w 0x346e43588598bc2 0x46a48ac5511229 0x21ac6744d1d819e 0x15442e8875b1092) (w 0x348632d811a9a3f 0x234a691c5c1170d 0xb6465d4d258a56 0x29260338a489977)) (q (w 0x131a676c63719d9 0xfac631497792ee 0x11841f58bcc9a4f 0x7640ee84b69a53) (w 0x8dc11c8a829a57 0x34be16c890e9a5b 0x34c62f184430bed 0x34ce31f85731985)))) (q (q (q (w 0x6da69ac5af04b5 0x1340d24d3780ce 0x6962aa88d2809b 0x330269cc5ad1835) (w 0x2234382859b0e4e 0x34ee2a883b10916 0x282269ec6350cdd 0x5ac12a4d3f8882)) (q (w 0x1c9c38f8b409a83 0x12943b687730eea 0x350e1828a0c9683 0x1cac41485a11981) (w 0x35164568781110a 0x22326a3c2171225 0xec42424d4982a6 0x353607381269a97))) (q (q (w 0x353e293852511a5 0x26425a0cb410bed 0x27b2457c5f7115e 0xeac2c049439286) (w 0x16843958cc09aa3 0x15444f689430f02 0x5cc1264d53860a 0x355e16c83fe9aab)) (q (w 0x18226acc0c51299 0x8dc1264d5b9412 0x31a66348ad91abb 0x2a026afc55b0c11) (w 0x22e26b0c0cf05b2 0x110c58d4d63815a 0x104a6b3c2d91acb 0x6ca6b4c30507ca))))))) (q (q (q (q (q (q (w 0x2b741de4d6b89aa 0x2b760678cb4877b 0x17da65ac24504f1 0x19c19d4d6d8896) (w 0x35c60fc81b49adf 0x2a2a6b9c27d1089 0x35d6243848b0882 0x17962f2828d0bf1)) (q (w 0x15643414d7791a6 0x35ee14586069af3 0x15ea6bec55119d1 0x2a2c6bfc57f03ae) (w 0x360e222848c9b03 0x2f8a6c2c3df19b1 0x22da6c3c61d08d2 0x19c40cc48b781e2))) (q (q (w 0x9601281429b13 0x1362135c0e504d5 0x15444f68d8b8b36 0x18cc34e82949b1b) (w 0x7e40fe84d89b1f 0x364e0ee85809b23 0x22626a6c15b1a99 0xc8c276489985b2)) (q (w 0x3656068899689db 0x365e02981010235 0xc4401a803d0369 0x34e01d80d29b33) (w 0x21241ef8a2b0826 0x12c26cdc5cf0eb6 0x179c54687530ab2 0x18b434086710162)))) (q (q (q (w 0x21ac6cc86b50d76 0x3fc35444b18076 0x36760ec86849b33 0x2c0616f8b0107f5) (w 0x22b26cfc42d0ea5 0xf7c6694da18706 0xd4c2274cd39092 0x368e2f3875286a7)) (q (w 0x66a11dc2810475 0xa060d981b703e6 0x2f1a6d2c061036d 0xf40d94da78562) (w 0xa8430e8a849b53 0x18142ef86089b57 0x310630c8c409b5b 0x5f40da81c30335))) (q (q (w 0xa020bec2810c9a 0x13541c183550ce2 0x19ac332817c9b5f 0x6d26d8c62d0c6a) (w 0x2e42326c1b30c9a 0x33b26d9c011065e 0x13541404db593da 0x6cc1aa8ce10ce2)) (q (w 0x36de30c88ca99c3 0x1adc05883a70621 0xe0c1aa86cb0c6e 0xec43588ad0bc2) (w 0x13e41e98342874f 0x29bc5b58b689b73 0x1f7413381671b56 0x29be2568a2b01ee))))) (q (q (q (q (w 0x15fc1c185510961 0x18bc3b3867d1456 0x1d6c42484130ec6 0xb6417083df0b9e) (w 0xe7c1ea878d042e 0x36dc30e87d10942 0x1f2c4d587d51202 0x12b45d987a314de)) (q (w 0x39414f8a008963 0x110c1d34a0184ce 0x21242098a2b0962 0xff41b3843d0eb6) (w 0x22741ff82d905c2 0xe9e1ef85cf0eba 0x1b2c330866d02f9 0x14142cc44b18cfe))) (q (q (w 0x19c40be4a6f8a72 0xcbc182817c96d3 0xd54338866712b2 0x36ae0818b9096d7) (w 0x129c366866116d1 0x1d4c21684b0894f 0x129e6d880b1094e 0x12c616d82ff1299)) (q (w 0x1d4c33384d30c99 0xb94058842d0d66 0xec1b38b9112b2 0xb4415087e68d9b) (w 0x18743128826929b 0x25361338167129a 0x204c150861b119d 0x20564a6880f102a)))) (q (q (q (w 0x6dc67082170771 0x24046db87d0929b 0x20543e587c90faa 0x19fc36a894d0f93) (w 0x6cc10784d5151a 0x19f43668017036e 0x1d8c317886b0ece 0x28ac01d8367087a)) (q (w 0x2124209830b060a 0x1b361ef85cf0eb6 0x10b43a984d11519 0x446d989590162) (w 0x21ac182830b0d9a 0x2124209803b06ce 0x28ac1ef85cf0eb6 0x19a4333817c8163))) (q (q (w 0x5f617286ab0d66 0x1f2410a85370af5 0x1ae41888c7d0706 0x83c335866f0da6) (w 0x5f400b81b70502 0xb6c17f84a682fb 0x19f43ad83df02fa 0x173c3b1862f0ece)) (q (w 0x5f601d8367087a 0x2c40be81031b65 0x2124209803b06ce 0x28ac1ef85cf0eb6) (w 0x5c6b583108163 0x1b2c5b586b705b6 0x1d9c33e88ad0706 0x2124209803b10d6)))))) (q (q (q (q (q (w 0x28ac1ef85cf0eb6 0x5f6058844306ce 0x441978da112b1 0x1e8c058844302fa) (w 0xffc1b3886b1766 0x104c3ae889d07fa 0xf7c2e7875b1092 0x65446940b1874e)) (q (w 0xcbc253417d8616 0xf7c41482db05fe 0xe9e01d83671092 0xec61a81030c6d) (w 0x122c0a78a00885b 0x2124209842d06fe 0x1f1c256843d07be 0x1d943868bb30f46))) (q (q (w 0x10b651585cf0eb6 0x10b2253c15b1401 0xec6d5442d85c2 0x56c16344d18826) (w 0xe0c26a8d168cd3 0x83c33482b10c1e 0x4400b81b70366 0x1e8c14f826709a2)) (q (w 0x21ac3e384130076 0x2ecc21683a71092 0x104c3b3867d1456 0xf7c2e7875b1092) (w 0xffc058843f06ce 0x173c3ae889d07fa 0x259416540b187be 0x148410443a78c06)))) (q (q (q (w 0x192a104c6070dc6 0x4c0db442d801a 0x99c49044d1801a 0x192e3ee87a30c3a) (w 0x112c2218daf1159 0x4c0d9803b0fce 0x9140588d9b001a 0x21ac1ef88490826)) (q (w 0x173c3b3867d0eb6 0x83c3258bb31456 0x2c45d98d9b09a2 0x173c3b3867d048a) (w 0x104c00a80d28c97 0x1d6c44e884907f6 0xf7c2e78a2b0eba 0x192c12280b11766))) (q (q (w 0x5b40ea825481a7 0x192c42186828c97 0xe0c2f383548cd3 0x36ca366c60f0c1a) (w 0x9540db85a31a56 0xad4341816d04a2 0x19a656086690d9a 0x19a2369c1d7036d)) (q (w 0x20fc3b386430cfa 0xff41ff836710d6 0x18dc4cb875d113a 0x1d6c42484130076) (w 0x19a651583df0b9e 0x242236aca2b0206 0xa54341824d056a 0x34346d1469f8d3e))))) (q (q (q (q (w 0xf7c16c82d50962 0x34c3e346e38192 0x1f265d987a281a7 0x1f563ef8c590fc5) (w 0x1f5433589ed0335 0xa2c0ea81f30392 0x6dc0d9859f046e 0xb84008825104aa)) (q (w 0x190c33e86d502e2 0x104c01d886b0ece 0xffc515875b1092 0x22741ef83fd087a) (w 0x49240ac5cf0eba 0x2a341aa490182ce 0xa040d9830b09aa 0x19f416f8901009e))) (q (q (w 0x173c3ad886b0ece 0x25b455486f69203 0xf7c0b9890107f6 0x173c3ae883f113a) (w 0x11a43ea49018c3a 0x33b4547894d854e 0xb941a7836106d2 0x1acc06480d10dc6)) (q (w 0xa9c3ea46e398ea 0xad42ac860e8fab 0x10f43ea8ac10d06 0x5b412486e307f6) (w 0x1d8c317875d113a 0x19ac4358901132e 0x31d406480d10c5a 0x2124209803b0186)))) (q (q (q (w 0x3dc1ef85cf0eb6 0xc141404a019456 0xd3c6da432f865e 0x167c19782e5129a) (w 0x18bc3b3867d0dc6 0x21ac48086b30ec6 0x324068862d0cd6 0x104c01d80c318ea)) (q (w 0xf7c2e7875b1092 0x113a197ca2b01ee 0x13545078a8d06d6 0x70c10a81b10336) (w 0x10f43ea8ac10d3e 0x2404500832f07f6 0x1d9c321867d01ee 0x18bc435875d113a))) (q (q (w 0x265c06185f10ec6 0x18b43358c750e02 0x2124209803b01a2 0x28ac1ef85cf0eb6) (w 0x32ba197c8150192 0xcbc3e4444f85b2 0x8e4334432f81a6 0x190c0b982e104a2)) (q (w 0x22741ef83ff0ece 0x1f7234fc5cf0eba 0x22b414a432f865e 0x19b434e828109aa) (w 0x7cc32586830c66 0x9540d981b7046e 0x19f40b8801104a2 0xec43587670c86)))))))) (q (q (q (q (q (q (q (w 0x28ac3ad88490826 0x1d7444e83df07fe 0x1b5636a864b8b9e 0xe0c3658443085d) (w 0x28bc4568cd90292 0x3244cb87e70bc2 0xec3ae86d501a2 0x28ac1ef88490826)) (q (w 0x34c2e7875b10d6 0x19b414040d3865e 0x5260d9868302fa 0x183c0bec1470915) (w 0x20ac41484d515be 0x1b341bf817c865f 0x19ac338868102fb 0x854109832f0502))) (q (q (w 0x210c2228ac10292 0x13440d983fb153a 0x366c00680150026 0x1d7444e87670cfa) (w 0xec43587650e1a 0x17243ad88490826 0x2ecc0588a2b07be 0x9f4306401381a6)) (q (w 0x1a9414a40b18bd2 0x2c42238c350293 0x84c17f86a08427 0x19a411c824f0162) (w 0x1d9c321817102da 0x11141ff88490826 0xf7c1fe84470d3e 0x1d6c435875d113a)))) (q (q (q (w 0x192c33442138b92 0x190c10982510472 0x30d2109c5c90ece 0x1b320bec44502fa) (w 0x121c242814706c2 0x84c63a817d07f6 0x1d94386875d113a 0x2124209803b10d6)) (q (w 0x28ac1ef85c90eb6 0x1b3a009c0d30026 0xbfc18280d38d22 0x854108868282fb) (w 0x112c22186ca8427 0x13461468d5c865f 0x66a1a9c34f06a5 0xbfc18283550ce2))) (q (q (w 0xffc1b38b908c97 0x99c131466987fa 0xa2c6a08a6c8d3f 0x14e462c86190d43) (w 0x14e435088ce8d9b 0xb5418384b08d43 0x105c01a8da88963 0x16c42624417820a)) (q (w 0x1f7430c87e28d9f 0x1b8e27784c48dab 0x1b8a3eac5450315 0x69c00946e38952) (w 0x205613387a28027 0x17f2415c1dd0a65 0x32ca2fec9fb140e 0x21342fe4901854e))))) (q (q (q (q (w 0x241606789048bfb 0x148c2e485fd0eb9 0x22064408cd48bfb 0x1f1c4a6c0cf0f45) (w 0x281e5778a5e9403 0x30ca547c07b0f21 0x129425c4aa989ea 0x2dae06787aa96d3)) (q (w 0x7425c8c5230975 0x27f25d9c21f044e 0x178c2174c3381ee 0xf4c28985968bc7) (w 0x32be2aa857e98b3 0xd52670c0130f6d 0x2a9c6778ba106fe 0x343608880cd0916))) (q (q (w 0x2a6a0c0ff0f49 0xa8451140b5816a 0x10f429084de9447 0x5f60be875289bf) (w 0xa5c28682250381 0x56c3e44297830a 0x28ac07b826a9abb 0x1f1c67087c91aba)) (q (w 0x338616d8d1084d7 0xcea688c5590c15 0x110c0be4d5d86c6 0x1f5a0bec3df0bc2) (w 0x12945804c6b98d6 0x9326b5c83f113a 0x280445f4d9b83b6 0x12c411c817c917f)))) (q (q (q (w 0x15642be417d85b2 0x3444cb832e9b47 0x36ae1ff83fb0192 0x22943d1815b18d5) (w 0x3dc221817d01fe 0xe0c6d585e11b0a 0x104c01d886b115a 0x5f61ef889d1092)) (q (w 0x2c406480d11171 0x5f451383fd18f2 0x104c456803b03fa 0x2274426884910d6) (w 0x1724515875d0eb6 0x4c1ef85e1145e 0x212c209417d84d6 0x56c093484b860a))) (q (q (w 0xffc06188a51173 0x28ac3ae80f7113a 0x4c1ef810f0b92 0x9ac12283df117e) (w 0x141c29c86ce917f 0x186c5f246cf96e2 0xe9e15383a698d7 0x228c43581670c3a)) (q (w 0x10f400985c90eb6 0x2a6c2c17d0fce 0x2a40ad801919fe 0x10fc20984b1054e) (w 0x3dc45187dd1092 0x17245158d850eb6 0x22fc21e801307be 0x1f8a00cc17d0fce)))))) (q (q (q (q (q (w 0x2a63f38b0717ca 0x6841be8b4908f9 0x1f8468b8501122e 0x3622258c2fd0fae) (w 0x239c6c68c3503f2 0x2a42b884b10616 0x49c07180d70016 0x104c01d88a302b6)) (q (w 0x3dc424872710d6 0x10fc2e48a2b0eb6 0xf7c00c8d850fba 0x22fc1b3817d0026) (w 0x30c45c40198f92 0x228c5158a3901ee 0x6448287a30026 0x4c3db83df04d6))) (q (q (w 0x93c0ec817a8027 0x5f61b183328033 0x9ae27f8c8f09d1 0x104a258c6310afd) (w 0x1bcc38688351a1a 0x77456247c987be 0x9f445fc1fd1173 0x20cc45685fb0bee)) (q (w 0x28b2482c5e1088e 0x1b845064a2b8c2a 0x21ac3bb89048dc3 0x111c1fe86df0dce) (w 0x28e627f898c945b 0x2872562c181138d 0x4c3f2487190e2 0x2f962b184e4943b)))) (q (q (q (w 0x2a647c3d90941 0x22044c84cff80da 0x54c5be488187be 0xe2417f8bb49a1b) (w 0x345e30c8b70976b 0x2882508c5511421 0x15140e84a21855a 0x291c4e381d08a8b)) (q (w 0x7040ff82ad18da 0x2e3c53849c7837a 0x3940ae8bf504be 0x33da6c2c40f18db) (w 0x4b407b81b90dd6 0x5ac0ae80e517ea 0x17720dcc7d71b0a 0x28726c2c5110c3e))) (q (q (w 0x26fc4c241b98372 0x249c3bf89049b13 0xf7c4c886e70eee 0x1f5c4d887dd088e) (w 0x6e60dc84ad0fce 0x2d82482c07519fd 0x249e14d81d1047a 0x111c169852113b5)) (q (w 0xa2c3ee84c9098e 0x6145ec8c6d149a 0xf7c20787df0a16 0x276e0dc8a1d01ca) (w 0x98a5eccd1b0ed9 0x6f40ff80e50536 0x61427389050382 0x6e44ed881d0a16))))) (q (q (q (q (w 0xbec1a641b9943a 0x31b6040891c93b7 0x97c0ff804d09d5 0x20428a8cf9037a) (w 0x1365f585bf0b5e 0x2cd41ab838b13b5 0x6e663681b8837b 0x1f8c18286e107fd)) (q (w 0xf7c3eb87e11362 0xdc423f849683ff 0x1c642ff835706b2 0x12e43b7863e89d7) (w 0x6fa31fc4a5060a 0x1394135820300da 0x249c5b0819f0b72 0x18fc3f084ff055a))) (q (q (w 0x26c43ee87e30762 0x317c5b2840f0fae 0x285c47d8a2484d7 0x1b865a884b88c7f) (w 0x28840b5817f04d5 0x1392135ca1d0372 0x227c4c848fb8a9e 0x264444f8d4a924f)) (q (w 0x9ac15688c493b7 0x9ae3ef80e50372 0x24144e3c185138d 0x2874135850b09ce) (w 0x394094426b8372 0x2cd40de83290096 0x16bc4e3804d0306 0x14545f580811416)))) (q (q (q (w 0x103c1fa81b904d6 0x15446a2404b943a 0x1f9c3eb87e30fc2 0x176c28884ff009b) (w 0x33da0dcca1d0253 0xffc36f88491052 0x14443eb83df05b2 0x97c06187df009a)) (q (w 0x28740dc85af0b7e 0x6f64038da28373 0x334a135cd210de9 0x33438d844b0886) (w 0x2eb425c86e10202 0x1e8c3f084a50dd6 0x16fc0b582d907be 0x6e450e81290fce))) (q (q (w 0x4a63ef87d70096 0x18fa0dccbed18bd 0x34ca273c0c3055a 0x1b7c37287270d86) (w 0x1f8c2738bbb07fe 0x1f8425283050372 0xb641ef86151472 0x144430985dc8373)) (q (w 0x1f8427f8cf689cf 0x212c08a81fe8dc3 0x1f8c37084cf1a76 0x1e8c0dc87dd09ce) (w 0x12c50e82d907be 0x4a63ef87d70252 0x13242638029131d 0x16ac2d7825f0053))))))) (q (q (q (q (q (q (w 0x142c0c285db0373 0x4a650e83f50252 0x287409486231125 0xd5c17d883a83ff) (w 0x11f41018b4911be 0x1c40d08917063e 0x12e02587a28407 0x26144db87c90eed)) (q (w 0x1f7c1ef87e312e2 0x2312273c5e1088e 0x30fc51680c3053e 0x1f9c3ee84e70c42) (w 0x5fc0e844e787be 0xa6c12e8263047a 0x4a428a84e68537 0x139e02581ff143a))) (q (q (w 0x18d43f08b0d1b19 0x317c01782030fc6 0xa6c462800b03e2 0xfd4156883111ae) (w 0x1cbc0618515034e 0x137a0f8c7c90f0a 0x18045e8816b0186 0x16a469a88c5094a)) (q (w 0x28e42eb82a11022 0x7c2101c80f0c2e 0x2aaa0f8c0c7019a 0x10f4164814f0562) (w 0x29fc301822f1192 0xa8430b85d70b52 0x139c101851503e2 0x14541ef81ff0096)))) (q (q (q (w 0x3492025ca1d0252 0x16bc1c341f18a52 0x3720ffc18504be 0x7fc14b807100f2) (w 0x12e0258a1d0252 0x115c06ec46706b9 0x7fe50a83fa8253 0x7fc373859b13a9)) (q (w 0x1f1a0ffc52307f6 0x166c672404b8096 0xa5e62d83fa8407 0x4c025826d0fc9) (w 0x1d7c632404b8f8e 0x1bb444e8cac84db 0xb641ef8cd50dd6 0x92425c429b894a))) (q (q (w 0x227441f86d107fe 0xd341c58328870f 0x153c23e43298692 0x137e00b8a8088af) (w 0x20a2273c3df0a79 0x14f61ef82d9111e 0x2874370c6230fb9 0xad42ab88d28dd7)) (q (w 0x269c41986091582 0x110c42687850e5f 0x27f437686f30896 0x1d7e2f080cf106a) (w 0x1f26225844311a5 0x1d7a418c50b0bb5 0xa2c544475f81fe 0x7fe16c81fe9077))))) (q (q (q (q (w 0x17da464cac90a65 0x1e142f088ad0ae6 0x222437686f3109a 0x241622380f7106a) (w 0x245e09189ad151d 0x31c4446855719d9 0x33740aa8105114e 0x111c1ef89ad122e)) (q (w 0x324068815b0bc2 0x15cc4db48a78186 0x111c1ef85e1115a 0x22744358707090a) (w 0x1f8a4c7c3fd0dbe 0x1bac50e8621120a 0xec41db8916920b 0x2df444480c3029e))) (q (q (w 0x222622383df13fa 0x1c145cd886b1921 0x7fc6a5804d0fbe 0x13622383df0656) (w 0x245e22383df131d 0x9cc444804d114e 0x1bac50e86210096 0x18843f189050f46)) (q (w 0x2242026c7e7143a 0x354c18288290b36 0x1c1c54c48898aa2 0x111c1fe889d1123) (w 0x1343f380cf07be 0x12d2026c6eb0096 0xb6414d88810be6 0x3354376883f094a)))) (q (q (q (w 0x227c242429b87be 0xf3c25046eb87fa 0x12142a78b98913f 0x229e2f088ad0bee) (w 0x224a482c2771b09 0x263e3d1827784ee 0x1e8a4dbc50b0bad 0x1f843ee84ff180a)) (q (w 0x30c02789b4938f 0x1e8c0b38bf70256 0xc1416c827307be 0x1f744e3829b01ee) (w 0x271e0bb88d28537 0x12c009829b112d 0xa6e50e8273009a 0x229a44bc44703fd))) (q (q (w 0x1c1c3738777045e 0x264436f886b113a 0x1343f183df088e 0xa6e1ef829b112e) (w 0x1e9213bc2770fad 0x9cc14d82771126 0x177213bca1d009a 0x1f8a14dc2730a22)) (q (w 0x2874026829b0ebe 0x94a13bc04b04ee 0x263c3eb429b82d6 0x1d7e28585dc8dcf) (w 0x2874139804d0fbe 0x2172026c7e704ee 0xc34668427782a6 0x115e17e84568eef)))))) (q (q (q (q (q (w 0x94e47e85a304a5 0x363a453c4690939 0x263e13e81d983b2 0x13650e86170099) (w 0x1b324c8ca390fc1 0xff416989b1087a 0x1b36479889d07fe 0x20fc1c385df052d)) (q (w 0x18c42454297913a 0xb6414b43878af6 0x22240544297894a 0x28e43f085f107be) (w 0x171c0d388870f46 0x2a602686e7009a 0x2dca318c04d1129 0x89440c82c90aa2))) (q (q (w 0x16a42f68c5f136e 0xff421e82a70c06 0x227414b872d0f0a 0x104c37686f10de6) (w 0x18c418280cf07be 0x264402680a90096 0x2392026c273009a 0xa9c51540a98402)) (q (w 0x18c65b285a9044b 0x1b9e0b982d911f1 0x221e0b988b107f9 0x2256303852112d9) (w 0x1f5a458c98d0fc1 0x26463f0898d9802 0xec421e89270909 0x13dc0ad87e31966)))) (q (q (q (w 0x9d445887e1054e 0xf7c4c880c3095a 0x1f8427887de924f 0x9d44588927136f) (w 0x9d431887dd0f46 0x19452546318f46 0x27561d98a52924f 0x27543c78a971945)) (q (w 0x148414586010bda 0x9d40b9896d04a6 0x1c8436186e90c86 0x94e16c83ff0dca) (w 0x122c21e814f074d 0x13dc3e183b11a96 0x21ac38382530f82 0xb641ff86df113a))) (q (q (w 0x264413a88b107be 0x9d44db88b084a7 0x13dc2818816874f 0x94e12983a69163) (w 0x16fc1d3cb650fb9 0x9d431882530fc2 0xd72129c04d0f46 0x11c42b58479073a)) (q (w 0xd0403e809708ba 0x2e3c6598201067a 0x56c28782cb025a 0x177415387d71242) (w 0xa5c376409784ea 0x103c25680971052 0x120406184cf07be 0x25c28487d6852f))))) (q (q (q (q (w 0x133c13a840f0bba 0x28ec3f140978902 0xcf62d482a70fbe 0xd063ef85030fc5) (w 0x222419ec33d0bae 0x9d41ef8297012e 0xa5e06182530f46 0x8962d482250fb9)) (q (w 0x9d414b83a7874e 0x10f461942978f46 0x80403788e50256 0x38c06b82cb0016) (w 0xa9c3eb892102b6 0x1f7a04bc09704ea 0xcf2100c7d70a12 0xf7c04b88890a7a))) (q (q (w 0xa5c12987a304ea 0x25c13a83a6812f 0x191c3e340978f46 0x1f5c28485dc84a7) (w 0xa9c650827504a6 0x94e04b804d0f46 0x9a415088c51705 0xf7c4ed42978f42)) (q (w 0x10f40ad8cb2867b 0x1f2c3e687d1067a 0x98c3b88bfa867b 0xcf613a833d1446) (w 0x1f3c1d3c2d90c7d 0x32e2238c4f71162 0x1bc441f86c30e5a 0x26ac20984a50dda)))) (q (q (q (w 0xcac1ef87b50f9a 0xe9c3ef4479860a 0xf7c19e847108f2 0xcf613a8b650bae) (w 0x98c5fd84bf11a1 0x1f3c44487d0874f 0xcf45ca84f1074e 0xa9c13a85d707be)) (q (w 0xe9e46287c6867b 0x1f1a19ec33d04ea 0xa5c19e84718542 0xcf607287c6852f) (w 0x13412982970f46 0x269204bc617012e 0x3fc13b425382ae 0xa5e04b80cf04ef))) (q (q (w 0x166223cc1571909 0x9a42ec453d87ae 0xa5c2b5c6170f8e 0x18fe2d188fc8c63) (w 0x1f5c0b986478dce 0x33c1ef87df1362 0x1dc613588348dcf 0xa040db866d0425)) (q (w 0x1f3630b85d48f6b 0x1f3427e84f10dcd 0xb6432346e78f6e 0xf543c7464782e6) (w 0x13c03082fd068a 0x84a1eac771174a 0x190c0db8857046e 0x3fc1ea48b18cfa)))))))))) (q (q (q (q (q (w 0x12942a888fd05a6 0x1f8410087e302e6 0x1f7419580cf07be 0x1b9c30b85d50a1e) (w 0x191e32387d687ab 0x5ac66084a30991 0x265c3f188b10aa2 0x40407d86cd0e5a)) (q (w 0x1bb437882d305b6 0x104c42587710dea 0x19c18280cf07be 0x9ac66a46cd8fae) (w 0x18446b98a8284d7 0x1e142a8816d09ba 0xd0432188b10e5a 0x1b3437a86f10de6))) (q (q (w 0xb6c4cb87df0826 0x3ec0808305136a 0x33c3eb806704d6 0xf5432387e107be) (w 0x1b9c06783df0fba 0x9a43e3426b8f6e 0x18c4135856a87ab 0x9da026c097009a)) (q (w 0x1f1c1508bfd0186 0xa5c02680970b5e 0x25c112804c812f 0x25e0a7849e809b) (w 0x1b9432187210db9 0x240c36e42258dd2 0x14242ea426b84aa 0xa5e17d834684ef)))) (q (q (q (w 0x28722b5c5610b2d 0x155c101404d809a 0x2b04307860d0ab2 0x13143ea84c88407) (w 0xbc40c484c88c23 0x12602484e88c63 0xbac1ae83c10b31 0x16c426285eb0456)) (q (w 0x191e29c8a3b1656 0x3632366c7070909 0x32d236ec72710d6 0x3fc4e446e5834e) (w 0x191e28286468dcf 0x19a23eac3d314dd 0x158c14e46698472 0x2cac115484b8b22))) (q (q (w 0x22c6175895e8457 0x180a2b5c3c10ad5 0x158c0e848c588ba 0x15042d885ed066a) (w 0x240e2a081d091a3 0x175222bc19308ad 0x13bc5c9495f8a06 0x15162f685449323)) (q (w 0x1c624d2c0530239 0x151430349ab86e2 0x17fa2a2c29d0c06 0x15c33d49ab9356) (w 0x26d623485448cf7 0x9320d2c5530349 0x38c4e149b782da 0x27262e08b649387))))) (q (q (q (w 0x329a37ec5c30df9 0x187c5e449db8c32 0x1f5630c87d4942b 0x33aa50bc1d715c5) (w 0x13dc4684a1d87ca 0x1f563ea8bb891a3 0x192a510c3a31769 0xab446b464b860e)) (q (w 0x11bc2bc825c9447 0x1522512c2ad01e6 0xbe430181ed1186 0xdd42ee84bd179a) (w 0x11842ff85ad080a 0x7b630a85d90b52 0x3432461c165150d 0x18546004a2b81fe))) (q (w 0x28ee1c584e2945b 0x180c30385ed1205 0xf042b285969207 0x17ac22a84ea9497) (w 0x14df 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8412530502476195242009),(9,8120885333),(12,6247705145132758223095811149037572),(17,125355601207437),(18,8117454704923626340485),(20,70126147164364328548991125),(27,959367887847833774),(36,74357498236005667501695111),(37,92914571714612),(38,16979255381),(65,122060220710935),(66,1022576255403432186992226877477),(75,1153045214564843553),(79,945892588104166460805685567520),(84,9445872497404113551537),(86,14021128846212858257453),(88,25636085819),(90,83023128215684),(94,12081062043),(105,3763586205431351590988),(106,114861087508179586625601596),(110,123709890969806),(148,15101305038),(164,1842040421409570860),(183,66526963793952),(188,11363649242107861958661),(190,12101482989454908506180),(195,8892375604550803300525),(209,74357498236005667501834374),(210,34156250045217882449068076),(212,911232080909486138256526188585),(213,7261914757906635710466344683380773),(215,12101501004952929615880),(220,611612505554079163135789801636),(222,14094969864054763257903),(228,216057927548972),(236,558479892791279653),(239,1318928),(240,77380587534759446472622240),(243,828761849185280148),(246,1139547610023633080),(247,131957302001805),(248,37783101318059662709833774),(253,1657386790648406055),(255,37783101282031965672456265),(256,136904834842696),(257,115465550363939856655564836),(258,1153024870445277344),(260,7221171720672784290419942993207364),(265,1783487578738401321),(274,12581165902558564524052),(277,9445872508951535780017),(285,1819488887564034066),(297,10330613552982870114321),(299,102266997989525),(309,59156893428488453847937601113900220436),(310,963878634501906565),(315,1153058410315161801),(319,229256563884124),(320,89471357796387604540751878),(322,3137817),(323,136904768676024),(324,1108009767241474203),(328,1711436584052031547),(329,37480722248671019093557292),(331,4706083592785844875715963922743428),(332,1548462),(333,11363937476332505939988),(334,16980091054),(337,563012083076882480),(341,9445872508950931742893),(343,16980353230),(402,963883583378350217),(404,70126184003803232857030790),(407,1783494178157273166),(410,9187550532977523703905),(414,10268876852),(416,136904834941028),(425,1567320846489067599),(426,224306412503116),(441,1153060606586691772),(445,138554573168781),(450,1022653937483565694363330273350),(451,4169459615997507534880),(452,1860048774350102601),(467,1112492474402766900),(471,12986944727638081798161),(478,33853465129440271045066768),(483,123709689569425),(485,132505782591689),(490,16711622708),(500,11879186448),(523,103374078441400680801665031),(528,122060220711062),(531,1013428127551529110),(534,1333088032240345093),(535,15385134047211947704346),(551,5192923292768438699446070352977961),(555,1044962114592628775),(568,16980090932),(572,10330613552982870097937),(574,1071984270166769830),(595,1026941673467609241),(599,12101501001654058819601),(600,1589832798251384880),(601,1711436585461653596),(608,1049450876786745509),(616,1387177408666705956),(623,126033652911562739270451205),(624,7674638263316085088398),(627,3800484193329906098249),(629,633901773896658352168423358678),(630,74357719596934553157288071),(670,77380144848956864083656849),(674,1153060608197492910),(675,71637304344289428509073540),(693,77380144830941916221218992),(700,120960574709908),(708,15385147560759206117436),(723,1945622115810689074),(745,544961945942654984),(753,15385147558010829815834),(754,1711436585125765173),(766,455616643811156765432519368796),(776,626467786025566774630070681732),(788,213856219611140),(789,3481897),(790,216055242866692),(791,3481969),(792,8560320698774204096645),(793,213858904293420),(794,222652312633348),(795,224851335888900),(796,1603340847750471748),(797,15384967400829044949012),(798,1261061223655587848),(799,30528513261094473547677716),(800,1130506872711053460),(801,3547445),(802,1711436584052031539),(803,9445872508951535886524),(804,1531274456948449300),(805,27204041017111690512547879),(806,732948758531360015135107252228),(807,10920927381589449711621),(810,2892057),(812,3514649),(813,3547417),(814,3350811),(815,3547423),(817,3252517),(819,3350821),(820,56494218272293882079840806851290644484),(822,3252519),(824,3350823),(827,1337631218984419376),(828,1261096412188450836),(829,99136086609449551411879943),(830,3547433),(831,213861052039244),(832,216060075294796),(833,217707194990636),(834,222105241501740),(835,224854020571180),(836,37480131907821365780660300),(839,1040449725718405270),(840,222657145061452),(842,544979540276461636),(845,14056905428455328612372),(847,846776246755074196),(848,6247616059698279057990599152410644),(850,3350845),(851,9445872508950864896200),(852,544953148775776276),(854,3252549),(855,1153060609606721724),(856,3318085),(859,3252551),(860,3318087),(864,4169450589554852831249),(865,3481929),(866,99136086609449551411879961),(867,27204004159657838140555282),(868,218259904036963),(869,217709342736460),(870,228704928890960),(871,77380587593330983257538729),(872,1878068121400131634),(873,10920963408737201324040),(874,141304223629408),(876,3318097),(877,3318109),(878,227056735281190),(880,17249017952),(881,1085497268072390852),(882,1116994422614433833),(883,27808503967456346931142676),(885,3579082728200118861844),(887,1153060608667197628),(889,3514711),(891,15385039458423552778281),(894,1071983720276877513),(895,9335065928324669931654),(897,762589200042650530362150666244),(902,3514721),(903,762589200042650530363560067078),(905,1040453574142902404),(906,107605761626495690752827428),(907,4612194980714644938793),(908,77380587633869427754893516),(910,15385071001765033975876),(911,3449189),(912,3481957),(915,3383655),(917,3449191),(918,3481959),(919,945901042579129439504902488117),(921,77380587588826833874493588),(922,14610325770565971460142),(925,77380587588826834210037908),(926,33854018585810625662386222),(928,544968543817842708),(933,1697919189174059056),(934,851279296895164548),(935,136904701681848),(936,3023129),(937,1860053722890649650),(938,14648255073431599628292),(939,1080990366486618164),(940,117112149426308),(943,1153058409173942441),(944,1139534415078768788),(948,34156139337704901708029969),(949,1391671665264181284),(951,2924873),(952,3210116288539160379400),(955,31133160660864922755940356),(957,8744680032226770059404),(958,193528878342176),(986,732894659174746258372007362566),(991,1607807609510068232),(996,37782363340203724858834988),(998,139104933036264),(1002,626470506219336877185846263984),(1027,210014908588079),(1034,12416622616),(1044,1540287703248683081),(1045,13429734148748914294845),(1046,1139548160517644476),(1047,3579082699059235029000),(1048,1121531562514907305),(1049,25636610110),(1050,188022327517206),(1051,114860497212369227316109380),(1052,25636266046),(1053,828759099197349949),(1054,110511187443849),(1055,3416421),(1056,3210048738393241862152),(1057,25635987503),(1058,11363577188362718978073),(1059,12148162713),(1060,3383639),(1061,633901773564598946642567602352),(1062,3416445),(1063,3121505),(1064,4612235516962065317968),(1065,4612235516962065317920),(1066,4612235513113774497824),(1067,11363577184513824161817),(1068,1720443784716410942),(1069,990909030103941189),(1070,3210116292387652419604),(1071,188022327238678),(1072,117107988676740),(1073,120960574963846),(1074,138003474981012),(1075,9445872506202152935572),(1076,12544348973408069525524),(1077,3383679),(1078,3137917),(1079,968391031363379333),(1080,13614260143428863828028),(1081,4612194984565821636688),(1082,188022327394329),(1083,141303955292256),(1084,1612349146651205702),(1085,3137657),(1086,990909030104211609),(1087,66526963695648),(1088,31133566511758590756855830),(1089,140754200363161),(1090,3449175),(1091,250091696365813768841123405844),(1092,508963388580839497),(1093,549499634189041696),(1094,4501514517374382506016),(1095,1544781406935744532),(1096,228704928890905),(1097,1153058407294894249),(1098,7221171720672784290375957158993961),(1099,37783101282034714451525705),(1100,13134536690778379984932),(1101,27716960366),(1102,3416405),(1103,9445818456959310471328),(1104,8707894651363880632489),(1105,12416393256),(1106,12415467544),(1107,9445872500154973159584),(1108,74357498236005668642955430),(1109,1040449724912705683),(1110,25636610158),(1111,309521886043794948981476966473),(1112,9335097462319832735945),(1113,25636487251),(1114,968384434159108228),(1115,125908847075461),(1116,490925898380771374),(1117,1013427028241260745),(1118,3407993),(1119,4095668111361614233652),(1120,8302003219252859027591),(1121,6862968002277859770501),(1122,1153060609606770876),(1123,117111747322004),(1124,33853944789819433645621292),(1125,9445818456959310438560),(1126,549501284194312233),(1127,9445872508951536042172),(1128,76473819477679111768170593),(1129,3320765255823988736044),(1130,140754200223928),(1131,103366442524819),(1132,959370087072440467),(1133,117110136283270),(1134,1153060609606779061),(1135,131957436063918),(1136,120960709206164),(1137,8412562077158187901096),(1138,9445872497403912134830),(1139,210014305050686),(1140,139102516822164),(1141,121510666346702),(1142,14832804046),(1143,9187519004480523280552),(1144,105015844151461),(1145,3416373),(1146,9445872508950931939516),(1147,16980517069),(1148,25692699239112873404039188),(1149,9076843046387410321519),(1150,30528992889958886600376340),(1151,9297843613625530097688),(1152,77380587588826833874059412),(1153,9445872508950931800238),(1154,1121528813467279513),(1155,25636331582),(1156,25636094003),(1157,1139534415481462938),(1158,10268876934),(1159,13134545706772720951337),(1160,1531270607113969684),(1161,563012083210911792),(1162,4612194981816908103728),(1163,4612194978517433884692),(1164,1153060609606820021),(1165,194069641281558),(1166,12147957896),(1167,8892235968219517862024),(1168,1153060605177233561),(1169,89464237222577360865640473),(1170,563017031751532604),(1171,12101573059248096878609),(1172,959350843269759108),(1173,117108257235078),(1174,208915598770236),(1175,1711489367120257146),(1176,136901614051380),(1177,4868332964281059952614886513688712),(1178,27808430103891370167140360),(1179,828750302635163781),(1180,210562987032656),(1181,8560320698775009566884),(1182,15975263202941212065817),(1183,1387154318989631508),(1184,29319845686892426971840520),(1185,4501514517373711433798),(1186,3449161),(1187,3579028678406580731912),(1188,34155733486834876428845064),(1189,3579028678406714949640),(1190,83568588398613),(1191,8449455563656137965702),(1192,95668719894569),(1193,76171182117838041390874820),(1194,4612235510914415558688),(1195,37783433305410893599178784),(1196,30226466255621554296102916),(1197,3088713),(1198,1535771458297954312),(1199,1153058410315260133),(1200,549492487027671072),(1201,29319845686869884097691656),(1202,25637642431),(1203,10920927384338698674214),(1204,208915598770268),(1205,9335160511064878760114),(1206,13134568224770857803817),(1207,1153025970023956541),(1208,131956697178221),(1209,12987016787981905764384),(1210,633901471333153050184327495884),(1211,71335183677961894102401192),(1212,8560320698775009263749),(1213,391851652635893768),(1214,3800466176181677662233),(1215,3514697),(1216,140754200363239),(1217,1121528813937500375),(1218,14020088513050473963612),(1219,12101424440460527869977),(1220,10921269684298993442854),(1221,1585329197751205905),(1222,140754200354888),(1223,558480992504234021),(1224,1085497268072390820),(1225,136901614182452),(1226,33854018585804027250196524),(1227,218254266122244),(1228,1873515038850056200),(1229,1531274456545517588),(1230,13909259409475521249300),(1231,633901471333153050184327233708),(1232,9445818460804647608401),(1233,126035128889805808591347780),(1234,10330361346455935041543),(1235,14020088513050473570349),(1236,12101392913613734617113),(1237,77380587633869427754893521),(1238,9187383865151929393300),(1239,1261096416483418132),(1240,125357748035653),(1241,14020088513049064480837),(1242,1153060608197533870),(1243,11363464594523139973161),(1244,1711436585126035539),(1245,210019539697774),(1246,7674566190327542120488),(1247,1603349094557589572),(1248,900799097895395409),(1249,8117414157133347430533),(1250,193520556703769),(1251,250091091644622525645818544165),(1252,1139547610023649464),(1253,7859159753297432412313),(1254,10330505466592283009046),(1255,10330415389651463372805),(1256,10920927384338228887560),(1257,1121531562716209305),(1258,12101501001654058950673),(1259,1531291498975887380),(1260,120960574455877),(1261,9335137996365679403184),(1262,118211795779732),(1263,139104999973045),(1264,14315051745353585434628),(1265,210014103388219),(1266,10920801280799883444249),(1267,1540287703248609305),(1268,1612349146651058246),(1269,15237506057473788264470),(1270,210014909112423),(1271,197370525392999),(1272,136904298913976),(1273,3121509),(1274,9076811512392852299974),(1275,1108009218089869510),(1276,1108003719121903763),(1277,15385147566807594008612),(1278,414379000178327572),(1279,1062975421308764229),(1280,98966247743509),(1281,1153045212014444718),(1282,9445818456958974943392),(1283,108209708004949294739423255),(1284,4095641104608263618604),(1285,136904701452472),(1286,1612350795918647366),(1287,1657386792527913008),(1288,1612356294147891270),(1289,9445872500153832251552),(1290,9187564039927510933664),(1291,37480832969660160073408558),(1292,1153045213625295008),(1293,1153045214363574432),(1294,188022595969049),(1295,9076870067985173766183),(1296,508954591950872584),(1297,139100570427539),(1298,139102516609205),(1299,68727597662268),(1300,66526292623382),(1301,436899747228958745),(1302,1139547610426384585),(1303,8389599294),(1304,881479806750528373025441333284),(1305,846777897163235461),(1306,9076843046387410583663),(1307,846777897162416149),(1308,1153058409308160169),(1309,74357719601440902302277839),(1310,1080990368634101844),(1311,9076843046387410083975),(1312,3136320334185749331972),(1313,9076870068535266394247),(1314,563012082741149744),(1315,1022420481855627428),(1316,12101951365465422241817),(1317,77380144830928721678827695),(1318,1022418282630906004),(1319,9445872500153832145056),(1320,8892371100950437871782),(1321,12101424440460393652241),(1322,1153022670414536765),(1323,1612349146651205670),(1324,8560329696077853819015),(1325,8117414159882596286597),(1326,1612345298226036774),(1327,108209708004949294739423238),(1328,14094452003978718593133),(1329,8855121781692070961176),(1330,8855391997672062066729),(1331,9076870068535266418886),(1332,959382179284066437),(1333,9113650940298956841093),(1334,77380587570812985120686244),(1335,77380587588826834210087126),(1336,963869838073323654),(1337,140754200363223),(1338,1121528813467541688),(1339,12101573072442572177416),(1340,1032498819066746063026261762116),(1341,1080994217999302821),(1342,9445818436615929069713),(1345,31131979875570177766735876),(1346,633901773084911518939671339176),(1349,1837530776884428881),(1350,25636487259),(1352,13577312605488041033805),(1353,13134644792563942072388),(1354,1711436585461653564),(1355,12483698704),(1356,193520556802073),(1357,563003285909782560),(1358,1531277205727518788),(1359,1841985993033531396),(1360,15090697706921468829704),(1361,4464621025927622893593),(1362,1261054627055607827),(1363,1585320401255964704),(1364,1040457421158686884),(1366,1333140809469730852),(1367,1153060607593251003),(1368,66526963793945),(1369,4575211414528975290444),(1370,120960574963893),(1371,139102516822197),(1372,1139527817807634633),(1373,945897420524478472483735715920),(1374,99135643833552435346219033),(1375,12987016787981905797152),(1376,3129403),(1377,14647975849153043628057),(1378,9335097462319832473769),(1379,37480832969667857997201452),(1381,120960574963733),(1382,120960709206197),(1383,1153024870512328767),(1384,564567156693471051244407005344),(1385,981902929958609095),(1386,2941049),(1387,167679415926828),(1388,4132331908230449299472),(1389,7140101456226975225653219201122329),(1390,4464494909193460293657),(1391,33853243727977340482420752),(1392,1040453574143393993),(1394,178671847522308),(1395,25390246441303524050518020),(1396,25390246441303524251942918),(1397,33853944789827131569438764),(1398,1878069770868924493),(1399,1612345298024325127),(1400,1612345298225864751),(1401,563003285909766176),(1402,544994935318528068),(1403,544994935452770340),(1404,841829755485587614731245502468),(1405,544953148775759880),(1406,544953148775776264),(1407,11953868506667541897220),(1408,107606942186589563183054925),(1409,1603340847884836932),(1410,17249050736),(1411,17247993968),(1412,1603336998922854436),(1413,1044945627757215825),(1415,9445872497403442266260),(1416,1612345298225651719),(1417,990910129817288852),(1418,1603406269162233892),(1419,1153060609606778989),(1420,13208332681418425835527),(1421,1531274456948449348),(1422,34156213124709237045723168),(1423,1040453574143418569),(1424,122060220317767),(1425,1153022671488278589),(1426,15034212557),(1427,8560329699926614810760),(1428,8412674679794329354372),(1430,8560226109437932347527),(1431,3579028655863706583048),(1432,138544975421525),(1433,8560221605838304977032),(1434,70126110207819738898301060),(1435,8892375589155761168519),(1436,1044949476249747589),(1437,70126110207823587592184006),(1438,959382182505652371),(1439,3579082728200118468628),(1440,2535603291982257610035363467460649),(1441,563012082741321769),(1442,1134969235417374761),(1443,1135039062929604649),(1445,1067478469435760772),(1446,12027664488512367419431),(1447,13466573575556983988228),(1449,1612345298024800335),(1450,108211847827261846859669536),(1451,12544240884268098854917),(1452,66526963794000),(1453,136905372795064),(1454,136905372541112),(1455,1585320400047513617),(1457,9445746397715132653728),(1459,905307647540011140),(1460,1603338098971279396),(1461,8412399899736201928725),(1462,9335178533710866424028),(1463,1139534415078654100),(1464,9445872513900143747292),(1466,5192923331761425261500518847054021),(1467,1914091971422060592),(1468,108311694352518),(1469,31133418915284153847250952),(1471,1603411766250586180),(1472,544997683828957216),(1473,139104933036216),(1474,1139547611097391288),(1475,1121531562515046584),(1476,609136020496080754009288392838),(1477,9187514494832574906515),(1478,13208377720165357969481),(1479,828750302635262087),(1480,13134644792563807584292),(1483,1108003720128938134),(1485,1121527164602982497),(1486,139104932782264),(1487,210014909112399),(1488,1842020078028251140),(1489,846778190912226228570169745412),(1491,161084493905996),(1492,8560329699926614810820),(1493,120960709206212),(1495,1031445275242807497),(1496,12101573059248096747537),(1497,132503634845865),(1499,9445872506202488479932),(1502,12544240884268099248148),(1503,1603340847884836900),(1504,12147925126),(1505,4612122917624860639254),(1506,67078330368062),(1507,68727597809726),(1509,4464575992129231691817),(1510,120960574963845),(1511,828755250907390085),(1513,193521630584849),(1514,9445818456959444811977),(1515,120960574890117),(1516,1715940185089040446),(1517,8781695141208057897161),(1518,544975691784421384),(1519,1040449725517054102),(1520,70126147164355531113824388),(1521,140754468831452),(1522,74357830281905344559308966),(1523,633901773121805020831254225044),(1524,1031441426750709908),(1527,9445746397715132317841),(1528,30528992813381748808515604),(1529,1108003719927685270),(1530,1013411081497002132),(1532,1121518367436087446),(1534,1121499673456427156),(1535,140754200223897),(1536,140754200355017),(1537,117112082899092),(1538,136904768757913),(1539,140754200436967),(1540,140754200355045),(1541,1013427027905642644),(1542,1108007568553951367),(1543,1080994217999245484),(1544,1121518367436087431),(1545,9335137996365948010660),(1546,9335137999112780685444),(1547,1139528917520589001),(1548,1585329197751148561),(1549,139102516822169),(1550,139102651064473),(1551,8892375592454497796232),(1552,193528878866529),(1553,138003609215111),(1554,123709354033300),(1555,9445818463007429755049),(1556,1031445275242733716),(1557,1153045214430625945),(1558,120960574455955),(1559,1153060607123661005),(1560,1031441426146336915),(1562,1837521980522930254),(1563,7674750867053080682629),(1564,1135039063399170237),(1565,495449290693918752),(1566,7674768869354546274440),(1568,1139543212245655733),(1569,77380144848956864620781744),(1570,139102516822212),(1571,8560320691627848442054),(1572,1062977070777794597),(1573,77380144848956864486310063),(1574,9150634525732254580777),(1575,64987400661665223802036359),(1576,1031445275377049801),(1577,1108007568822427798),(1578,70126147096801536703266948),(1579,8892375602350102446216),(1580,77380144857960215047700649),(1582,126035018141776923609833493),(1583,9335174032860353331369),(1584,123160269398222),(1585,1139534415078768836),(1586,887310291930628229),(1587,1139548160517439581),(1588,6247291676786414360427581743071248),(1589,1139543209225298073),(1591,4612231016111485501508),(1593,139104396083420),(1594,1842018980395655174),(1595,123709689569481),(1596,14020088513049064284205),(1597,193520556646417),(1598,12027736547755672788998),(1599,1603411766250586148),(1600,1720563081526566934),(1601,855787295642878097),(1603,950360688592978068),(1604,1031442526463664276),(1605,12101555048698482335814),(1606,210015110439015),(1607,9445818456959310102673),(1608,25637544061),(1609,8449599694789079015572),(1610,8560320698774741164228),(1611,12987016787981436035104),(1612,120960573808661),(1613,1153045214430617760),(1614,13208332681418627137543),(1615,139102516822037),(1616,139104933036185),(1618,995412079304810661),(1620,1139534415213011092),(1621,140754468642997),(1623,13577312601638340788271),(1624,72544293960510362747142292),(1625,633901773527669423098173849748),(1627,10920936384940078211079),(1629,31133566511758590756855849),(1630,11363649242107862130708),(1631,9445746396615218036881),(1633,13208364209366677250121),(1634,933473288400235087857793441862),(1635,1324083581899038729),(1636,5679282685921314877181950060199942),(1637,1540278906819649555),(1638,140752589652176),(1639,132506252386505),(1642,12618036865013211799574),(1643,13134590742770001485897),(1644,15385147574503101579341),(1645,7932928713543084351635),(1646,1080973868241920017),(1647,126041880375618785197236244),(1648,27203967239142594794635270),(1649,122060220211335),(1650,7220817623877866079342033702862884),(1651,1040455223679312073),(1652,1720563081526566937),(1653,188022327492633),(1654,30830486416546749686530052),(1655,193520556679200),(1656,1139547611097530583),(1657,240187571441019956135555612716),(1658,16712130662),(1659,136904768421990),(1661,2140029502325107515398),(1662,13577312605487772540976),(1664,1153025970829394065),(1665,8560118009301034123397),(1666,3542193746401240399948),(1667,1153051809486839968),(1668,207266130042959),(1669,1540278906820091977),(1671,391859898973102100),(1672,1720442135448633391),(1673,990909029500002437),(1674,10920927384338698674184),(1675,9335178533710396661980),(1676,1261048029516038161),(1678,10330559516384411435016),(1679,544997684231725081),(1681,1121522215726686392),(1683,1139534415213011140),(1684,1139534415213011077),(1685,1603336999258267693),(1686,31131795439656287464644612),(1687,107598198429891477224464425),(1688,1711436585126027349),(1691,10920801280799883427865),(1692,139104798548121),(1694,162179173105668),(1695,309518561313305554164793163820),(1696,900803494196871191),(1697,13208377720165559361609),(1699,4612194985663789342737),(1700,4501514517374382506009),(1701,1585329197751697481),(1702,117110337642646),(1703,34156176249234388490338350),(1704,13577312604386918735920),(1705,549501283859095625),(1706,11363649245956354228265),(1707,12544240880419607224340),(1708,222852783928994738480156295172),(1709,115456917242671316058193964),(1710,12101482989454908489736),(1711,210014909030479),(1712,126034243319974085320417305),(1713,63145550647117941295935112918241165316),(1714,1531292598890307652),(1715,12544348975607361216585),(1716,1540287703517159497),(1717,15385048483766427336781),(1718,14020088513050138288205),(1719,12101424440460393652249),(1720,10920756244804012417032),(1722,15054128499942889365536),(1723,7707625167041774001019491640000556),(1724,1783487582295244844),(1725,1153060608667254845),(1726,14094852765515978039321),(1727,1657386792661942317),(1728,123324010913297663592710189),(1729,12986944723789992796192),(1731,16980476129),(1732,940942028867029695485570678852),(1733,1612356293946564646),(1735,558479892791279660),(1736,1612345298024652847),(1737,13577312588992682000429),(1738,14647097629632178044934),(1739,10330568516986596392967),(1740,544983385815326740),(1741,11363685274753373192237),(1742,1819487788455018533),(1743,15237452008780970213426),(1744,210015110160455),(1745,1657386792527462447),(1746,10920688686960572833809),(1747,105011750051950),(1748,10920792269752002215943),(1750,14094452012776959737966),(1756,8892371098750475092164)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693899,get4 s2693899 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693899 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33b253fc2011809 0x15f2540c5570aa2 0x18d46ce4a8783ba 0x2a3e0b882509513) (w 0x742555c613180d 0x180a557c2ad155e 0x20fc1354ac98b62 0x104a135c17311e6)) (q (w 0x1ae43488c7d0856 0x2c364798cde95c7 0x66a595c6150ba9 0x17ac38c4b498066) (w 0x2d862f585fe96a3 0x2d9622c846b06b9 0x23a2258c4b10915 0x1f325b9c0df07de))) (q (q (w 0x1df23e6c5bf09fa 0x194c32d826b0e22 0x1f7c3eb8067023e 0x1df63e381530c2e) (w 0x19c1d88153165d 0x1df63e6877c965f 0x26062f888771301 0x1184033826b1331)) (q (w 0x1f7c3ec87dd0fae 0x2d441ae4999809a 0x128464d8c2f16a3 0x53c3ec87dd08c2) (w 0x1342f888771332 0x30044c084f70f8e 0x1df62f8877d10ee 0xd724ccc6550231)))) (q (q (q (w 0x181c2b385eb0a86 0xa9c23785450c06 0x1f644c08b9b0c2e 0x1343db877d09e2) (w 0x1df62378be28acf 0x165a2b3c5670f45 0x9c2064b7d8ac6 0x23925c9c2f512f2)) (q (w 0x1f92110c2cd0442 0x19c57d45678ace 0xf9431b8a8a972b 0x122c1d28ced0826) (w 0x54c6cc85669733 0x27e04f848a974b 0x2a2613e800f1511 0x2eb629085731b59))) (q (q (w 0x36b434e81fd0c65 0x149c05882951212 0x2c3412a82510a42 0x1e8a34ec5f102e6) (w 0x5c41404ba5974a 0x21c0788142976b 0x12a4279893a9773 0x76c0e985809777)) (q (w 0xb2c05482d09793 0x187415386790153 0x1f6413c87dd08c2 0x1342e687670cb6) (w 0x1e8c5d285670b8e 0x340c0f5819084f3 0x234430141918376 0x9cc30b8a388acf))))) (q (q (q (q (w 0x9e613c87e50cf3 0x234612a81770e05 0x1d541f28cd70d95 0x28e64248389082a) (w 0x2a225d2c1531701 0xd4127825103fa 0x217c64083e71072 0x3fc08d84150832)) (q (w 0x196c321884910d6 0x1f1c2e687670eb6 0x8dc127427984f2 0x9e613c87a29513) (w 0x1c52399c46f0e65 0xbcc1ae471582e6 0x1d541c1873497a3 0xa0239ac4191902))) (q (q (w 0xd4676428182e6 0x44c20c8c810706 0x29225f1c0c50196 0xf94365840b0756) (w 0x292620a875507ba 0x23a25f5c1630151 0xa9c23786030b66 0x4040888b9897db)) (q (w 0x1d6c42480c50196 0x2e662e687650e1a 0x2fb613c80c317d9 0x18f65f18b990c79) (w 0x2f8e0268bed0fb1 0x2fb65f1861d0fb9 0x18f25fbc1150675 0xf7420a463d8656)))) (q (q (q (w 0x1f5c5c088e90222 0x133c3f1863d0186 0x21243b3865b0c36 0x18f62e6875b10d6) (w 0xd9c5fdc6ab05cd 0x4446b786291472 0x2e041d88d4b060e 0x20fc06280cb0d8a)) (q (w 0x1d94386897f0eba 0x1f62619c5cd0eb6 0x9e40268bed0c7a 0x276453b463d97c6) (w 0x18f43f249d980ce 0x269608089a48c7b 0x32041c183e515bd 0x2f8e20c8253082a))) (q (q (w 0x320420a81fd1071 0x18f43e34bed8e6a 0xa9c30e8bea8c7b 0x19e633c863c97d7) (w 0x30fe30a8c090e75 0x1aac335828105cd 0xc1c1b386290c5a 0x19c3628a771a96)) (q (w 0xa0638286bd0ce6 0x28e2183cc3f0fb9 0x1f7c2378a490ede 0x2e6c20c83830f6e) (w 0x21ac4248c810a9e 0x185c4c64673860e 0x1af433987348d7b 0x1054640883903fa)))))) (q (q (q (q (q (w 0x3fc424886b099e 0x1eda339c0c30196 0x1f8c267804d0502 0x30c18386730fae) (w 0x185c60080c50196 0x11bc2b38c728503 0x13dc4c08307854e 0x9e431e86170502)) (q (w 0x11a45f542798cf2 0x13413c87d88503 0x21244358bec84f3 0xc1e309830689ef) (w 0x26a22b3caab187d 0x9e43e3463d85a6 0x19ce1f2841484f3 0x16042bf852d1af1))) (q (q (w 0x14b636582130756 0x4164cb81050ea9 0x39c13cc2790f45 0xf943aa852c8cf3) (w 0x2de409246bd882a 0x1cd63b083ef16de 0x147c25e861d10cd 0x1cd4036806f147e)) (q (w 0x16b45b78461024a 0x19e40b387610b6e 0x28a43f2467984f2 0x9e4073876107ba) (w 0x19e63ee867901ee 0xd7239ac28b0ded 0x128464d86a7079e 0x57430c84611196)))) (q (q (q (w 0x19e613c86790d4f 0x17fc40785210e29 0x30c42d471596e2 0x232e13586f70edf) (w 0x260637b8c9904a9 0x318a33cc6790fb9 0x30bc2d9898d85f2 0x48427884a109d6)) (q (w 0x118430a8a2d01d6 0x16fc2b381ed1656 0x103c33c87dd1556 0x1343ec412184f2) (w 0x159e29089fe89d7 0x32ca33cc12109d5 0x2ba24ffc0e708de 0x1012516c2550472))) (q (q (w 0x25b251cc45907da 0x1684518476f8ede 0x5fc12d4a3187ba 0x73415b4a4984ca) (w 0x1c5a542b78396 0x95e12b82430816 0x17fc5e68b4b0809 0x2de669c8ca08bff)) (q (w 0x16a4357c2a70d5d 0x2fae28785d49737 0x2fac3f0897d0fad 0x2e6c18387b70f46) (w 0x7cc56c430796f2 0x16a42d685fe97db 0x1b3c2f58bd08bff 0x23cc0bc46cf96e2))))) (q (q (q (q (w 0x232c2d98714987f 0x1d7441f87670c86 0x316e169896c8e2b 0x31b62d985210816) (w 0x1c5414586030c0e 0x1d7441f826b0186 0x168c63f8b6c8e2b 0x11844658d550b66)) (q (w 0x180a465c173107e 0x232c1458bb718da 0x20fc230826b0186 0x330c4d089869197) (w 0x31b62d984049343 0x1d9c3ae86431195 0x102c06186a098e3 0x232e47988ca98fb))) (q (q (w 0x16cc150885b0411 0xa74481420991ba 0x240e5b286ce90b7 0x2b145d98c4b03a1) (w 0x141c29c85b10bda 0x2e437f8256958b 0x160c12181910012 0x17ac1f68b6d0b7a)) (q (w 0x330c3d240b988c2 0x171405c41918f5a 0x90e42489e68173 0x95e2308bcd1319) (w 0xd722c1cac50d9d 0x59c2508a6f185e 0x58c48045c588c2 0x1b3e40c826b0186)))) (q (q (q (w 0x1d743678cab0fa1 0x1b3e23087c30b9e 0x125a37fc1671935 0x1bfc2e243bf877e) (w 0x15245db490188c2 0x1c642da82a11492 0x32843d145b588c2 0x95a4c6c4610bfe)) (q (w 0x180c29f8a498b66 0x14fe23082a7176e 0x26ac537c2bb0941 0x29bc1b949ab8c06) (w 0x16cc12b8405185e 0x95e230853f1356 0x20a229fc5b318c5 0x26ae1698c6307ba))) (q (q (w 0x2caa537c25703d9 0x12f429f4ac58b52 0x2b142308bb70c06 0x2b1a29fc4610c06) (w 0x355457b82d71a56 0xb5e2528173121e 0xb5a155c2ab155d 0x330c2d283e50ab6)) (q (w 0x14843be42d79052 0x2abe3db817315ee 0xa9c16689650d5d 0x2b161f4878f02ca) (w 0x1f8413c857118f6 0x1c343ad886b048a 0x2abc3eb85cd0eca 0x19e416b8810955f))))))) (q (q (q (q (q (q (w 0x17c455787bd0fda 0x1d9c32182450ae2 0x1c9c424875d107e 0xb5e3ef85cd0eb6) (w 0x1c563de846f0e29 0x99c1048c2103c1 0x32ac3e341e181da 0x32ac3e542d785ae)) (q (w 0x4941f78b668f97 0x10f444a4aaf880e 0x134677848715d2 0x22545748734912b) (w 0x28c451484170156 0x121c21e826b0186 0x1d9c33e804d19de 0x1d6c424875d107e))) (q (q (w 0x5cc2e487650e1a 0x1cd66898aae8157 0x3dc088814f0f46 0x9ac0618a311452) (w 0x2b1244ac173107e 0x11bc44a4a298ae2 0xcac05585c90eba 0x7860f087c68157)) (q (w 0x1e8444ac0ff17c5 0x30c6cc88149463 0x28c41508209150a 0x196c195857103c2) (w 0x21ac3ae883f0ece 0x122c677875b1092 0x1d943868487087a 0x55451441e18b92)))) (q (q (q (w 0x21ac0f081530f46 0x1edc05585c90eb6 0x1722055c7df05ae 0x1f2c055880f0e2a) (w 0x13e42b540ab8156 0x2ac29c877c83c3 0x29b412c840a8157 0x9665a481b08413)) (q (w 0x1c9c3ae883f0351 0x6a63b1862f0eb6 0x27fa16bc1650441 0xb5c3c5898b029e) (w 0x32ac13c440b8f86 0xac43e0840b0ad7 0x180c2ef860d13da 0x1c343ad886b0f86))) (q (q (w 0x102e23785d10eca 0x1c5641f876f04d5 0x205c3cc82d704f1 0x177c40c89ed1316) (w 0xb5c3c6476f8c06 0x1f443ab898b04f2 0x181c290876f0e2a 0x1d94386875d0b66)) (q (w 0x21ac30682b10c12 0x180c2ef85c90eb6 0x15241b984048e2b 0xac438a814f1a0e) (w 0x17243ad886b0c1a 0x180c2ef85b30c0e 0x2ac153840b1956 0x177c58b440b88de))))) (q (q (q (q (w 0x354c2ce88888a93 0x1dbe63686028e2b 0x1d943868487087a 0x2e043dc82ed0b9a) (w 0x2ebc66e478b8f86 0x183415882d70f36 0x10f430185b30bbe 0x21ac38684870916)) (q (w 0x1e362e6875b0eca 0x1ebc3f98acb1729 0x1e6419588948f33 0x33bc21e86030b66) (w 0x21ac38684870916 0x1d6c3b2865b1092 0x1e343d785cd0ece 0x2ac20582a70f16))) (q (q (w 0x2ebc16b87908f17 0x366216bc6030b66 0x1eb43f88c930186 0x15ac16b86030b66) (w 0x27b430682b105ae 0x262c21e86030bbe 0x1d94435870d090e 0x1e2c5c085d10eb6)) (q (w 0x2b3a16bc2a70816 0x177c2c0860d041e 0x10f430386030a42 0x1dba2b5c3b11a96) (w 0x15ac3eb82ed08de 0x1d8c435870d0c5e 0x53c2e8875b0eca 0xa9c20580ab0fc6)))) (q (q (q (w 0x152450742d785ae 0x18bc3ad886b13da 0x27b4408440b8ec6 0x204c30185df0242) (w 0x21ac15380ab05ae 0x11bc65585cb0eb6 0x20b42d98c1a8157 0x11bc073815b1962)) (q (w 0x19044164121854e 0xb0c0a18cb10046 0x9e416bca2501e6 0x4843cf8d7d0f82) (w 0x186c3e1846f054e 0x21ac42484810156 0x4122a4c5cd0eb6 0x2aa081c7550206))) (q (q (w 0x241a082c4810c36 0x2c24559456b828e 0x355451686f68c83 0x41409046f782e6) (w 0x1e2e02d8ba08eab 0x21e23c6c05b139d 0x27a3ccc5530616 0x1c343ad886b1092)) (q (w 0x4143f1409f8eca 0xa9c23782d68f73 0x154453081a885af 0xa9c16b82790f5a) (w 0x1f2e3ad886b08de 0x1a744b680cb15fd 0xa9c5d681a90f9e 0x190c026827908de)))))) (q (q (q (q (q (w 0x21ac3ae883f0ece 0x1aac16b85d10eb6 0x2acc33f84851a96 0x1d94386804d0be2) (w 0x17443aa87b90f96 0x12040558549020a 0x17a431986f88d57 0x18242288211042a)) (q (w 0xe942ab84850afe 0x1c3402685f10d56 0x15243b1862f0eca 0x1ee42e8875b10d6) (w 0x1a746198b9888a3 0x9e43ab846f054e 0x1d9c321875d009a 0x21241f28415151a))) (q (q (w 0x1d6c43585e713da 0x1ee43e582d70ba2 0x152408285d10eaa 0x2a0234ec4810156) (w 0x104c20a803b01f6 0x5d46b784b50b42 0x12142bd864106ce 0x11441a783ad0a4a)) (q (w 0x17c43dc87cb0d3a 0x25fc3ae883f009a 0x1d8c31787650e1a 0x120405585490eaa) (w 0x4142e8875b1092 0x9e46be881682eb 0x5d440c87ab05ae 0x17443ad886b1092)))) (q (q (q (w 0x120405581050eaa 0xb5e50e868882eb 0xd3e30481fd0abd 0x122c228c3b10fc5) (w 0x174408287650e1a 0x39c0ad87348a4b 0x152407f87ae8a93 0x1032320c0f70fe6)) (q (w 0x1aae176869d81ce 0x2ab41a346f98fae 0xbb45dd84f302d6 0x66c02d81b48e6b) (w 0x350439a87ad1742 0xc4433786bb0df2 0x19044f6857715c6 0x7f417e803b0a4a))) (q (q (w 0x241c5468413082a 0x27c34483e50bce 0x121c245843d073e 0x1d9c33e804d0be2) (w 0x1c343ad886b1092 0x1edc08285d10eca 0x1d943868cef02ea 0x51c20a41058ba2)) (q (w 0x21ac42483e5120e 0x2294163419b8eb6 0xa9c08788390562 0x3dc45281228a4b) (w 0x83c0278525082a 0xdac1b3858114ee 0xec4073819b1566 0x186c3e18d4b0712))))) (q (q (q (q (w 0x1204055804d0be2 0x21ac4248105029e 0x1d94386897f0eb6 0x43c2e887630c5e) (w 0x104456086bc8337 0xd9c53b833300be 0x10461d883e51566 0x132c26684a90a39)) (q (w 0x6dc169852102d6 0x85c0328a530b02 0x40c29644cd8656 0xd9c53b805f1582) (w 0xec424283891566 0x25fc3b1862f0e1a 0x17c4026886b0eca 0x15ac2e8875b1092))) (q (q (w 0x12141c48411082a 0x1342f88b050762 0x1d6c4358849020a 0x18bc3b2870d12fe) (w 0x2ac0cd85d10ec6 0x12f4416419b8902 0x16b42d9840d09c6 0x2aec55b80f30a9e)) (q (w 0x1eb415384a904f2 0x22dc0798c548a4b 0x3cc13c456b8a3a 0x276416984050ad6) (w 0x104c17e85251ade 0x10f41c487150822 0x212402685f1090a 0x1c344bf875b10d6)))) (q (q (q (w 0x186c3b1862f0eca 0x171c05587b70762 0x5d43dc832b0902 0xd72055c19b0ba2) (w 0x1aaa0cdc3cd0786 0x2ac1e6c7d708de 0x54c3d140ab82ea 0xd12055c1050156)) (q (w 0x9c4635410596ce 0x48609081758156 0x1f8a138c2b50c1d 0x186c61344119702) (w 0x15ae0ba87e28a4b 0x48c0d080bb0219 0x1f8403d84f508fa 0x153c0a781550f1e))) (q (q (w 0xc14153813f1576 0x10f40738cc505fa 0x228c2b583b1090a 0x18bc43581a7081e) (w 0x10440a781210ec6 0x1d6c3b2870d02ea 0xd32055c0ab0ba2 0x43617680810a1a)) (q (w 0x2ae09080ab0799 0xce4199801105cd 0x5d62db88b08243 0xf3606580c50c6d) (w 0xd1a055c0ab0f45 0xb5a208c50d05da 0x27c2e7875b1092 0x1c34245848719de)))))))) (q (q (q (q (q (q (q (w 0x1342f885cf0eca 0x143449d409f8156 0x2ac0a9809e85af 0xdc41b684c4813f) (w 0x15ae158891a8157 0xe2c1ae81751571 0x2040868a390692 0x31c43ef410d85da)) (q (w 0x1f7430c87c70f6e 0x1f720bac09f0b96 0x18646554641813e 0x5d60ba86ab8c82) (w 0x88c2f58a4b08fd 0x18f43d146bb91ba 0x190c353897f18fa 0xc142e887670eca))) (q (q (w 0x1edc3f087d70f8e 0x2db42d98baf0c32 0x190423081750a72 0x1e8c18289a88c7b) (w 0x25fc3db87e10fae 0x82416985d10eca 0x16cc5d7863d10fa 0x118430c8bb716da)) (q (w 0x5d60ba85390c82 0x27c104c7150fd9 0x5d404f88111026 0xe7c4d583328c7b) (w 0xc1423081670942 0x1af438a87ae8d7b 0x1d6c3b2884912fe 0x14845b046f98ba2)))) (q (q (q (w 0x30bc317857b06ba 0x172c2508763073e 0x1e942a881670dfe 0x1be623086f90fe6) (w 0x21244358d7d0fc5 0x1be439ac5d10eb6 0x187431e81750fc2 0xbb451c463d8c7a)) (q (w 0x1bfc509835d0b8a 0x1ef4230861d02ce 0x103c0ba863d013e 0x21246be87c28b8b) (w 0x1e7c2e8875b10d6 0x204a2e2c1750b8a 0x1bfe04f86f99a3e 0x1ebc3aac61d1201))) (q (q (w 0x11842054757881e 0x298c0b48cbe8817 0x103c2e5840b1202 0x171430e875708c2) (w 0x102e0ba863d0c82 0x19042058d1f0d9d 0x102e320861d02ea 0x17161a680450685)) (q (w 0x118417682a70edd 0x18f4320840b0c3a 0x9ac65587ce8817 0x1f0430e873b0186) (w 0x205c2e5875d08c2 0x27c205881102ea 0x16cc30e86ae82eb 0x20442308175175e))))) (q (q (q (q (w 0x5d631e809f0816 0x7e467d817719c9 0x2a344738ac1061a 0x12942a88a0d14ae) (w 0x21ac393875d107e 0x1a9c3d1426b8eb6 0x1e64135440b8c82 0x69c2e5875b0e4e)) (q (w 0x18f6207875484d7 0x642367c40b0c82 0x9ac3d5419195aa 0xba43b7426b8f5e) (w 0x9ac3d085b50542 0x1ebc30e85510322 0x118420586cf0f56 0x1f5a0c8c1750c82))) (q (q (w 0x173c3ad884913ce 0x2e423f426b8322 0x103c42d81cf040e 0x8bc23084ab0b8e) (w 0xaaa05cc39902ea 0x2f5462c80b90d76 0x103c117826b0a26 0x1904230861b02ea)) (q (w 0x1f5c6a187e28173 0x73e2e4875b0e4e 0x73c40c87150fdd 0x2e437f8190839f) (w 0x284c64d8b508323 0x73c30e846102c6 0x106205cc0b90322 0x332a0c8c101061a)))) (q (q (q (w 0xc344f541cf87ce 0x160c68b426b8202 0x143408642ab88c2 0x212430e86bc821b) (w 0x1d6c3b2897f0fae 0x5d405c810d0b92 0xaaa086c6410f46 0x310c48142ab8c32)) (q (w 0x14e430d822f0a4a 0xba604f86f90a0e 0x90e2e782430eb5 0x43417482ab0e69) (w 0x2e63f081750172 0x2e2086c2171b49 0x98204fc09f0cf2 0x27a05cc60514f6))) (q (q (w 0xdd430241758d56 0x16cc2dd82ad0172 0x27c230876116de 0x27c079864102ea) (w 0x5d626182608173 0x2e423082ad17cd 0x190430e8641013e 0x209204fc09f01e6)) (q (w 0x1fd441080b98e2a 0x1f92155c6170c36 0xaac44182ad813e 0xc1c3ee42e9813e) (w 0xba428d85190c26 0x27c4be87b085d3 0x11fe38a87e28817 0xaac174840b060e)))))) (q (q (q (q (q (w 0x1f843ee87b7013e 0x184c3f242e98fae 0x1a9c4c687b0860f 0x1752205c09f0c32) (w 0x1ec430a84ab8bfe 0x27c20585190c7a 0x1f12205c2e908c2 0x130e30c809f14de)) (q (w 0x1afc39482231341 0x206c28d88cb10b6 0x18641828461013e 0x146c30c8a6e8a37) (w 0x102e20582e90986 0x1184255809f0171 0x27c20585190556 0x185453740b985d2))) (q (q (w 0x27c05c88210557 0xaac3fa40b985d2 0x2e6174809f0172 0xba405c82ab0fa5) (w 0x27c1838cab013e 0x2e63eb87e108fe 0x32ac13c80e70e65 0x80e48382028557)) (q (w 0x2e415586170559 0x2e605c82ad1556 0x23f2155c2d91345 0x5cc16c8bf10b4a) (w 0xba62b08a66855b 0xff2183c87b1159 0x33c08c440b927e 0x17ac1ac871888ff)))) (q (q (q (w 0x11540b1849a8957 0xd5407c8a9e88ab 0x150415286068987 0x146e2908d86854b) (w 0x6da292c315083d 0x5cc03389d103e6 0xefe23b83be8a83 0x182a2b0c2d91605)) (q (w 0xe542ca45839b16 0x16d63b58cbc872b 0x2de0a080b70265 0x266a292c4770a49) (w 0x2ce400545ff887a 0x4fc010808e8c7b 0xad468840218282 0x190623b8b62811f))) (q (q (w 0xefa33cc1631425 0xe2c1ae43bf88d2 0x85c5bb87628d4f 0xd72355c5cf0aa2) (w 0x1aee64d82a7149e 0x1aea35ec2a7149d 0x18740b3849b08ea 0x11dc5f746bb88d2)) (q (w 0x115623a84548d9f 0x187422a83bf06b9 0x109a1dfc61d0cf2 0x42a213c641135e) (w 0x10d423d4679800a 0x183a21ac421084a 0x3408c46f98aae 0xc457c46ff823a))))) (q (q (q (q (w 0x1cce5ab8119023e 0x25e239ac28f136d 0x136a39dc189149a 0x2c4408e8033006a) (w 0x13ae27587da89b7 0x14da266c3b50999 0x2a423aac6870e72 0x13c42644757875a)) (q (w 0x6960d2857a8ec3 0x1dae15685a11aad 0x26423ccc50317c1 0xd9c0be479f8a72) (w 0x1d74426892c82fb 0x3246ca47a18b92 0x1f061f183fc8f73 0x9d45ae47c38192))) (q (q (w 0x111c15586cc8f8b 0x1b3656b82188557 0xdca155c3b10555 0x1daa3e5c617054e) (w 0x14a441b476b819e 0x2d3426b47cf85aa 0x9fc3ae47d189b2 0x9cc449427f8ba2)) (q (w 0x1fd6231840c8fa7 0x180a3afc2730ebd 0x15f215dc49b0576 0x148c2a885e110e2) (w 0xddc1b680a69037 0x114c24d482185ee 0x118c566445388ea 0x20de19684b4904b)))) (q (q (q (w 0x234a3e7c44b0f9d 0x33431a4871971a 0x81c2b6487b818e 0x1f42271c4e909c6) (w 0x347235bc6cb0d6e 0x13f40d1487d80ce 0x224e28489529113 0x352444c5bf1111)) (q (w 0x21346ab84bb0496 0x12ee16c889d107e 0x303244ac4771819 0x32544a948cb88ea) (w 0x62c00e834691bb 0x254c26281eb06e2 0x23f62ab88ac868f 0x1022480c0c50c59))) (q (q (w 0x98c260cc030982 0x21343228d549207 0x2dd42ea464591e6 0x219c2d685b306ea) (w 0xfea433c407081a 0x246e44e883f1132 0xea449fc4490919 0x263619082e89317)) (q (w 0x2824c8c2ed18a9 0x2860af80a70722 0x68a4c8c99117d1 0xc844fa40498092) (w 0x12945f841a38b86 0x227e22f889e9343 0x2cf2099c4330265 0x118c61449a387de))))))) (q (q (q (q (q (q (w 0x26be1b082e69357 0x26de30f85030bb9 0x95a4d0c1731341 0x11d462942578c3a) (w 0xf1430f849693b3 0x1d86254876093cf 0x101a4f5c31b1b71 0x39c3fa49f588b6)) (q (w 0x27fe1508c388feb 0x952509c50f19e1 0x1d620e9c1d503a6 0x2e3c0968407003e) (w 0x5760ae84630fea 0xd723acc509188d 0x19544e647f586de 0xbcc60546558916))) (q (q (w 0x206c52a891485e7 0xac45ec85f89037 0x83c16882cf0516 0xb3e2f085231036) (w 0x16ac45d82ed1125 0x38c092481b8b5a 0x12d42d088ae9127 0x22be4c287730e3e)) (q (w 0x2a48ac5570f91 0x27b2514c109020e 0x1ad43408a2d8bce 0x325c5aa86b69463) (w 0x2f345a5877c8d6f 0x185c1f5846f080a 0x29360af8a7c9497 0x126c2508475078d)))) (q (q (q (w 0x163c111856e8937 0x1c7c41b88788adf 0x12943b687730e4e 0x12260aa84888b1f) (w 0x257a41bc2990599 0x15bc2cc48798c42 0x16661d8857a8adf 0x17ba4afc2150b01)) (q (w 0xa2614485bd0872 0x8ae111829d0455 0x2632060c2410181 0x266424642418b86) (w 0x17402a8996853b 0xc241808ce08873 0x17041f5841e8b7b 0xd6c1c584730bdf))) (q (q (w 0x1ab4090447386de 0x8ae30d822a8243 0x305c1768ad30685 0x13cc10384e8931b) (w 0x15b42e1831b0952 0x2a9c35b42078ad2 0x15a64df860c89d3 0x90235bc2331a01)) (q (w 0xd3c306424189de 0x18241c18332869f 0xe8424249998742 0x17dc45f88ac937f) (w 0x1d6c13e884d10d6 0x17245178a270eba 0xac451748bf8bc2 0x294e1918bde949f))))) (q (q (q (q (w 0x104603883190821 0x252a52ac0eb14d1 0x29a4a5c42505fa 0x108a119c1650466) (w 0x2c9417c44238b86 0x3c6078886094cf 0x2d660880b517f1 0xd7222fc45f06b9)) (q (w 0x2d44704a6988ee 0x122a05ac3eb179a 0x213406a4a6d8742 0x18e46ab40d5907e) (w 0x20fc44e82d90a46 0x109405d813c94df 0x240205dc3f313f2 0xfcc085413d8196))) (q (q (w 0x15f40c988fa9203 0x4417148fb836a 0x104c2d08a0685c7 0x281e39388490832) (w 0x29de07c80fd132d 0x2a4bcc9790015 0x2f724bcc9790312 0xfc44b54a7b80ce)) (q (w 0x11ae235860492d7 0x131253ec54f1b4d 0x116c2024a8197a2 0x151c3b04a8d87da) (w 0x13c42548bd11502 0xf8422185e28a8f 0x1d8613e88b88bc7 0x1e7a367c1690d9d)))) (q (q (q (w 0x22e629c86e3194a 0x121c245844119e5 0xd946454a8199de 0x1d74426817d12d2) (w 0x5f62e4876512fe 0x20cc548c1fd1159 0x2aae30b8bfe953f 0x230a556c26913e1)) (q (w 0x5644e141cd839a 0x14fe30a853e9187 0xba239dc0f50e75 0xfc446542e989de) (w 0x191e30d864687e3 0x2a42dc61b10b5 0xe3423948cb8212 0x246e16c891a88e7))) (q (q (w 0xaea1b1c3630d11 0x23cc37b42bb8c3a 0x13360d384cc8d13 0x1b421cec3c50739) (w 0x111c49240d381a6 0x339c175835c878b 0x323a37bc9eb0482 0x221420a49c38c3e)) (q (w 0x27b444587810222 0xea46c149eb8aa2 0x39c0ad89ac955f 0x15cc1c08994935b) (w 0x22b42428a0903fa 0xbc42644ab3945e 0x13cc4544ab789e6 0x1a7a454c5c30952)))))) (q (q (q (q (q (w 0x18645db40e981d2 0x2b1606f8c2c9577 0xb2a4c1c5031305 0x2b1e134829f0c46) (w 0x2b2e026809f0ffd 0x308c20f83c9064d 0x16cc2d48357092e 0x2b3e1c088ac8793)) (q (w 0x137256ac6a506a9 0xcda0fcc1f903fa 0x176226ec339135e 0x223c66a426f84de) (w 0x118c05a488f87be 0x12a45c98546935f 0x1dc449454789e2 0x238c47882629127))) (q (q (w 0x24f2563cac705a2 0x1dac15686e90b46 0x1372156c0cf02e6 0x18fc47c476b95ca) (w 0x23e626a8c808c7f 0xd1a49ec0cf1a1d 0xd1e2548bbb05da 0xff41f083e319c1)) (q (w 0x129457a4ad78802 0x110c22583bc95c7 0x9a43118ac695cb 0x20ba563c163053e) (w 0x1e2c08f482f80ce 0x2a2c49f478b8232 0x2bd64c282e4927f 0x24b257bc0e70259)))) (q (q (q (w 0x213441f85311a56 0x2bfe1db848895f3 0x2cb24f0c67f13c1 0x13f45d44b05863e) (w 0x1e2c35982e2962f 0xb8e4d28ae91992 0x15562aa819509b1 0x6ba595c1511585)) (q (w 0x7449d41af85fe 0xfea00ec5b718aa 0x34c2596c44707be 0x2cf639c83550a66) (w 0x17844b487610bf5 0x1b2c21c8aa09693 0x2abc5368aa506aa 0x1bfc3bb4aa1954e))) (q (q (w 0x12141b285f6954b 0x73c5524b4b8892 0x2a960a9887501fe 0x2cf2550c1531541) (w 0x14ac4af4b3d8d0e 0xd1e27983468a57 0x257e0fa81d70ea9 0x2d36031815115f9)) (q (w 0x15ec2bf81d70d99 0x2d460618c248d9b 0x2ff25abca4107fd 0x26ca06cc23f01b2) (w 0xda417149b386ce 0xd72171c4b9096e 0x61a25bc3f1112a 0x19520c3c4a909de))))) (q (q (q (q (w 0x28444f644b982a6 0x28460848a52912b 0x1f163eb87c50fc5 0x1f5a5b0c29f0f8d) (w 0x1f1c3f1826916ba 0x2db63118c0096c7 0x2154445828f1411 0x21562f089551786)) (q (w 0x165a4aac6210fa5 0x1e3c1f483d71922 0x196c43587b708f2 0x33c43486e90dbe) (w 0x255428786210fb6 0x1b7c27587e68dbf 0x9c3cc46df8fb2 0x143c1768be91276))) (q (q (w 0x2fac2d585ad0fbe 0x1dda013c2450c42 0xf940d98b4b00b6 0x1c343bc8419039e) (w 0x190c42487530c56 0x1a4e34986970d32 0x215448781150f7d 0x101c204843d05a6)) (q (w 0x1a4c65e84d10186 0x4562f084a502e6 0x94c0db873518d1 0x1a4e32d867d0c86) (w 0x1bd43c388f90831 0x16c0628a828dd3 0x1a4c65e873509a2 0x4540ca86e90c86)))) (q (q (q (w 0x4560b986af0fce 0x1e3c1f485210a79 0x196c41f8253177e 0x45442f86f50dda) (w 0xfa429e411582e6 0xb8c29081570f1e 0x2b62129c4a5177e 0x259c089806103a6)) (q (w 0x182426a855d0366 0x1c6c424886b0826 0x196c33e864304a6 0x16942cf80fb02e6) (w 0x18ac4c442e3846e 0x195c2a784d50b22 0x2efc12986090a42 0x1bd439287870826))) (q (q (w 0x5cc2cf85a505c6 0x2ba461f42e381f6 0xf941b4865313c2 0x169c5df890f04a6) (w 0x14f625281730e4a 0x75410d83af06a9 0x1a340db83e5087a 0x1d4c38684070c6e)) (q (w 0x32c088813d0226 0x32f438d87230186 0x19f432182531aaa 0x5cc1fa853d0cb6) (w 0x40607d8101094a 0x1a64390865904a5 0x21ac54f41138d2e 0xdf438d85e10202))))))))) (q (q (q (q (q (q (q (q (w 0x1abc1ae890f0fce 0x1024601845b05a6 0x44c65e80c3080e 0xfd408a80fb05c6) (w 0x9c0b985ad0b52 0x1b7c287862117d6 0x33d45b187e312aa 0x1edc3f1862117d6)) (q (w 0x3ee3ed87e312aa 0x143c080c6210ba9 0x1f5c3f180fb0b82 0x15ba07dc7c50f46) (w 0x19045b6835d06f2 0x10c41e9850f0c42 0x1d644ba4113942a 0x54449e87d908d2))) (q (q (w 0xe641c9859707d2 0x44c3ed8a1906ba 0xf4c50a84a10862 0x1e8c28786210fba) (w 0x2d8c3f180fb0f8a 0x44e06789fc81f7 0x2faa07dc0fb0fad 0x284c31084eb1736)) (q (w 0x111c1ef86e68437 0x94e3ec814f019e 0x3fc0a780cf10b9 0xb8c0b187fa85c7) (w 0x1f9c3ed80fb04a6 0x188453987d70436 0x1f8210dc7d70a1e 0x30042878027022a)))) (q (q (q (w 0x18845f585ad0b52 0x1f743ed80ff0f6e 0x143c3108a7302c6 0x1f4c3eb80fb0436) (w 0x1f143d186210fae 0x1f1c1348b5c804f 0x1f8c013c0270fae 0x17d462d840c81f7)) (q (w 0xc6c0824115887a 0x2d9c09241059156 0x2e3c005421b9126 0xb8e18c834284a7) (w 0xdfc01a8aa519d9 0x10640e7848b19de 0x196c424870d0dfe 0x2bf43b3875b0eca))) (q (q (w 0x15321bfc5cd1786 0x10c4250439386f2 0x33c4ce43af893e 0x143e1698c4887cb) (w 0x178a29ec47517a9 0x121c5a58ab3028a 0x21ac2f08a2f0162 0x7743b2870d0eb6)) (q (w 0x17243ae884d12d2 0x76c12a4145888e 0xdfa2a6c28f125a 0x289a1bfc0ff02a6) (w 0x2f122c8ca2f1076 0x20222cac5950a9e 0x22cc1fe45a79596 0x1a4e2248d3e8bc7))))) (q (q (q (q (w 0x138234bc2730e9d 0x72c46f856d0736 0x111c2a387d88737 0x17dc1ab835906f2) (w 0xe6c4bb85210a96 0x21343868c190f1e 0x1784456877f0f0a 0x188416082c30fc6)) (q (w 0x1f9c34b8c090e9e 0x13c425483350a9e 0xcd613a87a28587 0x188c3a787dd0586) (w 0xb0e3a782691812 0xb0e16186171811 0x35621acc37d06b9 0x33c434439b8196))) (q (q (w 0x13c630a845489c3 0x13fc267827319ed 0x10145e68a6689ff 0x26c41ff4547816a) (w 0x1f7c4d886391402 0x85c33b810c8adb 0xd7417c8a8c8c73 0x18e43c783d11772)) (q (w 0x12841cf87170516 0x188c0b184631936 0x1f1c0b9832b0a46 0x30c08a42f98fbe) (w 0x5cc41f89fb161a 0x1ed401e86c4822b 0x19c33a86bf13a2 0x1c5c146811502e6)))) (q (q (q (w 0x9a43e382f90fba 0x148c27f87b7099e 0xbe616187df0fc6 0x18e65eb8ac50015) (w 0xc5c38f8b151111 0x116c4c2835d0ee6 0x148c31c843d08da 0x32f218bc2c30fbe)) (q (w 0x265c3218239018a 0x16044b682130e4a 0xd241cf805b05a6 0xc7c0358b050f6a) (w 0x19d43a48317005e 0x1da414681150f1e 0x1edc26781730e2e 0x13f416187df0a46))) (q (q (w 0x1f5c3f184ff07aa 0x300437085e105f2 0x1f9a035c2f90fae 0x1f6a17cc06b0f9a) (w 0x13fc17c80b91496 0xcd403587e70586 0x11941e884a080d7 0x16dc02442f986ba)) (q (w 0xc8423b81a30842 0x1f5c15683d48093 0xb0c3ef84ff0f6e 0x9d43d1806b0fb2) (w 0xddc05d800a862f 0xd2c58b8b390082 0x1254247849306ba 0x107c27e8ce70092)))))) (q (q (q (q (q (w 0x16dc2df831b084a 0x2612024c8ef1802 0x148c22385e10d36 0x28040b986170fce) (w 0x1243ee80030f8e 0x9d43d183171802 0x1f8c27f87b70fb6 0x1ac3ec82c30fbe)) (q (w 0x280411284e08093 0x1343f3826907aa 0x1343f385230f46 0x10f465f878e8177) (w 0x188c1fe8163021a 0x2c343eb82250cea 0x148c0b982ad019e 0x1f743db82750f46))) (q (q (w 0xf7c13a80bb07aa 0x1f64024804d0fce 0x1f8c16187df00d6 0x1f72024c4ff0f6e) (w 0x282c3eb406b8006 0x2a1421e8a788177 0x2af43e386bf0542 0x1f5c4d883b1055a)) (q (w 0x185c4f88a0b0fba 0xb0c3ef87b709d6 0x27c4035410d87ea 0x1f7c15687c7081e) (w 0x2a5c35f8bb080d7 0xb4406188e314de 0x188c0b18ac7053e 0x1f6c1ef88970fba)))) (q (q (q (w 0xb6415687c700d6 0x1f9c05d87df0f6e 0xb0c3f184ff021a 0x7fc05d406b8092) (w 0x1343f383df088e 0x176205dc2c30fbe 0x1f742df810d8c46 0x2ee02487e30176)) (q (w 0x1f6a0ffcaad0f8d 0xa8602480bb13e2 0xaac18bcaab0fcd 0x282c3eb82a10fba) (w 0x1ac3d180bb0fb6 0x12416187df0fc6 0x3ac0ad812c80d7 0x424083800b14aa))) (q (q (w 0x1ac3ec83eb0092 0xfac4948b288177 0x319407589dc8543 0x282c1618a530542) (w 0x1ac3ec80bb07d6 0x9b459440bb8092 0x39c3ec426d8812 0x1e3c039800a8543)) (q (w 0x56c360812d171e 0x214421e840d05a6 0x9b41f783b10bc2 0x2e43f385230542) (w 0xb0c3ef80bb0fb6 0x1f8c3ee84ff0f6e 0x1ac3ec8a0b0fae 0x54c4a340bb8092))))) (q (q (q (q (w 0x2c343e3426d80ce 0x2e8c06180f30dda 0x9b416982dd081a 0x214421e84410892) (w 0x1f9c29185e11442 0xec43ec87df0172 0x2e63eb87b700ce 0x178429183b110a1)) (q (w 0x9b421e854684db 0x1f6c1f587d70fbe 0x1f7405d87a30172 0x13fc3f180491416) (w 0x1ae03587d90586 0x1ac05cc6170fcd 0x43402485bf0bb2 0x2602024c5bf0092))) (q (q (w 0x1912035c17311e6 0x1952035c06b087a 0x2ee033894b01ee 0x1f1a086c2ad1039) (w 0x3fc25c40038006 0x1dd454a42a18762 0x4ce099813a8557 0x15c43d182ad004d)) (q (w 0x9cc13487b70f8e 0xebc06e84a0804f 0x1884603804881bb 0x188453940498092) (w 0xb0e4768bcc84d3 0x362216ec3831329 0xc86291883f109a 0x35da161c2c31651)))) (q (q (q (w 0x1c33c4377934e 0x29bc1fb84ba800f 0x12ca190c5230642 0xb6406a438393e6) (w 0x232c38940d58a46 0xb6429188ae87a3 0x41c389448f8bc2 0x246c35f43d187a2)) (q (w 0x3dc6a6449393aa 0x336c5198252892b 0x56c48e80e5053e 0xa7e1f689f481cb) (w 0x162225cca3f14b1 0x12ee2238a790516 0x5d2270cc771671 0x126a0bac5bb0806))) (q (q (w 0xa2c51b416182c2 0x20fc06a8a6f1722 0x33743cd40d585b2 0x126e2ab81f08807) (w 0xbe60b486cf05f1 0x17e227ec67f17f5 0x1c6227fc28f1b36 0xb3a2a3cbaf1572)) (q (w 0x1f822dfc62302ce 0xf8446945f98092 0xf7c4f589168c73 0x264232ac5e1088e) (w 0x20f44e98329000a 0x142402484090b5a 0x27da194cc3105da 0x11bc5eb46758b82))))))) (q (q (q (q (q (q (w 0x19e623a835c8cef 0x323233fcbd10809 0x1a8c14a46979272 0x1a6e4e587c68d33) (w 0x1b06646886d0965 0x222a22cc4590955 0x32c08d46cf8b3a 0x51451346df80ba)) (q (w 0xc546274145888e 0x138667384e08dcf 0x1ba62ac88430afd 0x1c343b3865b1541) (w 0x1c6656687c68e2f 0x1f1a079c0f30f8d 0x11dc4f3471f904a 0x8fe11f87c68e47))) (q (q (w 0x15fa3a7c5a509fd 0xa923a9c559100e 0x99c3e342a58c36 0x76e0ed8a0e84cf) (w 0x1d664d983ab0675 0x1f1a3b4c1090d1d 0x5fc3e342a98552 0x96e12d87c682ff)) (q (w 0x1f1a12fc25f0f8d 0x3b43e3425d84ba 0x98613087c681db 0x1f1a131c2630f8d) (w 0x3843e340ef81de 0x3d607a87c681c3 0x1f1a132c2650f8d 0x8f43e341838306)))) (q (q (q (w 0x6160c287c6847b 0x62a0c4c1890f8d 0x9140c6418b848a 0x2f612280bc831b) (w 0x1f1a3b9c9df0f8d 0x79c3e347779466 0x1de652387c683cf 0x1f1a3ccca790f8d)) (q (w 0x2b443e3479b94e2 0x1efe58787c68f6b 0x1f1a01bc0370f8d 0x2f043e347cd9232) (w 0x20765fe87c68fa7 0x1f1a412c24518a9 0x31043e3483b90de 0x214646d87c69087))) (q (q (w 0x1f1a253c4a70f8d 0x20543e345fd8bfa 0x211e42387c6902b 0x1f1a0dcc1b90f8d) (w 0x28943e3485591ae 0x1846122861090bb 0x1f1a434ca230f8d 0x1cec3e346318c62)) (q (w 0x9e612282788e77 0x1f1a34fc69f0f8d 0x27fc3e3486d9206 0x1d36122874c90df) (w 0x1f1a444c9a30f8d 0x25e43e3488b91b2 0x225e4a787c69127 0x721a3c245068d))))) (q (q (q (q (w 0x321c3e3401d848a 0x3a607487c6915f 0x1f1a06cc0d90f8d 0x9142b64187830e) (w 0x9be13787c6848b 0x1f1a072c0e50f8d 0x5d43e344bb8976 0x35606a87c682eb)) (q (w 0x5e22b6cab50f8d 0x215a0bcc2e11222 0x3c3e3c3ff0b4a 0x1243ff40118022) (w 0x12a455b48039006 0x2aa425484f30c22 0x80c58089c68c23 0x20e43ae883f113a))) (q (q (w 0x15642ab860d0b36 0x20e63ad886b0c1e 0x1f4625285510fa1 0x342469881bd06ed) (w 0x1d7442685e10a46 0x1d8c317875b10d6 0x21ac47e41bd95da 0xfdc06948b38eb6)) (q (w 0x2b3c6d0833887ef 0x34426f82549197 0x137e3b386430eba 0x28ba46bc1471065) (w 0x171c26648d9828e 0x25fc3b3867d0ae2 0x17243b1862f0eca 0x6d450f833891b7)))) (q (q (q (w 0x238e0b6825491bf 0x2022477c0cb151d 0x19fa401c803009a 0x16dc5f4467f87d6) (w 0xd3402288511126 0x412022c8890686 0x132a082c31b186e 0x10342db80eb0e9a)) (q (w 0x339c3f04343880a 0xfac0d187e08997 0x1d34265835c8e9b 0x22ea265c3eb1176) (w 0x2b4c212474d87d6 0x42e25b810b13b2 0x36c00581091181 0x1f9a06dc74d1a26))) (q (q (w 0x2a4c25bc5211b0e 0x20fc3ef87e315c6 0xb4c3f285cb0eba 0x132c2e083eb080a) (w 0xe741ae44cb98a2 0xd2c09a85850876 0x132c1e98bd50932 0x230420e8041008e)) (q (w 0x16a43a683eb063a 0x42c06f8bd70016 0x1d341f580db01be 0xe0c549404791c2) (w 0x36e3ef87e30fce 0x24b2023c463008d 0x5b414781b103ae 0x34a460a8d2681bf)))))) (q (q (q (q (q (w 0x1b2a085c0471576 0x32c088899719de 0x4d602687e68223 0x97a0d8c2070df9) (w 0x227420541d78b5e 0x5b4369438391e6 0x14ec28284c4873b 0x42409242eb85d6)) (q (w 0x1a9439c440b80de 0x14ca20ec535052a 0x14c2e9436b86d6 0x14141e5834c8877) (w 0x24c40eb826e8933 0x39c5e78b2883af 0x75c2d684c08997 0x130622386c083af))) (q (q (w 0x14d631085111105 0x13442f2817306d5 0x21343b38643038a 0x39c5f4436b8eba) (w 0x212420d87da8a77 0xfac1ee85cb0eb6 0x3dc0ad81248837 0x24ac17e87e50836)) (q (w 0xd3428483450632 0x23ac1768c31107a 0xc66176869d07da 0x6041e583710a95) (w 0x16dc17682d71142 0x1f920c0c31907da 0x6041f580e70652 0x204c35587968303)))) (q (q (q (w 0xd1c5ac87bd1022 0xd741e083c30716 0x31dc1cf843d06de 0x6060c083ed0632) (w 0x5c42d185550e05 0xb5e12a824f02da 0x1a72194c211195d 0x1a9a0c0c2ed0302)) (q (w 0x1434450834906e2 0x20f41f685b705da 0x1a9a1a3c3191862 0xdbe2db83491162) (w 0x2d941b8834308d5 0xdc61f685b306ba 0x16cc23783430c09 0x172c10b874a8687))) (q (q (w 0x27c3dd880b0f2a 0xf0c1a185210fca 0xdbc284850506e2 0x20f41f582ed0302) (w 0x30c41f68319073e 0x14ec2dd8847068e 0x6c00e8be88303 0xd7200ec2ed00f2)) (q (w 0x2c1758071183e 0x2b142db83ed104a 0x14141768405116e 0x2c1e0841085d7) (w 0xbb41f7835d104a 0xf0417143198a0a 0x21845f442e386ba 0x11b422d82e30632))))) (q (q (q (q (w 0xc66176850505d6 0x116c18c801d0931 0x7628282ed05d6 0x16dc17186310015) (w 0x3cc4638be9053e 0xbb400e88890a0a 0xa7e07f87da803b 0x164a171c43d1561)) (q (w 0xa1408c42eb8aca 0x16043a88478850b 0x2a18cc217076e 0xd0e644883b01c2) (w 0x35d43c589a50799 0x14a44dc8a2a868f 0xdbe677884f0892 0x18da1b8c89f06b9))) (q (q (w 0x29dc08e43b7806a 0xfb622084868787 0x2bac3198a91120d 0x17d429989bf0e62) (w 0x104616989dc87df 0x106e2e8895b095d 0x33ea22dca31061d 0x7741f7446b807a)) (q (w 0x111c13f8b4b04fa 0xf162f08833078a 0x15ea1f7c6190939 0x5ac3e3446d8746) (w 0x33c26284c705a6 0x19d41f883268933 0x7ec6c543278b82 0x21ac39385510ea6)))) (q (q (q (w 0x7ee3b1862f0eb6 0x107c24b83c90d4d 0x7cc6c543c98b66 0xd6c19341f3900e) (w 0x364443843278092 0xf8416a8ba6892f 0xff4200801702f6 0x1d7444e80cf07ca)) (q (w 0x12762ce89ec802f 0x1d94393870d09d1 0x5e2257c5510eb6 0x2dfc302417981a2) (w 0x1a52274c5df0b36 0x1002299cda1159e 0x119447a453b8bea 0x242c05e896a88cb))) (q (q (w 0x42e153810a817b 0x98a2a5c38f1475 0x29222aac2650306 0x11843b7860306e6) (w 0x15964f78a0c86e7 0x48636583bd0241 0x2124567855b0709 0x6c4ee438590d6)) (q (w 0xb5c5418c9c8037 0x168c11b823902e2 0xeda16bc24f04aa 0x3619d8333001a) (w 0x1f9a1dbcb310fb1 0x4c3ed458592d2 0x1b3c59f45938fb2 0xf2e1e583448b3b)))))))) (q (q (q (q (q (q (q (w 0x98a0e0c1c10f6d 0x99c072463196c2 0x16e62dc825c81cb 0xb420c2c1850f6d) (w 0x1a7a111c6250446 0x100a33ac33d16c2 0x11443eb44039382 0x129c011813288a3)) (q (w 0x3a60c480e88047 0x23c2099c5c11061 0x62616882cb047a 0x99c0ad8675108e) (w 0x124e16c84928597 0x2da2072c0e50fb5 0x2bfc3c744a7907e 0x20c43db46758fba))) (q (q (w 0x99c2aa82528d2b 0x1a7a2aac0d902b6 0x94a011c15b0046 0x8f42aa802301d2) (w 0x99c313881d01b2 0x1f62011c2cb02b6 0x99c011804d10ba 0x103c2c9402381ca)) (q (w 0x211a06cc7e5009b 0x99c5c781270f36 0x8c0b380e5081e 0x39434d80d88047) (w 0x18840c440d984ce 0x1a7c13380d9103a 0x3312011c15b0046 0x3663ad886b159e)))) (q (q (q (w 0x8e19e8b610045 0x1eda036c06d0f6d 0x1f8c1a089051a5e 0x1bcc41f8785191a) (w 0x1f841ef88290dda 0x301401187d70092 0x1f841678a7e81cb 0x124072832b0f8a)) (q (w 0x3960ad87dd04ea 0x3a602487150fc1 0x17dc63c8a9f1191 0x213466c87851582) (w 0x139c41486ed0de6 0x178422383df0fc2 0x394024802301d2 0x1c1433a41898fae))) (q (q (w 0x3dc03e88351092 0x245c0618127025a 0x1f1413a84470902 0x56c07281890656) (w 0x1acc57a8b2c80fb 0xeb463a889d109a 0x27b434b830d0efe 0x111c1ef87151286)) (q (w 0x1f8448b80d10bc2 0x2cf2072c0230092 0x31e44df8a9f0162 0x336438287850bf6) (w 0x1bb442486f3109a 0xc142f0841309ce 0x111c07287c5103e 0x18841ef80230092))))) (q (q (q (q (w 0x1f431187dd00fa 0x16fc26087dc80fb 0x12469187e10fbe 0x9d403e87db0f8a) (w 0xe4404c40e58fae 0x72c11481cd014e 0x30aa04cc07302ca 0x6261ae8467079e)) (q (w 0x1f740b38327140a 0x1f6c31080e50656 0x15c41a041cb80fa 0xa2c3ba85fa839b) (w 0x34bc0b282d10e42 0x124c3f0878f07d2 0x72c22381cd02e6 0x188429a85dd0f6e))) (q (q (w 0x8c02482750ae2 0x2e2a0b2c5e101ca 0x1f8a0e5c049020e 0x1a5c3f0416582ca) (w 0x39402484470762 0x27c43ee40e582ca 0x1f43ed80e502cb 0xc5c3ed407d84ea)) (q (w 0x1f9a03ec07d026a 0x39603e87d916f2 0x26b403ec07d0fb1 0x1e442018488839b) (w 0x101c096843d00f6 0x1c342d6815b01ce 0x22b43f787851062 0x15c403e82750e2a)))) (q (q (q (w 0x39429181cd0aa2 0xfac0ad84ca8453 0x9d411487db0266 0x2ca2099c1cd00fa) (w 0x176453585ad01ce 0x1f440781670c46 0x8a6072852304ea 0x4cc11486e10ebd)) (q (w 0xec44074133839a 0x20c431187ef0af6 0xb4c2d68a930bb2 0x39413a840d080e) (w 0x17dc21e80e700fa 0x3943b6871b0e8e 0x21ac646422980fa 0x734099822904a7))) (q (q (w 0x4ce2a880e50bc2 0x4244ee82f50015 0x6046a680e70396 0x39413a8b430fbe) (w 0x72e09987b700fa 0x7363ef81810fad 0x72c3ed87151686 0x1f407281330f6e)) (q (w 0x2ca2072c0490fc2 0x16b40ad80e714d6 0x220c28182750bb2 0x1f14195807d0c42) (w 0x1f607287e301ca 0x1eda072c0e702b9 0x22ac0054133923e 0x72e13e89e282bb)))))) (q (q (q (q (q (w 0x363c12885a31a55 0x10cc3fa422983b2 0x50c09d80a1014e 0x4ee04382bd0582) (w 0x216212cc2590ba5 0x21ac2f289a7092e 0x1d243a3884d0e4e 0x21cc2bd84490882)) (q (w 0xec42f08523094a 0xbfc06c42678aa2 0x9d630c846481b3 0x9f63ed809f09d5) (w 0x2e8a15ecba50fc9 0x54c07f8a1d0dfe 0xb2e28987b68583 0xb3e3db827318bd))) (q (q (w 0x206a18bc5a71005 0x1404c4341803a 0xe4602387d48133 0x7ca17cc45505f1) (w 0x156424d41f383ee 0x10760ee841c83ef 0xdba219c44715c9 0xc2c1c2436f82a6)) (q (w 0x460668010870b 0x136a1e4c5a90791 0x4540354465894a 0x15842f98c5c822b) (w 0x1edc02584a51102 0x1bc439686c30356 0x1bb441f8b69111e 0xb6409a83df19aa)))) (q (q (q (w 0x6ae28887b68097 0x1eda113c2270f6d 0x8743db417f82fe 0x8b611687b6843b) (w 0x1eda117c22f0f6d 0x14543db44898a16 0x125e28387b68927 0x1eda24dc4f50f6d)) (q (w 0x13ec3db44cb8a1a 0x13d628087b689b7 0x1eda139c2730f6d 0x8c43db426584ca) (w 0x87e10f87b68463 0x1eda03dc07b0f6d 0x2043db407f80fe 0x1d603a87b68103))) (q (q (w 0x1eda034c0690f6d 0x60c3db407180e2 0x6760ce87b68307 0x1eda0cfc19f0f6d) (w 0x1e43db41a18342 0x13ee4c987b680f3 0x1eda0ddc1bb0f6d 0x69c0c741bf837e)) (q (w 0x62e0d3818a831f 0x147a0c6c1a70319 0x69c28e4501834e 0x142e0d385188a0f) (w 0x13320d3c1a70a2d 0xe7449644cd8ae2 0x7ac0c5450d851e 0x10e2288c4c9098a))))) (q (q (q (q (w 0x2041a440f981f2 0x16241258bbc8a27 0xb64223889d1236 0x158429d8d608a2b) (w 0x20fc44e80cf05b2 0x134401c8d628a2f 0x5cc49185411a2a 0x2b45f6403980ce)) (q (w 0x29b2056c1b70366 0x196c1bf82c102a6 0x1c343ad88490ece 0x105a160c5cd0eca) (w 0xdfe12686890b4a 0x1c342f08b4b0581 0x17343ae8765109a 0x46c00782508583))) (q (q (w 0x1694334400f8196 0xb961b382e4882f 0xcc68e451987fe 0x1f0431a40339622) (w 0xa9c462451d90f6 0x994164451f8bd6 0x16942d085b48a6b 0x8960b9822507fa)) (q (w 0x14ee024807d0f59 0x89e113821f03a1 0x28a236c55308d9 0x18c201fc0a7007e) (w 0x14a46a840a381e6 0x1c04345844d0432 0x1a0a294c6870c66 0x40c3eb4541934e)))) (q (q (q (w 0x196c07f885f001e 0x1a0c42487670c86 0x21342f089a7153e 0x1d6c4358ac10eba) (w 0x1e9a2a9c7a30b9a 0xc5a2aac7b3013e 0x1f9c2078279013e 0x15546748551062f)) (q (w 0x1d6c424886b0aa6 0x14a22a9c5cd0026 0x17c5da405980b2 0x633681030002) (w 0x429685e70a81 0x125624a86728a53 0x17dc5a580590eb1 0x40c24a81f10d22))) (q (q (w 0x269c34288a30d06 0x1f9c54f85290bc2 0x18bc56087d904fa 0x21ac1c4897f0e1a) (w 0x1d8c33e884d1092 0x1d9c3ae875b0eca 0x4c2a9840f0b92 0x27c3f440598fae)) (q (w 0x154418387150fee 0x45202cc0590026 0xbf444a41038a46 0xe3c25c863c83e3) (w 0x1bf427984a9040e 0x2b9a103c31b0b86 0x9421c4cd370c9e 0x46a1c7c0c50472))))))) (q (q (q (q (q (q (w 0xd1201ac0350076 0x23b45eb403b8782 0x12e608188bc892b 0x11f2060c1310181) (w 0x2e5a098c31f0342 0x1045cb431f9712 0x16ac46e4041863a 0xbb42848b87008a)) (q (w 0xbd617a89dc808b 0x14a6203892f04b9 0x150624982730bb5 0x81a2a9cc61080d) (w 0x75c2ee45559156 0x3b6498826f01da 0xc7a0ebc5b70a21 0x7c00d426f87d6))) (q (q (w 0x4ac036890c8037 0x22404c401f824e 0x2661468a888113 0x176a093c7210555) (w 0x75c202412b8926 0x22b20ebc50905da 0xe2c1ca42ab9412 0x8bc4518920863f)) (q (w 0x233c32388b8872b 0x113a288c5391096 0x1442227c1731132 0x31ca288c22b09de) (w 0xb4c56e45898a42 0x33c46786a10516 0x14846bd8d608b6b 0x20fc2da82450fbe)))) (q (q (q (w 0x1d9c3ae8643113a 0x16fe3eb87a30b9e 0x1eca0c5c02b0315 0x20da086c805021a) (w 0x114c1b845d982c6 0x286c0c44371940a 0xd720c4c167140a 0x19041d784a106f2)) (q (w 0x1b403a800a86f3 0x7940f581c080db 0x1f8c15e87a280eb 0x7ae2e387dd0fae) (w 0xaf63f58aa10ff1 0x3606483f90019 0x367a1d7c1d51b25 0x24c1ae442b8856))) (q (q (w 0xfe01f80a5011a 0x1c5c3b24093878e 0x5e3e48016878f 0x110422485f50349) (w 0x114e0ad8936834b 0x297a2edc3a50915 0x11962528465061e 0x11fc2ed8aa70985)) (q (w 0x1c343b3865b02a6 0x8b4641447f8eca 0x11fe008847e8bd7 0x13d428982f102b9) (w 0xbc645481a10636 0x1e3a190c2d90641 0x67c0df45139a32 0x98a2f9c4db043e))))) (q (q (q (q (w 0x1324014837510de 0x12a424d8185098e 0x143c200437584ca 0x22743b3864304a2) (w 0xc2433d450f8eba 0x15c18183388c63 0x2d3c54e40578746 0xe940ee82930a6e)) (q (w 0xc0e2bf8cfd0afa 0x54c64b85db15b5 0x35942b38d308673 0x98229bc84d113a) (w 0x26c2077c0ef14b6 0x1d944bf892711b6 0xa22b3c7d70ba2 0x1f4c44b40298ef2))) (q (q (w 0x15fc28084568c67 0xed446d89e5130e 0x1d9c33e85c7042e 0x1d8c317876512fe) (w 0x2d8431942178b96 0x18dc49f86ca876b 0x1aa402980c5132e 0x1d9c32d878d023a)) (q (w 0x1d9438683ed0bb6 0x112455f44578ba2 0xfb426184568c67 0x1d9c32d878d0bb6) (w 0x17443b2870d0c66 0x8c3d1445782a6 0x24940ee85f68c7b 0x19a601187aa8c9f)))) (q (q (q (w 0xdfa148c28d0521 0x262c261437f82e6 0x1d9c32d89cd14da 0x1d94386815307da) (w 0xcde21c83368987 0x19d60e28aeb0bc9 0x31407e80390ed5 0x196c5ca878d023a)) (q (w 0x20fc3b386430cfa 0x1d944bf875d109a 0x44201cc0670ba2 0x47c08e80c501fa) (w 0x69416b411182a6 0x69604c83b10a56 0x5340a580af025d 0x24cc048c2b10122))) (q (q (w 0x197403d822d0bd6 0x2abc24583550806 0x21ac3868ac114da 0x1d9c3ad87650cbe) (w 0x200441385cf054e 0x10a41ad84811702 0x2002057c15b1146 0x2be0578b81028a)) (q (w 0x2be0578b810f5d 0xfcc08380d70181 0x744043800b0183 0x29405380950116) (w 0x1ec0ac822d007e 0x1c34245839f0806 0x74206bc5cf0eca 0x254045800b0182)))))) (q (q (w 0xfc05280a71186 0x1eba01fc22d054e 0x2bc1ae8b8101ae 0x17ac04880a48117) (w 0x2b0445182a7045a 0x197424384470fee 0x100c545807b02b2 0x197c24083db10fe)) (w 0x1fcc3ad886b0ece 0x17243b2870d154e 0x123 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,983027765271100895696043548713),(1,8412152194057900466201),(3,10201784453),(6,1012734087484126712123477106709),(7,93097618525725993520513029),(8,102770058244427991996243973),(9,8120885333),(11,4203860627723557076679684549769874286827601945),(12,6247705145132758223095811149037572),(13,118211795296389),(14,132506520821961),(15,828750302635278376),(16,66498447197157976790220944),(17,1253428),(18,8117454704923626340485),(19,9187564017932579938389),(20,4706086068665628226504392199807028),(25,7261795915662864304941758050148359),(26,1261046930004410375),(27,959367887646474292),(28,2535600807336101616843019987976217),(29,8892262999165077323912),(31,344402313515971480896177116021110133030952),(32,9076766475296462413959),(34,623997044287571266022015434804),(35,123709488275657),(36,2040039),(37,3800484190580992712726),(38,14228070487),(43,12101573062546967306247),(44,900786453511594037),(52,79723788034088),(53,126038375570805974517588009),(54,84122438541352),(56,110510113611816),(58,8744801627218558124072),(60,110510113595432),(61,84122371432488),(62,2039961),(63,110510650499112),(64,110511187370024),(65,122060220710935),(66,1022576255403432186992226877477),(68,95118024646789),(69,326706799546863620499862007664813793345560),(71,210014909112367),(72,326705304003099167915098963982800189194272),(73,68010120926460533521055879),(75,1153045214564843553),(76,1387177408666705940),(79,139102516093015),(80,932341889620869256),(81,117110337732660),(84,9445872497403912192160),(85,1044961022799651021),(86,517288354369541654765038866011408331571208),(88,25636085819),(90,1121518367771648213),(91,66498963705999737239019660),(92,17249017980),(93,4990005140187388196255666880643097),(94,76473634906646785942020149),(105,8458066892923630353929916713107506),(106,1032497607963904402924228911156),(108,933473288400235108748984180809),(109,9298240002411421466692),(110,1153045213625303200),(111,114858873898860501151326246),(112,117107988783156),(114,123709353820313),(116,136896781672521),(118,9445854479157917065268),(119,8117414167029421744180),(120,14295408774),(121,14295408692),(122,117107988668468),(124,1787969185918410761),(125,16711024712),(128,136905708413160),(129,126038375570812574338818089),(130,8523364150336397279385),(133,1139543211977138389),(134,623990696393653794982947364905),(136,871594416043354454721839702024),(137,3394592769462939885590),(138,126038375570809825559748649),(144,446469076620690924942808319312926490542096),(147,1607853794032132156),(148,15101305038),(149,1121531560635858984),(152,8781695141206379520040),(153,8892235968219316289576),(154,8322211925),(157,77680309926204510980604037),(158,1769943792292634630),(162,68727597703253),(164,1842040421409570860),(174,8523364146484884848772),(176,1153045214430683281),(178,136903627571296),(183,66526963793952),(186,71637304380335269904613428),(188,12545173134338767101957),(190,563016479042773062),(191,95118829191208),(192,125908377215129),(193,90718635196456),(194,125905154768936),(195,1085494519158644788),(196,1153054010859249817),(197,887303695665373225),(198,1026915284113858601),(199,1026915284114505769),(200,1540287703248216071),(205,119860794826897),(206,96218475716648),(207,127005338427432),(208,127004801294376),(209,1040455223410835663),(210,4103824452056878860647551577642950065563967508),(211,9150666052579048063017),(212,13909353997715435724841),(213,136905372803112),(215,12101501009351378804744),(216,8855477612803018834121),(220,611612505554079163135789662260),(221,8560118009300832780328),(222,126044426102868751072010293),(223,8560118009300832550952),(224,8560118009300698333224),(228,216057927548972),(229,210014103380027),(230,117108256833608),(231,188022327025683),(233,1387137825576951828),(235,616563358684819084082625814569),(236,558479892791279653),(237,13577312601636193280037),(239,1318928),(240,9445818460256972906672),(243,828760199582089268),(245,1080987069294248057),(246,1139547610023633080),(247,131957302001805),(248,1720571883592491111),(249,1720571877149515823),(251,4612194986215491715130),(252,1612345296145604655),(253,1697919188838514735),(255,136904298913844),(256,136904834842696),(257,14094915815910626803748),(258,1153024870445277344),(259,8855477612803018793106),(260,8265042127076673192023),(265,1783487578738401321),(267,4868350293625306349178532969783313),(269,7416311777694326096018),(270,11879702568),(271,132503030849576),(272,77380587498733948458238097),(273,8892344056810604716192),(274,32644723786275775565864980),(275,132503634845736),(276,7221300427444621390282419727613972),(277,139104396026033),(278,11879456808),(279,16174686248),(280,132503030603816),(281,8892267476372868399240),(285,1819488887564034066),(286,12550823988),(287,12013690932),(288,1085494519158989007),(289,544992185599729689),(290,881516075078474100315188273205),(297,227057540669543),(299,9335079445721427542201),(300,732949363769258257375692136484),(301,846777896962129972),(302,846777896961998900),(303,828760198978109492),(304,846774597487591476),(305,846777896022474804),(306,12415565864),(307,37783101291044113534754869),(308,136905372795095),(309,15237506057473787895815),(310,4612194980717128286281),(311,74357424376964631934189702),(312,25636487215),(313,16711622696),(314,1139543211977056444),(315,1153058410315161801),(316,1139537709519003701),(318,16980295801),(319,68727597793372),(320,16980385976),(322,1724896251146846228),(323,136904768676024),(324,9298267022916855414939),(328,1711436584052023349),(329,37480722248671019093557292),(331,4706083592785844875715963922743428),(332,1548462),(333,11363937476332505939988),(334,29319845686869884097708052),(335,14361501719),(336,4169401057655868694553),(337,563012083076882480),(338,139104395952301),(340,12684992564),(341,115457027923135758315503660),(342,3726625148993387438105),(343,16980353230),(347,1564845),(349,9335178524913833836729),(350,871594420360442074197576564761),(352,563016480385064985),(353,8412674679794732433556),(357,132506789158952),(359,1139547611433148456),(363,59489200073338491438781840408640299028),(366,33854018585800178959499308),(369,121504155836441),(370,11953940570858649591812),(372,9076883578784258318534),(373,72846488539933675336630447),(376,8523427204579470811176),(377,1031448024021835924),(378,1031442526463230085),(380,1153060607929016465),(385,4103799921153973253681326387725545456299016196),(387,8389599342),(395,5608368711288796930101),(396,34156139337704900969791505),(399,9445818463005751959728),(400,126035128889805807785943093),(402,963883583378350217),(403,1121520016971981000),(404,13577312601638340780073),(407,1783494178157273166),(410,16711622680),(411,119997988989665559324074002),(412,106395802811728734634450969),(414,10268876852),(416,76171514226785362506326217),(417,8449577176790337634356),(419,58491711198744486430295590488705859609),(423,14094960856855441358926),(425,1567320846489067599),(426,224306412503116),(428,14631403599),(433,4575211414528975315022),(437,933516806482952131245741875241),(439,4612194978517433819161),(440,9445818456958974992544),(441,77380587534781988608737468),(442,72544072604080680617803816),(443,63140865403075486146672815893079564334),(444,77379997225455333127299232),(445,138554573168781),(447,4650170931352864449880342329170961495587463209),(449,15384998935372755279892),(450,1860055372493676623),(451,4169459615997507534880),(452,402911105641748519751984099627510366617606),(455,1387137824704372755),(456,626470506219336878835113705648),(457,1135037413527888044),(458,1153060609002250280),(461,27203708975707365537128454),(462,10920963413135516311560),(467,1112492474402766900),(471,1657386790648520749),(474,125906430509108),(475,138552692973661),(478,33853465129440271045066768),(479,139103322169545),(481,14647975820014911553540),(482,63478344985926691619305081752636792905),(483,1697910391537475609),(484,633901168695811224612172939479),(485,8892312538760978399368),(486,1842001386330562566),(488,1040453574142926980),(490,16711622708),(498,13909259409475521249305),(500,11879186448),(502,1585335794821455904),(503,76473450434700800018743456),(504,1108009218089869447),(507,567611260820114472715144190373708519850005),(513,1080973871396167761),(517,7933005263191407755399),(520,118211795386437),(523,6896266878941755256873348539400196),(525,4464548955138304450577),(526,4575296993366718783546),(528,122060220711062),(529,1040453574143393942),(531,693323801554271511112816205844),(533,1860040528415645746),(534,1333088032240345093),(535,15385134047211947704346),(537,37783064352511172675223568),(538,9076807008792956420246),(540,1787969185918369801),(541,4464328261162229768199),(551,7221171720669131443227399329062953),(552,131954817900625),(553,101165338525829),(554,1153060607929049303),(555,37783396483983087184977945),(556,9445872508401713111253),(557,7748160274176829644269913694068742),(559,1013431426824708302),(562,3992277167598254620922107251150669480942895129),(565,2619698892536864374823),(566,13577312604388663615561),(568,16980090932),(569,76171514123198172359172303),(572,10330613552982870097937),(574,1071984270166769830),(575,62646766083234622011785610446172790793),(580,136904835899432),(583,4612194980716792684617),(585,136904835670056),(586,117111814430853),(587,132506789388328),(588,6896781907640951416353291023851545),(589,128108608659496),(590,210014305050707),(595,1878057676240879652),(597,9445872508401713119451),(599,7646748226159014099581837817479200),(600,4169459609949052469280),(601,1711436585461653596),(603,15100510317),(604,64379912125495115038236713),(605,1032497607963850357529677168692),(608,4612194981816908390485),(609,113945870621586525884981252),(613,128108474212392),(614,7464738912279247193402483138699281),(616,1387177408666705956),(621,132506789404712),(622,812186592452325402544458235908),(623,1697903792789823493),(624,70126220946838673094656133),(625,74357793388417197140459718),(627,3800484193329906098249),(628,107603732989098573951705156),(629,16980295892),(630,74357719596934553157288071),(632,1139547610023682263),(634,128108608430120),(635,124825723405297968874700804),(637,136901613223976),(638,30226466282644251840389124),(639,114859316620756203868667949),(640,9150666052578913615913),(643,9150666052579047833641),(645,8855486620552901754921),(646,114858873898860501151326216),(647,7647052798401369010130015748505620),(648,9445872508951670333652),(649,1261087065400090644),(650,126035128835760413234241589),(651,1032479775496354295908254785561),(652,6896821480613601838174692549230596),(653,16980385901),(654,122416283436329223074136068),(655,17181941979),(658,9076811512392852299977),(660,7707843075319765066406325224685620),(662,980559736458795251114854268969),(665,14093875488793274425412),(666,9445588753034395418664),(667,126038966321514534566322261),(669,16710942744),(670,77380144799410672321093833),(671,9335174023513430991036),(672,136905708085288),(674,1153060608197492910),(675,633901773896658347769571459273),(676,990909029500002454),(677,9076843046387410673871),(678,14020912673427523215380),(681,8265145764850865651860),(682,8855477612803018793113),(688,13134568225872584286281),(690,549501283859210310),(691,7379242627166844035089),(692,14094915813161847783486),(693,194076620808214),(694,120960574963764),(695,77380144848956866030076110),(700,120960574709908),(705,14094924821460748320806),(706,208924121595996),(708,139104395952237),(711,115154243088435036375621705),(712,6789194540628852023388),(713,14363033721),(714,633898146602546530434740592702),(716,13577312605488510935113),(718,4058720595963195686932),(723,1139537163924217958),(730,51180470761048302043058947027009708057),(732,1022420481855356980),(734,31133160651856074234175506),(735,5192923329040604130926931743514677),(738,1044949476249731207),(745,544961945942654984),(748,1153045212417097902),(749,1585329197751590944),(753,14094843756666717642772),(754,1711436585125765173),(757,855787295642624040),(759,1121518367436087494),(761,8892371076208741384232),(764,2039910),(766,455606669324576698553827295284),(767,1531345375045509140),(776,76473081517822177854128181),(788,213856219611140),(789,3481897),(790,216055242866692),(791,3481969),(792,99136086636484343516962823),(793,12987070839973862809632),(794,222652312633348),(795,224851335888900),(796,25692736177649662017519660),(797,15384967400829044949012),(798,426008),(799,30528513261094473681895444),(800,9445746393866841956512),(801,3547445),(802,126035128835757662777286697),(803,1139543212245459132),(804,1531274456948449300),(805,27204041017111690512547879),(806,732948758531360015135107252228),(807,14020088513051010760749),(810,37783101291041913840508953),(812,3514649),(813,3547417),(817,3252517),(819,3350821),(820,125351036878872),(822,3252519),(824,3350823),(825,188022595969046),(826,7707625168251068809559891589423157),(827,139102516748421),(828,1013432526134952140),(830,3547433),(831,8449599697538193727694),(832,216060075294796),(833,217707194990636),(834,222105241501740),(835,224854020571180),(836,8458014894000928654900112006651910),(839,1040449725718405270),(840,222657145061452),(841,37783027504065619404734508),(842,1121531562514907176),(844,1819522423272718380),(851,119860794851527),(852,544953148775776276),(854,3252549),(855,140754468946133),(856,3318085),(859,1153054008510218385),(860,3318087),(861,139103322169497),(862,1153060607928934560),(864,563012082741321820),(865,3481929),(866,99136086609449551411879961),(867,27204004159657838140555282),(868,218259904036963),(869,217709342736460),(870,911158025127088011675156414480),(872,1878068121400131634),(874,141304223629408),(876,3318097),(877,3318109),(878,227056735281190),(879,10330505473188882989061),(881,1085497268072390852),(882,1116994422614433833),(883,7933032307332046069895),(884,1720577375378997295),(885,3579082728200118861844),(887,1153060608667197628),(889,3514711),(891,8892371100951109099721),(892,210014304854078),(894,1071983720276877513),(902,3514721),(903,762589200042650530363560067078),(905,1040453574142902404),(906,62129319895113),(908,120960709206068),(910,15385071001765033975876),(911,123709488275508),(913,9187564039927376830671),(915,3383655),(917,3449191),(919,945901042579129439504902488117),(921,6896712542192339286123809593303060),(922,11363757328498919055401),(925,8560320691626237272116),(926,33854018585810625662386222),(928,544968543817842708),(935,114859316620756205881958445),(938,37480722248663321169739820),(939,13577312605488041173069),(940,940933566386332928225162371080),(944,490926998093725742),(948,8523364153085175996551),(951,9445872497405590012092),(952,3210116288539160379400),(953,139104999972916),(955,846777894210412596),(956,1022420481855488052),(957,8744680032226770059404),(958,140754468831445),(972,1032498819066385770107799896116),(975,1139543212379906212),(976,68727597793340),(986,564567156693471051244406833204),(988,1787975784867209222),(991,9445872497402301284404),(993,1531274456545533971),(996,37782363340203724858834988),(997,139104932700357),(998,1153060609606819892),(999,114860497212371975625351241),(1000,886463599752058956056598528072),(1001,10000318516),(1034,12415565848),(1040,524947030216791854562606645380),(1044,1540287703248683081),(1045,13429734148748914294845),(1046,1139548160517644476),(1047,29319845655349634978226196),(1049,25636610110),(1052,933440945502228514137323290677),(1055,3416421),(1056,3210048738393241862152),(1057,1139543212245655604),(1058,11363577188362718978073),(1060,3383639),(1062,3416445),(1065,4612235516962065317920),(1066,103366442246196),(1067,11363577184513824161817),(1069,139104395952302),(1070,139102516609076),(1071,188022327238678),(1073,120960574963846),(1074,138003474981012),(1075,77380587629365827590594708),(1076,139100570148916),(1077,3383679),(1078,576944441355415021356473024564),(1081,4612194984565821636688),(1082,188022327394329),(1083,141303955292256),(1084,136905708413157),(1086,84627943648308485461057558),(1087,66526963695648),(1090,3449175),(1091,250091696365813768841123405844),(1093,959370087072161844),(1094,4501514517374382506016),(1096,228704928890905),(1098,1720571877821046854),(1101,27716960366),(1102,3416405),(1105,12416393256),(1106,12415467544),(1107,9445872500154973159584),(1109,1040449724912705683),(1110,25636610158),(1111,950360687451996212),(1113,207266331369551),(1114,968384434159108228),(1116,76473450461726246140805320),(1119,68727597662260),(1121,990895282383364229),(1124,33853944789819433645621292),(1125,14094789721716653891592),(1126,549501284194312233),(1127,9445872508951536042172),(1128,762601591790587523640028348420),(1129,3320765255823988736044),(1130,140754200223928),(1131,210015109783575),(1132,68727597178903),(1134,76171182117838041390915780),(1135,446499651826177397732060062507843207897096),(1136,120960709206164),(1137,11363464594522804396052),(1138,9445872497403912134830),(1139,210014305050686),(1140,139102516822164),(1142,14832804046),(1143,11363433067675876794373),(1145,3416373),(1147,16980517069),(1149,500944830533512696605728723771656488951816),(1151,9297843613625530097688),(1152,968389928563171462),(1155,25636331582),(1156,25636094003),(1159,13134545706772720951337),(1161,563012083210911792),(1162,309519166071345247860969291820),(1163,4612194978517433884692),(1169,89464237222577360865640473),(1170,563017031751532604),(1173,117108257235078),(1174,208915598770236),(1176,136901614051380),(1178,27808430103891370167140360),(1184,29319845686892426971840520),(1186,3449161),(1188,34155733486834876428845064),(1190,83568588398613),(1192,95668719894569),(1193,76171182117838041390874820),(1195,37783433305410893599178784),(1196,30226466255621554296102916),(1198,1535771458297954312),(1199,37480722248663321505382449),(1200,549492487027671072),(1201,29319845686869884097691656),(1202,25637642431),(1204,208915598770268),(1207,1153025970023956541),(1208,131956697178221),(1209,12987016787981905764384),(1213,391851652635893768),(1214,3800466176181677662233),(1215,3514697),(1217,1121528813736173783),(1219,12101424440460527869977),(1221,12987070831176427577376),(1222,626467786025530756280627101897),(1223,558480992504234021),(1226,33854018585804027250196524),(1227,218254266122244),(1228,115464517386801925805645892),(1229,1531274456545517588),(1231,633901471333153050184327233708),(1232,31133566403653505653219348),(1235,14020088513050473570349),(1236,12101392913613734617113),(1237,1031448024021803156),(1239,1121520017173307605),(1240,125357748035653),(1241,1711436586065436741),(1242,1153060608197533870),(1243,1121528813736173752),(1245,210019539697774),(1246,7674566190327542120488),(1249,9187564039927376380049),(1250,193520556703769),(1252,1139547610023649464),(1254,10330505466592283009046),(1255,10330415389651463372805),(1258,12101501001654058950673),(1259,1531291498975887380),(1261,9335137996365679403184),(1262,118211795779732),(1265,210014103388219),(1268,1612349146651058246),(1270,210014909112423),(1276,1108003719121903763),(1281,1153045212014444718),(1283,15238334719805224435752),(1284,4095641104608263618604),(1286,1612350795918647366),(1288,1040449725516685447),(1289,1139547611097391305),(1291,37480832969660160073408558),(1293,1153045214363574432),(1294,188022595969049),(1299,68727597662268),(1300,118207768879236),(1302,210014305050715),(1303,8389599294),(1304,14094785211521567408204),(1306,9076843046387410583663),(1308,139102919499972),(1310,1080990368634101844),(1312,3136320334185749331972),(1313,9076870068535266394247),(1314,563012082741149744),(1317,9335174022963004088520),(1318,1153054008375967889),(1319,12818817145),(1320,8892371100950437871782),(1323,1612349146651205670),(1326,1612345298226036774),(1328,14094452003978718593133),(1329,8855121781692070961176),(1330,8855391997672062066729),(1331,8412724226537056411780),(1332,1013432526336352460),(1337,140754200363223),(1338,1121528813467541688),(1339,218254736023556),(1341,4464440867097980248089),(1342,131404458336377),(1344,871547570167767815652068655136),(1345,31131979875570177766735876),(1347,13577312605485356417069),(1349,1837530776884428881),(1354,1711436585461653564),(1356,193520556802073),(1357,563003285909782560),(1358,1531277205727518788),(1359,25636610095),(1360,12987768889119206875161),(1361,4464621025927622893593),(1363,1585320401255964704),(1367,12986944723789791436832),(1368,66526963793945),(1372,1139527817807634633),(1374,99135643833552435346219033),(1376,3129403),(1377,14647975849153043628057),(1380,1153060608063275196),(1383,210015110176847),(1385,981902929958609095),(1386,174278633439308),(1387,102762089251001896586608646),(1388,4132331908230449299472),(1390,4464494909193460293657),(1391,33853243727977340482420752),(1392,1040453574143393993),(1396,25390246441303524251942918),(1397,33853944789827131569438764),(1398,1878069770868924493),(1399,1612345298024325127),(1400,1612345298225864751),(1401,563003285909766176),(1403,959367886438342792),(1404,1878069770869030957),(1405,544953148775759880),(1406,544953148775776264),(1409,1603340847884836932),(1411,17247993968),(1412,1603336998922854436),(1413,1044945627757215825),(1414,15385071001762416369684),(1417,990910129817288852),(1420,13208332681418425835527),(1421,1531274456948449348),(1422,34156213124709237045723168),(1423,1040453574143418569),(1424,122060220317767),(1425,1153022671488278589),(1426,15034212557),(1427,8560329699926614810760),(1428,8412674679794329354372),(1429,14647975849153043570705),(1431,4169401049957139685396),(1433,8560221605838304977032),(1434,70126110207819738898301060),(1435,8892375589155761168519),(1437,70126110207823587592184006),(1440,2535603291982257610035363467460649),(1441,563012082741321769),(1442,1134969235417374761),(1443,1135039062929604649),(1444,14020088496554443702318),(1445,14021110831815758454861),(1446,544975688764145681),(1448,123709354033173),(1449,1612345298024800335),(1450,108211847827261846859669536),(1451,841824919265759784256474759172),(1453,136905372795064),(1455,1585320400047513617),(1456,1548340),(1458,139103053717710),(1461,8412399899736201928725),(1464,9445872513900143747292),(1465,16980287635),(1469,31133418915284153847250952),(1470,77380144830941916288123055),(1472,544997683828957216),(1473,139104933036216),(1474,1139547611097391288),(1478,13208377720165357969481),(1480,13134644792563807584292),(1482,4464440851152645595156),(1483,1108003720128938134),(1486,139104932782264),(1487,210014909112399),(1490,544997683828957209),(1493,120960709206212),(1496,12101573059248096747537),(1503,1603340847884836900),(1505,4612122917624860639254),(1507,68727597809726),(1508,1657386790648389669),(1509,4464575992129231691817),(1510,120960574963845),(1513,193521630584849),(1515,120960574890117),(1517,8781695141208057897161),(1522,74357830281905344559308966),(1524,1031441426750709908),(1529,1108003719927685270),(1530,1013411081497002132),(1531,99134869016251544262352917),(1537,117112082899092),(1543,1080994217999245484),(1545,9335137996365948010660),(1548,1585329197751148561),(1550,139102651064473),(1562,1837521980522930254),(1565,495449290693918752),(1566,7674768869354546274440),(1570,139102516822212),(1574,9150634525732254580777),(1576,1031445275377049801),(1579,8892375602350102446216),(1581,13134969048988199067689),(1584,123160269398222),(1587,1139548160517439581),(1591,4612231016111485501508),(1593,139104396083420),(1594,1842018980395655174),(1595,123709689569481),(1596,14020088513049064284205),(1597,193520556646417),(1604,1031442526463664276),(1606,210015110439015),(1611,12987016787981436035104),(1613,1153045214430617760),(1615,139102516822037),(1620,1139534415213011092),(1625,633901773527669423098173849748),(1627,10920936384940078211079),(1629,31133566511758590756855849),(1630,11363649242107862130708),(1635,1324083581899038729),(1638,140752589652176),(1639,132506252386505),(1648,27203967239142594794635270),(1649,122060220211335),(1651,1040455223679312073),(1652,1720563081526566937),(1653,188022327492633),(1655,193520556679200),(1656,1139547611097530583),(1662,13577312605487772540976),(1666,3542193746401240399948),(1667,1153051809486839968),(1668,207266130042959),(1669,1540278906820091977),(1672,1720442135448633391),(1673,990909029500002437),(1674,10920927384338698674184),(1681,1121522215726686392),(1683,1139534415213011140),(1685,1603336999258267693),(1686,31131795439656287464644612),(1687,107598198429891477224464425),(1688,1711436585126027349),(1691,10920801280799883427865),(1694,162179173105668),(1696,900803494196871191),(1699,4612194985663789342737),(1700,4501514517374382506009),(1703,34156176249234388490338350),(1706,11363649245956354228265),(1709,115456917242671316058193964),(1710,12101482989454908489736),(1711,210014909030479),(1715,12544348975607361216585),(1716,1540287703517159497),(1717,15385048483766427336781),(1718,14020088513050138288205),(1719,12101424440460393652249),(1720,10920756244804012417032),(1727,1657386792661942317),(1728,123324010913297663592710189),(1731,16980476129),(1735,558479892791279660),(1739,10330568516986596392967),(1744,210015110160455),(1745,1657386792527462447),(1748,10920792269752002215943)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693899 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10f4223803f0fed 0x100c03d8159090e 0x2441ad887f073e 0x1e942e487650e1a) (w 0x2e9401fc08b0fd2 0x2461988b568117 0x200204ac48b0742 0x1d9c32d808b1542)) (q (w 0xfc2e887650e1a 0x325c23f8afa8117 0x190c3f487f3019e 0x1c343ae889d0ece) (w 0x22c052c5d10eca 0x5644de403f807e 0xe7c201807b011a 0x173c3b2870d0916))) (q (q (w 0xfc5c087af0117 0x2002057cba5011b 0x2342e880af078e 0x29404587a4811b) (w 0xe5201fc03f011a 0x2c1c168408b8c36 0x21c51481230272 0x22c3ce807b0466)) (q (w 0x15c4451822f02b6 0x1c34245839f011b 0x15a2052c5c90eca 0x14843d582b105b2) (w 0xa9c63988cf0d6e 0x2943c487b30c36 0xecc1d0843d0866 0xfc2b8848b090e)))) (q (q (q (w 0x1d6c435875d107e 0x2962e487650e1a 0x28a42f581390245 0x22c40288330562) (w 0x8c405380871146 0xecc3c9807b02b2 0x2943d3848b073e 0x1d6c3b2886b0e1a)) (q (w 0x25201fc03f0b92 0x2abc57d805d00aa 0x1c343ae889d019e 0x1ada04ac5d10eca) (w 0x1f62052c61b054e 0xfe3eb803f012a 0x3426483af0535 0x30d425488d30936))) (q (q (w 0x1be43ef85590fc2 0x242441c860f11ce 0x230c2f588210562 0x2b043c7807b045a) (w 0x1f9c15387e317a6 0x1d6c43587670c86 0x18bc3b2870d12fe 0x111c21e85cf0ec6)) (q (w 0x120c0a78445087e 0xeda03dc8a5007e 0x23203dc07b0116 0xecc228822f0b22) (w 0x53c4528485073e 0x1ec2e787650e1a 0x1ee3eb87a3007e 0x1ba2045c0b11089))))) (q (q (q (q (w 0x1d8c317875b10d6 0xfc0a9807a811b 0x2c1c288403f8fb2 0x341ff407b8fce) (w 0x17c520835507f6 0xccc19d835f0602 0xac16982f7153a 0x10ba006c4c7098a)) (q (w 0x17a44f18283087e 0xb6c3aa82931482 0x13640d6833b05aa 0x148400684a3171a) (w 0xca467e85991afe 0x1d7444e86310aa2 0x25fc3ad886b0e4e 0x17443b1862f0eca))) (q (q (w 0xfc3f083b1095a 0x171c01f85070fc6 0x2f2a006c1450fae 0xae3f087df1362) (w 0xaa02fc1cb1b1d 0x1662006c03f001a 0x18bc3ad886b14c2 0x5b412c40958ec6)) (q (w 0x14b4469866d042a 0x10fc22280950aae 0x2b04242808d087a 0x1d6c43587670cfa) (w 0x1d8c31787650e1a 0xfc15383b10ba2 0x1f9a006c00d099e 0x1f8c0068095828a)))) (q (q (q (w 0xe3420f400d8fae 0x177c158831f0b2a 0xb3415785a90b66 0x8ac29c88cf0c02) (w 0x15c43f38b07054e 0xac69783c502b6 0x1d74426883f0fc2 0x1d94386875b10d6)) (q (w 0x1f7a015c5710ba2 0x1f9c03d8b07089e 0x20fc01581450ae2 0x3401f85d10eba) (w 0x341e387a2801b 0x9c4469400d8ba2 0x343eb402b9412 0x93c4c78250801b))) (q (q (w 0x1ac4173899880f7 0x355439b817115d6 0x1794146836b09a2 0x1d9c32181c5046e) (w 0x1d6c435875d109a 0x11242f0876512fe 0x17e43f240a78882 0xc4c09e86b4815f)) (q (w 0x2b4c599835c8183 0x48e24485d681af 0x12a427785390931 0x304c0c584c4825f) (w 0x140c29c8b710b62 0x169431f41398c26 0x1f720a5c1731342 0x14f4193414d808e)))))) (q (q (q (q (q (w 0xab440741598c3e 0x284c52587d88317 0x1f7a0d6ccf10a06 0x140c5c281ad004e) (w 0xcac533402799e2 0x2eac5e6887901f6 0x15c42e0843d07d6 0x9cc2ee41ad8fb2)) (q (w 0x18840e5c1ab038b 0x111c0c587a88457 0x21e407d822b021a 0x170401381ad07ea) (w 0xedc3ee40278ae2 0x1f7c15687a2821b 0x1f6416782a50272 0x2d42b885c101f6))) (q (q (w 0x2d4086843d004e 0x27b2013c43d004e 0x53c3d187e1050a 0xadc68380f701f6) (w 0x292c6078bf30656 0x147c2ef84bd06ba 0x1df435787cb14e6 0x2eac47080c30c2e)) (q (w 0x1704024843d07d6 0x17a44af418b804e 0x352461d83870962 0x8020d6c55102a6) (w 0x17042ea87e3165e 0x8ce06784ad0c2e 0x1f62141cb2f0fad 0x8ce013818b0466)))) (q (q (q (w 0x8cc091c2730245 0x32ca119c6170b82 0x77c30381ef016e 0x142c19580fb0632) (w 0x17b425585c10baa 0xa9c30385210c06 0x2de30b8049019e 0x1f62141c2830fc5)) (q (w 0x235205bc43d016e 0x8cc05b828584e6 0x1e8c013818b0c2e 0x314414140b78fba) (w 0x30c0248b47087a 0x1e920c5c43d11c2 0x190c395862f034a 0x1e1c3c0878318a2))) (q (q (w 0x1ebc5a18c8d0f56 0x1240c587ad0f66 0x23840618027016e 0x1eaa013c7dd087a) (w 0x1a54533418b84ce 0x2f3401382730a82 0x10f41f580b51756 0x111c40040278b82)) (q (w 0x111c3ff40b5904e 0x23fc3d341a59046 0x99e14788e28467 0x9e05b80270219) (w 0x2de18083090735 0x1f92086c4930bb9 0x11dc33f4027804e 0x23343e4428388ea))))) (q (q (q (q (w 0x26416b85f508da 0x190c395862f04ce 0x27b43c387810f06 0x1b0c46f429b8bc2) (w 0x156448a42cd8c56 0xa163118284859f 0xaea168c0270fca 0x58c35e42bb8792)) (q (w 0x13c415d847706ba 0xaee31180491392 0x200451e8a651225 0x1f8414d87d685af) (w 0x291214dc7e3019e 0xa6c3d687af14c6 0x31dc1b68bab05ae 0x128450d835d073e))) (q (q (w 0x1f9c0b181611936 0x1f9402486230576 0xa6e01382d1087a 0x5641ae83cf1999) (w 0xa6c30f843d0e46 0xdc2013c0270fca 0x18940c441598c4a 0x9c03e87e48313)) (q (w 0xf8c1f085bc804f 0xa3414786828537 0xd6c18a83ca85a3 0xb5e24a807905de) (w 0x23cc44e899b1979 0xb9e0a9882e85b7 0x273453b8a9f05a1 0x1c44382865b10d6)))) (q (q (q (w 0x54c0658a9915e6 0xc060b1837085ef 0x11544ed8ad30721 0xc6c27043138c32) (w 0x3ae07582f4862b 0x41c514806d08a5 0x6840df401f803e 0x41e31784cc80db)) (q (w 0xd5c17483c11675 0x15442ce41a189f2 0xbd60a9859c85d3 0xec418fc5e11a91) (w 0x20043f488050653 0xbd2198c7a70ffe 0xff42fb83e103ee 0x1c1c146889d109a))) (q (q (w 0x33c1d8897312ae 0x12441181530bc2 0x265c56082128667 0x2524382830910d6) (w 0xec40338973163a 0x2cbc0a980cb018a 0x1fa40248a3d0ffe 0x6d2109c7a71002)) (q (w 0x258a0dac19503e6 0x168458c433b80ce 0x227439383fd15ae 0xcb432986510742) (w 0x19c49a811f0676 0x2574200433b82a6 0x1c9c4f483fc86af 0xcb43298651113a))))))) (q (q (q (q (q (q (w 0x261a196c935023e 0x227436183fd0536 0x19c1ab86530cae 0x208c13688168537) (w 0x2e5a136c049103e 0x3dc393886b03e2 0x17044b9829d0e0a 0x7c63f181530762)) (q (w 0x2c746bf81f30431 0x18bc31685510d1a 0x154031872710d6 0x12344a087050e16) (w 0x32c06283b102a6 0x7c4061840905a6 0xcc41f5869504da 0x1242e082731706))) (q (q (w 0x1c1c12584a6853b 0x20640a98a9915e6 0x1024169829d104e 0xcc41f581f10186) (w 0x1a545c1804904da 0x207a0f8c5c104e6 0x9cc5c180490666 0x9c3f281f10b82)) (q (w 0x54c06782e884db 0x206428a8890853b 0x7c4136829d104e 0x9cc34a8b83004e) (w 0x1eca0f8c7e50b82 0x7c43d687af0316 0x1241398b830d2a 0x2ea0c5c7e50b82)))) (q (q (q (w 0xfac1d885c102a6 0xf7437587d88177 0x1b1407b82fd084a 0x1c2432d89450236) (w 0xec403384850e22 0x2ec10980cf0b82 0xbdc17340bb8fc6 0x62c05d87a283e3)) (q (w 0x2e0a05dc7e5004e 0x2ec3eb418b84e6 0x1f942e0818a8177 0x170413986948317) (w 0x12cc2c788728427 0x203c136c5510a46 0x84c02482851022 0xa14409429d8fce))) (q (q (w 0x2ec3f28027053a 0xa0a0c5c7d70316 0xc9c4d7847708be 0xa0e3f280bb0fba) (w 0x204c407826d10ed 0x175431180491022 0x170401382830a16 0x1f94024818b0176)) (q (w 0xa0e23482ba84db 0x25e1cf80970659 0x2ec3ee82830fc9 0x1e3c1cf8d468507) (w 0x21f20b0c1610942 0x127c14d86a70106 0x4a42338477012e 0x1f64067816302c2))))) (q (q (q (q (w 0x188c3f080670aa2 0x1f9c3f183270092 0x2ec01387dd0506 0x1e8c13687e50316) (w 0x20e3f2807d0fae 0x1f7a04bc5c10a81 0x188c08640bb8d82 0xe342f7410d84e6)) (q (w 0x28e45b2898d15a6 0xfac55c82ed18a2 0x20c04b87e482c3 0x3c423985c48317) (w 0x188c13b40f191da 0x5843f3426d8b82 0xfac62241618a12 0x167c44d871a8507))) (q (q (w 0xa0c16989a1121e 0x1f7c3f387e30aa2 0x10c41ac428382c2 0xbf435a85ef0fa2) (w 0x1c9c65b8a0d027a 0x243c392871b0cfa 0x27744708c0305a6 0x1f7c0b982830186)) (q (w 0x1f8c20783eb02c2 0x2e413b413d8656 0x34b444341618b82 0x149c1708a57093a) (w 0x8940a587290efe 0x17e42a887d905b6 0x33c3ec414b8fbe 0x4f40b0814b044b)))) (q (q (q (w 0x3c209ec7e30bf2 0x31441768c890a12 0x17e405d85f10902 0x253417a40bb8fc6) (w 0x1f8c2fc85510fb2 0x2ee3d1813d0176 0x1f9c078c3bf0fb9 0x1f7a0a5c0bb027b)) (q (w 0x1f7413689711682 0x17843f185f90aa2 0x1f9401380bb0296 0x1f9403e818b0106) (w 0x6ac13982868107 0x2bcc5918a9a8177 0x2ec041414b82a6 0xab43ff40bb8fca))) (q (q (w 0x586024853b102e 0x1f9a0c5ca4b0fc9 0x9c3d1818b03e2 0x140c2b880fb0176) (w 0xcea0c5c0830fca 0x7c63d587fd16d6 0x3ec0f882ad0fb1 0x62c0b087a30ae2)) (q (w 0x3ec05d80270a06 0x29cc3f280830ae2 0x9e3f280830c42 0x5863ee86210601) (w 0x62e3ec82ad0fbd 0x140c0b0857101f6 0x1f9401382690f46 0x3ea013c0bb0106)))))) (q (q (q (q (q (w 0x20c2b880270656 0x9e3f2807d0fca 0x1c9c135819909b1 0x1b2c33683770eda) (w 0x1e044428cea8107 0xc2c2b240bb991a 0x1cac57841618bc2 0x22b404182a30f02)) (q (w 0x129429185510bc2 0xf7c05d408382c2 0xc440298da88177 0x18945be85d882c3) (w 0x99c04c8d5a8333 0x1bd437986430f0a 0x44c675844b0886 0x33c1ef80ff0bc2))) (q (q (w 0x87415f88e48227 0xecc5bd41f1858a 0x16b42a3426980ca 0x1e8a135c5d50b52) (w 0x124c0e2426d80fa 0x9de3868346838b 0x1752141c0270fb5 0xcac10087df0682)) (q (w 0x27142b582c88403 0x9cc05481f101fe 0xec4153846f0c2e 0x20443f888230a76) (w 0x1f6a0f8c7db0092 0x100c44642858e2a 0x180c0a7815f0bbe 0xa9c23786170152)))) (q (q (q (w 0x9cc14287ed0fee 0x2a601387e503e2 0x1f9405480b90389 0x9c3ed81350fb2) (w 0x1fc4150853a8153 0x9c3ed80491022 0x1f5a05cc7e50152 0x9c3ed815f8e2a)) (q (w 0xc643c740b98172 0xd740f280a10fba 0xcfc60780c303de 0x9ac0eb85210f96) (w 0x19dc377876f10ce 0xa9c23786170a3e 0x2a405c87e70fca 0x2863f2807d0f46))) (q (q (w 0x4d405084eb1009 0x2863f180270fb6 0xd3420285b711b9 0x2f5c0eb40a985da) (w 0x71613981ec8173 0x7b4153853f04ad 0x31dc66641d78fce 0x7140eb80b908b2)) (q (w 0x2843f3861508d2 0x1f6c09a87d90fca 0x21ac39740a1804e 0x2f0c3838705109a) (w 0x3fc0a9836f138a 0x20443f883b10bc2 0x28414187e50092 0x122402781be8173))))) (q (q (q (q (w 0xf343f78193022e 0x16841aa808309b2 0x105433981530bb6 0x644395810f1a82) (w 0x17843bf884d1696 0x1e0444287850e1a 0x154445687870cb6 0x30643c8822d0e2a)) (q (w 0x22b413987850e1a 0x2e410485510e2a 0x2e605082830fca 0x110405480830fbd) (w 0x2d2c24985f1087a 0x1fc2f0877f109a 0x1e143868c190f1e 0x1c3454c8551115a))) (q (q (w 0x1f742a888ad0f0a 0x1f9405080b90bf2 0x1c400540838506 0x20c3f1407980f2) (w 0x2a632c82768107 0x17e405487851919 0x284041828302a6 0x9b43f187dd0fca)) (q (w 0x3a43eb40838fca 0x2a63f280270fb6 0x2a43f2810d0105 0x188c5a182008173) (w 0x2e405085f90be2 0x20e3f280830152 0x1f8a054c26d0fc9 0x17e2041c7d90106)))) (q (q (q (w 0x20c14187e50176 0x20e3f180a90142 0x286041822b0fc9 0x2ba054c2a50271) (w 0x3ec14180a112fa 0x2e604185710fca 0x7b423080a904ad 0x1f9401387dd09d6)) (q (w 0x2a619580a10106 0xa7c18280671081 0x9e14180a1004e 0x5443c784631385) (w 0x44c3ec40e9829e 0x2bc3ee802701d2 0x28404180a90fce 0x3ec05c87e50506))) (q (q (w 0x9e04185710fca 0x4d43f381ed0fb1 0x9c3d140838fba 0x1372013c7e500fa) (w 0x754543407d807a 0x1f8c5d280268143 0x14b2054c7a30fba 0x155c2f388ef14ee)) (q (w 0x183c30689091582 0x2e643e80af828e 0xe407e85570181 0x1f40d94039915a) (w 0x1a1412586b10c6a 0x1d9c33e8291124a 0x1d944bf875d109a 0x344203ec0270b9e)))))))) (q (q (q (q (q (q (q (w 0x2e2060c2111ae2 0x1d8c31786430cb6 0x173c3b3875b10d6 0x169c41140b9804e) (w 0xbfc1d1898681fb 0x44e2e187e0821b 0x30c08bcca90fcd 0x187417c878e8273)) (q (w 0x51c1698bb0828f 0x25fc3f381479a4e 0x2a401385c90eca 0xebc5e482548323) (w 0x22c0468682837f 0x33c0df875b10d6 0x1d9c32187630c5e 0x47c02e86a914ee))) (q (q (w 0x17243b3865b019e 0xeac048408b804e 0x15402e808b0746 0x196c3ec80cf023e) (w 0x17243ae889d0ece 0xd7202ac191004e 0x126c05e80ab0a96 0x146c122408b8952)) (q (w 0xd7423b88a6811b 0x22c24c80bd0a86 0x1f8404684a90936 0x190c19587d90c3a) (w 0x1d7441f889d0ece 0x44c0a780270b92 0x64402a80a90fce 0x2bc5ca40558fb6)))) (q (q (q (w 0x51c3ec80cf10fa 0x1d9c321865b0152 0x1d944bf875b10d6 0x9c2e487630c5e) (w 0x1563f380550fb6 0x47c08c80f90d05 0x22e321865b0132 0x178404789a716a2)) (q (w 0x21ac3ae884d0ece 0xfac01385c90eb6 0xfc40348092811b 0xfac3c7822d10c6) (w 0x53c0a8811308c6 0x5a034c7db011a 0x33c19080991166 0x17844d387670c86))) (q (q (w 0x9c2e4875d109a 0x1d6c435808f0fb2 0x1542f080a900d2 0x238200bc0270b92) (w 0x33c01c406988c6 0x1d9c32d8b95023a 0x9c2e4875b10d6 0x924215403980ce)) (q (w 0x137401e844d0366 0x1ab436489970db6 0x19f43ad86830d0a 0x17243b2897f0ece) (w 0x2360628067004e 0x2463ad886b1581 0x1d644d3808d00f9 0x25fc033875d109a))))) (q (q (q (q (w 0x31401385c90eca 0xf42bb898680fb 0xc1c03e89231a2a 0x3140488683132e) (w 0x2e405786df0236 0x12042f080c1134e 0x190c33e865b0152 0x21ac3ae884d0ece)) (q (w 0x18bc3b2897f0eb6 0x19c01385c90ec6 0x5e00b80550072 0xe60e981db04a9) (w 0x8dc26b846b09b1 0x15602f824f0b46 0x179c3a086910d31 0x23c1d183ab0b3e))) (q (q (w 0x190c02a81c703f6 0x15443ad886b0e4e 0x1f601385c90ece 0x1f401cc0a10071) (w 0x1d8c31787670c86 0x1f62a880270b92 0x30c06781170fb1 0x5c05487db00fa)) (q (w 0x236129875a80fb 0x24e01380918b92 0x1f6a03ec01700fa 0x30c06787d900d2) (w 0x1c3a034c027172a 0x21ac3b3864300be 0x154401c40a18eb6 0x46c09c87d88073)))) (q (q (q (w 0x1a405787db10fa 0x21ac3b386430cb6 0x17243b1862f0eb6 0x1f40548067004e) (w 0x16200bc0170126 0x5e01380170656 0x1f8a034c059004d 0x236408d4017802e)) (q (w 0x1d9c32d807d823e 0x5c3d140a98b92 0xb3c32488d2802f 0x9c04c83070aae) (w 0x2be51780268157 0x2bc15982cf060d 0x21342f089a7144e 0x18e436840af804e))) (q (q (w 0x91c3dc86c900ae 0x2ac057828d05a2 0x21ac3b38643011e 0x269c3b2897f0eb6) (w 0x227442687cf0bc2 0x9c2e7875d0642 0x18c0ab811e80af 0x165c2b1885a815f)) (q (w 0x271454c839f087a 0x1e3c11884db0c36 0x1d9c32d80af0173 0x2e2057c7650e1a) (w 0x11bc58982d30836 0x1f8401f80af0186 0xcac3ee87db0fce 0x17443b2870d002e)))))) (q (q (q (q (q (w 0x26c420040af804e 0x33c2df843d1172 0x1f8436a810b0fb2 0x2bc24087db0fce) (w 0x227400b85710656 0xc5c01385d10eba 0xbf452840af804e 0xb4c0d98a7b0326)) (q (w 0x14e43cf86e302d6 0x173c3b3867d00ce 0x1abc4b282c88173 0x83c2b88b07054e) (w 0x19f403387df1a2a 0x173c3ad886b0ece 0x171c372818b004e 0x2e40578027002e))) (q (q (w 0x1f8401380af002e 0x13da057c7e70fb6 0x15c405cc0ff0dbe 0x173c3b3865b0eb6) (w 0x2be0578017004e 0x110456781fd0e79 0x27145a588ad1066 0x1d7442685e11532)) (q (w 0x1d94386875b10d6 0x21205ec0270b9a 0x14c449640858d8e 0x2f43ee40f9851e) (w 0x45e05780170ae2 0x66208ec00d0fb1 0x4e6312859714fa 0x33c09c83d90a25)))) (q (q (q (w 0x8bc0b183710fb2 0x17343b3865b0c4a 0x1f6c3f084db004e 0x51e08b80af002e) (w 0x33c31283710fb1 0x5c3ed807d02c6 0x17343b3865b015e 0x51c0338027022e)) (q (w 0x196c05c875a815f 0x2bc01385cd0ece 0x2b2057c0170ae2 0xac405240ad82e6) (w 0x1abc2ef878f0c1a 0x1c345af875b10d6 0x186c01385c90eca 0xfc15e40a5802e))) (q (q (w 0x2943f340b9804e 0x196c3b2870d0172 0xcac01385c90ece 0x11a42df40a58fba) (w 0x9c195810b0fb2 0x1f6c3f380170c4a 0x262c01540a5814a 0x17846af815307da)) (q (w 0x21ac3b2870d0173 0x21342a680990eb6 0x17243b386430eba 0x45e01380a5015e) (w 0xea44c589b317ed 0x11040428674828f 0x8dc26885e50522 0x1b2c27e8336810b))))) (q (q (q (q (w 0x3e463c8441016e 0x33c3ad886b1abe 0x17840a380c50196 0x21343b2897f0e1a) (w 0x2e401385c90eba 0x357c3b38643010a 0x314067875b10d6 0x25fc38685e1028e)) (q (w 0x17243ae884d0eca 0x2bc0528117004e 0x2f1a042c0170ae2 0x1f7205bc55d056a) (w 0x145c3ec4085810a 0x53c1c7837102f6 0x174312808b0872 0x1a0c331865b00fa))) (q (q (w 0x21342a68099016e 0x17243b386430eba 0xc043ec405d804e 0x1f6c312805d019e) (w 0x2940578017010a 0x18d418484dc802f 0x9f43f3405d8d62 0x5c1218026810b)) (q (w 0x74c6c74017815e 0x5b40e98d368117 0x2c60588d8e814b 0x1c3c3a085a315dd) (w 0x21ac0da80b1004e 0x196c08d867d014a 0x190c3ad872700ce 0x1f401385c90ece)))) (q (q (q (w 0x17243b380670cb6 0x29600b80af004e 0x172058c4d50c11 0x19f454186851246) (w 0x17243b2897f0ece 0x32c0678067004e 0x19c0da8ac1018a 0x19f43ad872710d6)) (q (w 0x17601385c90ece 0x1acc2cf80b109b9 0x2efc0ea83cd049a 0xe7469b8cb70366) (w 0x20fc321805d02da 0x33c3b2897f0eba 0x1d6c43580670196 0x9c2e487670cfa))) (q (q (w 0x1e8c00b80af014a 0x17843a78412802f 0x2134053829080bb 0x29601385cb0eba) (w 0x26546d088d90831 0x2a7c45680a51502 0x1d6c43588490026 0x9c2e487650e1a)) (q (w 0x2a7c0528684814f 0x17243ad886b0026 0x6d446940a5804e 0x5f4090867500ca) (w 0x13441554065804e 0x1a44052806502e6 0x4c6b4838502fa 0x21343b386430cfa))))))) (q (q (q (q (q (q (w 0x21ac39388490eba 0x17243b2897f0eb6 0x190c02e8305004e 0x21243ae884d0ece) (w 0xc1401385c90eb6 0x26c4e783c28027 0x15ec2be8219013a 0x18bc3b3865b0eaa)) (q (w 0x1a0c01385d10ec6 0x1f6a032c1c90d1a 0x26e3f387dd077e 0x196c08c803115f5) (w 0x93a04ec5d10ece 0x1a442cf86a3052a 0x190c37c8d11120e 0x71c3ad886b0ece))) (q (q (w 0x93c0a48a8a814b 0x15fc304859f0bce 0x1d9c32180a503ea 0x1d5c0e3875b10d6) (w 0x17443b1862f0ab2 0x31dc59340af804e 0x2382058c4f519ce 0x2a6408c843d0186)) (q (w 0x9c42cf807a8173 0x2f6c2a786090c1e 0xa9c0f082af1592 0x1d9c321822f0c36) (w 0x3163f1875b10d6 0x2e634780f70171 0x9c065c40f0109 0x48600b87d6822f)))) (q (q (q (w 0x9c35481530fb9 0x327c34780f7008e 0x11fc062414787d6 0x1d9c32184f50fb2) (w 0x33bc57d875d113a 0x17343b2870d02a6 0xde2062c7e1004e 0x361c30e816318ee)) (q (w 0x3143ee814999ce 0x4840a382250fc2 0x1f6a062c7e70fc2 0x9c06280fd04f2) (w 0x3f408b880c81fb 0x343f440c5818a 0x1f740a980b8801b 0xb4c30840b9808e))) (q (q (w 0xf9420087df02d6 0x33c3ae889d05b6 0xe04138868281fb 0x271419c8ac315be) (w 0x111421f81531582 0x1f64067847901fa 0x21ac3b3865b002e 0x17343b2870d0eb6)) (q (w 0x2e7c56a40fd804e 0x3c208bc43f052a 0x1d9c32d80b901fa 0x9c2e687650e1a) (w 0x3c606287e10242 0x96421d805b1a79 0x70c0138215036e 0x2c343ef40fd82da))))) (q (q (q (q (w 0x33c097825503ba 0x2e407e87e30fb2 0x4840b6838f113a 0x196c33e86430e1a) (w 0x1f843b3875d0eca 0x3c406280270b9a 0xd9c08b40b98fce 0x18ec12a859f046e)) (q (w 0x190c3ae825107ca 0x17343ad886b0ece 0x212062c0cf004e 0x15205cc0270172) (w 0x30c01c87df015e 0x154423788e918a2 0x21ac39387670c86 0x17343b1862f0eb6))) (q (q (w 0x2e43eb83eb004e 0x2c2c4e240af802e 0x2dcc16b8079116a 0x1c3405787e30596) (w 0x1f5c01385cd0eca 0xe402a40af802e 0x21ac39387670c86 0x15443b1862f0eb6)) (q (w 0x7e401a830e80ab 0xeb41d280a51462 0x196c01c805503f6 0x21ac39387670c86) (w 0x17343b1862f0eb6 0x28b41b140a5804e 0x54c54c89c50bb6 0x5c05280cf01e3)))) (q (q (q (w 0x1d94386875b10d6 0x29601380b90b9a 0x1d04287828b18cd 0x190c24c85b1019e) (w 0x1d7444e80270ece 0x181414584de81fb 0xd9c21e843f12b2 0x16946af83ff07fa)) (q (w 0x12642d880fd0b3e 0x1d9c32187df0a72 0x1d6c435875d113a 0x33c3f180270b9a) (w 0x19c435a8464822f 0x1ccc2228c350d02 0x45c2528aa716aa 0x1d7444e87670cb6))) (q (q (w 0x1d94386875b0e4e 0x54c06780270b9a 0x2943f187d90596 0x2e405780170fae) (w 0x29601380cb0fb6 0x1d6c43583f501e1 0x2e42e687650e1a 0x8dc56c40af804e)) (q (w 0x34ac23c8cbd03e6 0xda43448ae90712 0x129465b838f177e 0x743ef8173121e) (w 0x196c05787e30fae 0x20fc3b386430cfa 0x1d6c43587270eba 0x2e405283f50b9a)))))) (q (q (q (q (q (w 0x9a057c027002e 0x21ac078400d801a 0x17343b2870d0eb6 0xc0a078c0270172) (w 0x17c10881fb075a 0x1d6c435875d113a 0x4862a887630c5e 0x4843a0859f13d9)) (q (w 0xe4062817302e2 0x1d9c32180f1019e 0x1d8c317875b10d6 0x2e405280270b9a) (w 0x45c28287de818b 0x8dc20e40f18fc6 0x32f4586825505be 0x33c0788173121e))) (q (q (w 0x190c00680c50fb2 0x17343ae883f0ece 0x2e405280af004e 0x360138085002e) (w 0x215a052c14d0fad 0x6606784170032 0xe403283610d99 0x1d9c32180cf0aa2)) (q (w 0x9c2e687630c5e 0x2d4c1b0829280cb 0x7ec6d1859b0bce 0x1c9c03281f3011e) (w 0x18bc01c875b10d6 0x17343b386430ec6 0x1462032c027019e 0x18a4358851d0166)))) (q (q (q (w 0x33c00c86610cca 0x282413881d88033 0x1b440bb842b0bd2 0xe3c3e1824f1ad6) (w 0x190c06782390166 0x21ac3ae889d0ece 0x129401385cd0eb6 0x156c1a985e2815f)) (q (w 0x19bc37d86b508ca 0x2bc31a89970c5a 0x47c04e80110032 0x190c32d80cf0232) (w 0x1c9c3ae889d0ece 0x9c2e6875b10d6 0x16d42ff80fc813b 0x1f7c30d82cb0a72))) (q (q (w 0x9c06787d70fc6 0x1d743b38643113a 0x23c03289d6815f 0x33c0578055038e) (w 0x1d743ad886b113a 0x2972032c0270b9a 0xce06780350066 0xc4c2cb83d70f2d)) (q (w 0x8a42a7827b044e 0xb2c4688d2b00be 0x1f5c02a87e30c36 0x1d7441f87670c86) (w 0x156252875b10d6 0xcc02a855d04e1 0x2740a8806502f2 0x190c32d80cf081e))))) (q (q (q (q (w 0x1c9c3ae889d0ece 0x1f642e6875b10d6 0x9c13e8027014a 0x6dc11b808a8067) (w 0x5c447784df036a 0x1d9c321867d00b6 0x172c3ad886b0e4e 0xb9202ac027019e)) (q (w 0x1a141c18add0d62 0x33c2e5875d1b1e 0x105c42b405f804e 0x1d9c321867d196e) (w 0x33c2e5875d113a 0xad42c14065804e 0x3f2045c55d032a 0x1f8c3ef85050a72))) (q (q (w 0x17a4159860b0aa2 0x1940b6805f046e 0x1c9c435808b0fae 0x1f6402a85cb0eb6) (w 0xcc013827d014a 0x95411b822880ab 0x33c02a8173197a 0x190c13e80a50fb2)) (q (w 0x22c3ae883f0ece 0x172c3ad872710d6 0x2e400680270066 0xc400c400d802e) (w 0x33c08c811f0022 0x190c01c80a08033 0x15443b1862f0ece 0x3600687e68063)))) (q (q (q (w 0x269c31983ed11a5 0x54c56085db011e 0x1d7442685e1017a 0x1d94386875b10d6) (w 0xce013800d0b9a 0x8b403f819b1879 0x153402883cc8073 0xac088835515be)) (q (w 0x2b041f68449191a 0x357c0a98ab1138a 0x1d9c321865b0bc2 0x1d6c435875d109a) (w 0x9c2e687650e1a 0xce00b800d0066 0x21343b386430a99 0x217c00740518eba))) (q (q (w 0x1560de875c801f 0x17e4d9852f1605 0x11e3ed80470fb1 0x339c03f803901ad) (w 0x1f6c3f0878f09ea 0x227400c814f02a2 0x1d7402a865b0c86 0x1f5c02385cd0ece)) (q (w 0xcc00680270fba 0x4e43f04019802e 0x1f7416583d3045e 0x5c00c87e30fae) (w 0x66019800d004e 0xe608d88d715f5 0xbf431d8a5d02f5 0x331c62b834b05a6))))))))) (q (q (q (q (q (q (q (q (w 0xf4c165804f0022 0x19b401c889d019e 0x21ac04c86830cc6 0x2dc32d86430e4e) (w 0x1443b3875d0eb6 0x1f5c02380cf0b9a 0x6404987e30fba 0xcc0068027002e)) (q (w 0x164c5f487de8023 0xd3c0618c6f00b2 0x234c18680351366 0x1a146d087450c6a) (w 0x21d400784ff0d0e 0x16841f382b3056a 0x33ac41985a507ba 0x190c07f840f0bc2))) (q (q (w 0x196c435875d109a 0x1d6c4248a1d0ece 0x3400880270b9a 0x109c0b180dc8023) (w 0x33c3f183d30c4a 0x9c2e687670cb6 0x14c225851c8033 0x1f434280ab00b6)) (q (w 0x21ac04c8019011e 0x1d6c32d8643113a 0x173402887670eba 0x443ed8047019e) (w 0x1f5c00685e1004e 0x1840884019802e 0x1d9c32d844115be 0x27145678ab10892)))) (q (q (q (w 0x1d6c43587650e1a 0x1f7422b80270b9a 0x640088017004e 0x92c4964019801a) (w 0x365c1a781f702c2 0x1ae431a8745061a 0x1cd434286871b42 0xf9c15982b510ea)) (q (w 0x2874674800f10be 0x178407f8ceb1066 0x1d9c321867d0cb6 0x21ac424875d109a) (w 0x3e01385cd0eb6 0x3a019c593004d 0x64008800d002e 0x1914584837e801b))) (q (q (w 0x20fc3b386430cfa 0x17343ad88490eba 0x372007c02702e6 0x1e8a008c1630c82) (w 0xfcc292400d801a 0x5e2e181b1040e 0x39200cc2a70c8d 0x56201cc00d1146)) (q (w 0x624006405182ce 0x15635d87e680a7 0x7a02dc8a3003d 0x3408788a502ce) (w 0x16e02d800c803f 0x7e3ee801f0fb5 0x1f7202cc0590fc5 0x16401340398072))))) (q (q (q (q (w 0x103c01c803280b3 0xfac211401f803e 0x1860ad8af68073 0x22940138a4f058d) (w 0x340ad822f021e 0x83415c859680cb 0x11f419283970716 0xa642f98563033e)) (q (w 0x43c452840f00ca 0x16411784db001a 0x164040806080b3 0x1f9c006810f114a) (w 0x16a02cc027013e 0x1643ed405b82b6 0xcc02cc00d00b6 0x2cd445184528067))) (q (q (w 0xbc404084f50636 0x7c02c8033007e 0x1a0200fc00d004e 0x281c424866b1ad2) (w 0xc143ad855b02fa 0x1f843eb85c9060e 0x27c3f3801f004e 0x228c030401f804e)) (q (w 0x1f6c006801f0102 0x7e3ed8027009a 0x32019cc1d0019 0x318200fc01f00b6) (w 0xbbc6898345071a 0x57201fc31b163e 0x7a4263404d80ee 0x9fc0a080210a42)))) (q (q (q (w 0x99c38786930516 0x9c00f88ad0132 0x1d6c43587670c86 0x6600c87e68043) (w 0x56c20580c30042 0x22c2828b37005e 0x172c3ad872710d6 0x9c006831d003e)) (q (w 0x16ac6308b250fc2 0xe3423d8437086a 0x108403785050696 0x86006831d0212) (w 0x1ec0a780c30435 0x1f64269859f095e 0x22c64689ed11ce 0x190c20788950dba))) (q (q (w 0x42400487270ece 0x172c3ad886b001a 0xcac3f18027003e 0x1f740c080210fc2) (w 0x25bc3874009801a 0x1f9c51782670562 0x16342c38c6118e6 0xbec1a286e70b16)) (q (w 0x102c06180e7166a 0x143b3864302b6 0x1084592806f005e 0x172c006831d0212) (w 0x22c0048027003e 0x172c3ad886b0e4e 0x863f08027003e 0x16600f890f0fbd)))))) (q (q (q (q (q (w 0x2cd41c68c610a91 0x2401081a70696 0x424037831d0842 0x7c00685c7000a) (w 0x51400c4009804e 0x340c080270fb2 0x3449589dc8033 0x13c569803a8043)) (q (w 0x31cc2e9845d055e 0x5143f38a1711ee 0x2b042b880210fb2 0x7c2e5875b10d6) (w 0xb4c1b48521004e 0x5cc4878bbf0116 0x1d7441f80190fbe 0x172c3ad886b0e4e))) (q (q (w 0x2a0a00cc027003e 0x3440648c751b02 0x24c3b1862f0062 0xf42a88271003e) (w 0x179c36e8727112a 0x863ad886b13da 0x24ac0c0841100b1 0x1f8c56080210fb2)) (q (w 0x1d7441f800d0032 0x9c2e5875b10d6 0x263ee80090fc2 0xe6437386fd05f5) (w 0x1da43898435164a 0xc6c2e180050212 0xd2415780248033 0x353a010c4f90342)))) (q (q (q (w 0xb4c58d871d06fa 0xb421e82af056a 0x21c4618203031a 0x1f7c3c781730112) (w 0x843f1855517a6 0x1f9c153815b01c6 0x1f743ec8ac1028a 0x21ac3ae883f113a)) (q (w 0x172c3b2870d0eb6 0xfc18d85c3003e 0x6402688ab0016 0x2600680270012) (w 0x1f8200cc00d0312 0x1f9c00c87e30126 0x8600680090d76 0x4143ef897118b5))) (q (q (w 0x3402a80190aaa 0x7c2e5875d107e 0x846738c77004e 0x47401340098012) (w 0x1f7401980198012 0x8600680550fce 0x2b434988c90b09 0x20fc3b3867d0a1a)) (q (w 0x2dc56080930be2 0x1d6c43588ad0fc2 0x1d943868b4b18f6 0x7c2e5875d109a) (w 0x1f5c01380210bc2 0x31344cf40258012 0x28a4075813b0112 0x940278125025a))))) (q (q (q (q (w 0x39c2a7878f07d2 0x344568c7b02b6 0x1c343ad886b0b8e 0x243eb85cb0eca) (w 0x8404987e30be2 0x963f08027003e 0x3401280510fb9 0x1f8401080930fc6)) (q (w 0x640c487dc804b 0x24c3f18025001a 0xe2012c7e10042 0x24ac2e18bf30aa6) (w 0x232a016c3eb1422 0x1d944bf875b10d6 0x1f8c14586b68063 0x4b409d84b900d6))) (q (q (w 0x28a407580730fbe 0x1e3c0ef80e7005a 0x645178c7b0562 0x1c343ae800d0902) (w 0x9400f85cb0eca 0x8400487d7004e 0xbcc33c83d08033 0x68c3ef892b01d6)) (q (w 0x1d741f581031422 0x94013801f0b96 0x14c3f1800d0042 0xb402b87d8805b) (w 0x643ee80530fc6 0x1f5c01284cf003e 0x214004c0210012 0x11043254019804e)))) (q (q (q (w 0x29c02e80df18f2 0x190c33e801f0026 0x21243ae884d0ece 0x1d6c4358a9f0bc2) (w 0x2b3c0aa83ba8043 0x1a1424284870db2 0x3e408a84d10bea 0x840e68173001e)) (q (w 0x343ee8a9f1696 0x1d7442687670c86 0x1d94386875b10d6 0xfd4013801f0b96) (w 0x642f080090fb6 0x1cd42d28d0a801f 0x439f86830abe 0x1d9c321867d0026))) (q (q (w 0xacc4568a9f1092 0x172c3ad886b1066 0x1f5a000c027003e 0x640078001199e) (w 0x63f180090fb6 0x60400480690fb5 0x6400081030fbe 0x7c2e5875d001a)) (q (w 0x242c94001804e 0x20b2000c001004e 0x28a004c00108e2 0x8740e8400d84ca) (w 0x438f87dc801f 0x142402083488027 0x17041768343063a 0x3cc43640198002))))))) (q (q (q (q (q (q (w 0x5d4206401f96c2 0x3cc23888e90012 0x3cc432800108de 0x263f3800108de) (w 0x97a010c779098d 0x32012c23f01c2 0x4012400d8002 0x34144d98d5c804b)) (q (w 0x35ba016cb49004f 0x193c57583651366 0x1dea019c5e112d2 0x13cc262895306f6) (w 0x12a400485f105da 0x18f201cc00101e6 0x3cc4d5403b8002 0x614006403d8002))) (q (q (w 0xb8c628403f8002 0x135453d40418fb6 0x22b4261842d002a 0x2e543ad886b0cfa) (w 0x22fa00ac5cd0ece 0x1d0c1a7404d8002 0x17844c58691002a 0x1d94386875b10d6)) (q (w 0x11042e680670062 0x2402087d7009a 0x542418d6e802b 0x13421e8b1305a6) (w 0x17343b2897f0fb6 0x3cc02087d70012 0x1043eb8ba50002 0x5601d87dd007e)))) (q (q (q (w 0x1f840ef8b610071 0x1f8c0048c8d1832 0x21ac3eb8001003a 0x17343b2870d0eb6) (w 0x8ec41480d2803b 0x3cc203869107ba 0x73c5a5843d0882 0x12b42f08a2f117e)) (q (w 0x4424884d0012 0x744bf8067035e 0x1d6c3b2870d007e 0x1f7400a85cd0eba) (w 0x1c7c3ed40158076 0x2a00ec0150002 0x7040dd873b0086 0x213401380328073))) (q (q (w 0x17343b2897f0eba 0x36450e85e100ce 0x212424083f5095a 0x3cc00485cd0eb6) (w 0x15c401e87d708c6 0x287401640278002 0xfd42f080c11066 0x21243ae884d0902)) (q (w 0x434033875b10d6 0x1f5c01f80270fc6 0x1d944bf8015007a 0xec2e687670cfa) (w 0x560008009003a 0x9424b822f0071 0x1f9200ec001030a 0x170443c4015802a))))) (q (q (q (q (w 0x592012c7db002a 0x1f5c3f183d50652 0x12400480190fc2 0x4012803b002a) (w 0x118c2b640198fb6 0x17c402240258002 0x2600080150012 0x15c400e897d01f5)) (q (w 0x541ea80490fc2 0x76000863d0032 0x743f1800902bd 0xf5402487e10032) (w 0x1f8a004c001002a 0x1f744db803d02be 0x643f083d50012 0x2600080150092))) (q (q (w 0x8200ac001003d 0x6140e081e300ea 0x1ddc00540198002 0x10c0008b6110aa) (w 0x99411781bb0382 0x760008185092e 0x7e00480950fb1 0x191c3eb83c70b9d)) (q (w 0xec3ec801f054e 0x82c276401f8012 0x151411087d3040a 0x42e184a90f7e) (w 0x70400c800e8043 0xed412d8071047a 0x994265818516c2 0x43c0f5800f8002)))) (q (q (q (w 0x2a8c240801f0076 0x243ec801f0fc6 0x17ea00cc7e50076 0x98a00fc5f71056) (w 0xf545ad40278052 0x1f8c00c85030002 0x400480268053 0x40c284fb0912)) (q (w 0xb609a87da804f 0x2d8201cc7db0caa 0x2d84013403d8002 0x9e00c800f0002) (w 0xe602480390fc1 0x12b422384450359 0x1f5c1d880490fc2 0x243ec80391a46))) (q (q (w 0xa400c83d50076 0xb544a0403f8002 0x1243f08153035a 0x12b401f831f0762) (w 0x19c1d880490fc2 0x1f6401c8d230fae 0x641ea80290012 0x66000803b004e)) (q (w 0x972013c00104bd 0x41ea40298002 0xfe00082a88073 0x98a020c00104c1) (w 0x407940438002 0x13600080f4808b 0x1dca027c0010479 0x40f340518002)))))) (q (q (q (q (q (w 0x156000879880a7 0xa02bc0010f69 0x401b40038002 0x16600087cc806f) (w 0x210a02dc0010e31 0x4326405d8002 0x19600085fc80c3 0x1f4a034c0011029)) (q (w 0x41d3406b8002 0x1ce00081b880df 0x21a203ac00110a9 0x438f40778002) (w 0x1fe000886c80f7 0x222a040c00103fd 0x43b040858002 0x22600088ae810f))) (q (q (w 0x15b2045c001030d 0x442e408f8002 0x25600084ba8127 0xcf204cc0011261) (w 0x406a409d8002 0x2860008184813f 0x992011c0010045 0x42dc40a38002)) (q (w 0x29e0008182814b 0x3b2055c00102fd 0x429a40ad8002 0x2ce0008528815f) (w 0x19a205bc00106e9 0x407740b98002 0x2f604c89b68003 0x4fc00580bf0511)))) (q (q (q (w 0x74414c804f0002 0x12a45288be50646 0x22e2e184ef0116 0x1394521820512a1) (w 0x3061398a74817f 0x187c13980730245 0x30424b80a10012 0xd44225803280e7)) (q (w 0x1d944bf875d109a 0x743f140338b9a 0x1f8c02e87e6803b 0x15ba02ec0190fba) (w 0xf4c312864106f2 0x1f8c37b850502c6 0x182050c0190fba 0x3063338637032e))) (q (q (w 0x1ce41aa8443003d 0x33406380c0803f 0x904094808a8183 0x30403087e10326) (w 0x58c05480c3019a 0x199c2f887670cfa 0x19c0188033003e 0x1742f080a10fae)) (q (w 0x742e6875d109a 0x1f8c4c187e50076 0x243ec80190fba 0xf4014401d895a) (w 0xa7c3b880c3003f 0x3ec08080670b5e 0x2f403987a30072 0x1f6c2c987e50a06))))) (q (q (q (q (w 0x1f8c00487d9003a 0x1a1200ec0190fba 0xd2019c2150422 0x35bc4c38ce107f2) (w 0x15d42bb8d310bee 0x41a01ac5e10aae 0x1f9a02ec62b0d86 0x643ee8281191a)) (q (w 0x28c05b87e1003a 0x15c42e7875b10d6 0x1f940078009003a 0x6409e400f8426) (w 0x2043f285cd011a 0x742b880170fc2 0x26ea00bc0190fba 0x11a402c82210bbe))) (q (q (w 0x16630e82a702d2 0x21ac02e87e70f1e 0x17343ad8763011a 0x643ee800f0b8e) (w 0x742a880170fae 0x18604087e480bb 0x17600c87dd00ba 0x11a46c384bf0041)) (q (w 0x3c10b878f02d2 0x1743f080490fca 0x1f5c00e85710076 0x1f7430e82a7002e) (w 0x82c05f40218032 0x11a44da80210442 0x5a425482a70c3a 0x1f7408982170f1e)))) (q (q (q (w 0x1f9400e85710032 0x1f5c02e87e10092 0x6601d800f002e 0x1042c2823507ed) (w 0xb340b585730a6e 0x12b42a780350ba6 0x25fc3b184a90226 0xc42f0803d0eca)) (q (w 0x1d74426889d0f9e 0x1f9c03e80c70186 0x5c3eb80670032 0x17343b3865b003a) (w 0x1743f080490fca 0xec00487d9001e 0x21ac00c87e7115a 0x1243f285cd0eb6))) (q (q (w 0xea007c05d0fc2 0x1f6c016801d0176 0x1f9402487e10fb2 0x26004800f0b26) (w 0x3e02680a7004d 0x4ca00bc4e90c19 0x186c05740198146 0x10a00ec2a7045e)) (q (w 0x9e0058021814e 0x66038819d0031 0x28c018c0930fcd 0x28345aa845a806b) (w 0x1340104043894a 0x1ac01340218016 0xd601a87d8804f 0x6421e86270295)))))))) (q (q (q (q (q (w 0x29c00585f100b6 0x2ac0e8821d00ea 0x114014804f001a 0x1e3a005c0a3007a) (w 0xac438685eb18f6 0x1f5c2e48a2f0eca 0x1f64051803d0016 0x7a005c03b006a)) (q (w 0x214010400d808a 0x2e00587dc8033 0x2c00fc0030075 0x4c3fd400b8012) (w 0xad4043400b8016 0x54c4b08af310a6 0xfd43f383b70bc2 0xf0414b40138076))) (q (q (w 0x704569835d014e 0x186c16588f70a3e 0x28c03b8079045e 0x13d403640218012) (w 0x10c3c787e1045a 0x21ac3868cef17a6 0xbc3ad87650e4e 0x843f180270ba2)) (q (w 0x1f7c153832b00f2 0x8600480a300ee 0xac441f886b002d 0x743ae875b087a) (w 0x26c40f585c902de 0x243ef82a70046 0xfd400981530042 0x2e3ee800b0076)))) (q (q (q (w 0x23ea009c009003d 0x4c3ee40178946 0x2e3f287db0016 0x1f7a009c9b101b5) (w 0x6ac080401d8012 0xfac00a8286803f 0x224200ac09704e6 0x200405a82d9012a)) (q (w 0x1ebc4098819002a 0x8c13980fb104e 0x5600485c1003e 0x130421e805b0fd1) (w 0x1fbc3fb87f10d82 0x2ca2010c0090092 0xbe00483eb008a 0x4e00483b70025))) (q (q (w 0x69440b848f1045 0x8401787d90026 0xf403a8027000a 0x7c04b82730092) (w 0x2400580150b82 0x2c1398b9d0fba 0x3ec00540138fb6 0x2c04c8006802b)) (q (w 0x4b400187a2800f 0x1c143807f026e 0xbc161801b17e6 0x17040098045011e) (w 0x54195800b07d6 0x162411940078012 0x20fc02a8561087a 0xb643c489d50d7e))))) (q (w 0x1eac3d68621149a 0xe402487a70f5e 0x2401e802301f6 0x4c00380090006) (w 0x1c7dd0016 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,990895284061208709),(1,123159731634262),(4,229),(5,16644833366),(6,14295695538),(7,959367887646138408),(8,1153045214095081673),(9,15033090088),(11,500944830533512696601559737088052191109128),(12,959370087072055336),(14,100),(15,136905708412968),(17,153),(18,15101239506),(20,103366442500244),(21,115456216207843122869649452),(22,14362312789),(24,14295695484),(25,1819516375757365289),(27,117110337847470),(28,2039993),(29,24),(30,189),(31,1548461),(32,103366039732372),(34,1745045),(35,123708547711060),(36,2040039),(37,3800484190580992712726),(40,16980590817),(41,101167016550548),(43,68916889244808477935108256),(44,1720514160977125486),(47,114861087508187283341484109),(48,15101255800),(50,55616048501535241522683996),(52,1515544),(55,135802304004244),(60,110510717607976),(61,15101255893),(62,10330739697752901582856),(65,1121497470607294551),(68,116010826104980),(71,14765695186),(72,68727597834343),(73,16980287672),(77,110509240877142),(78,1253525),(79,126037305659656299185086537),(81,1515560),(82,124807187726484),(86,1153058408100331673),(87,1153025970829393960),(88,8523409190180961189928),(89,940898812905244759082803372154),(90,9298239993615932465245),(92,15301640216),(93,4612194981815968768025),(101,8322490455),(116,9187564039926905577497),(125,16711024712),(133,1139543211977138389),(137,16577650790),(147,1607853794032132156),(149,1121531560635858984),(152,8781695141206379520040),(164,1139537714418999497),(199,1026915284114505769),(212,13909353997715435724841),(213,136905372803112),(229,140754200436776),(271,132503030849576),(273,8892344056810604716192),(277,16712081448),(279,16174686248),(281,9298113859840010592280),(308,31133418915280303409070097),(311,74357424376964631934189702),(313,16711622696),(314,1139543211977056444),(320,16980385976),(335,14361501719),(347,1564845),(352,563016480385064985),(366,33854018585800178959499308),(373,72846488539933675336630447),(387,8389599342),(394,8560329705424642711685),(407,1783494178157273166),(410,16711622680),(440,9445818456958974992544),(441,77380587534781988608737468),(450,1860055372493676623),(457,1135037413527888044),(478,33853465129440271045066768),(503,76473450434700800018743456),(601,1711436585461653596),(603,15100510317),(621,132506789404712),(625,74357793388417197140459718),(627,3800484193329906098249),(634,128108608430120),(640,9150666052578913615913),(655,17181941979),(665,14093875488793274425412),(669,16710942744),(691,7379242627166844035089),(700,120960574709908),(713,14363033721),(791,3481969),(810,37783101291041913840508953),(813,3547417),(830,3547433),(832,216060075294796),(840,222657145061452),(869,217709342736460),(905,1040453574142902404),(906,62129319895113),(976,68727597793340),(1055,3416421),(1060,3383639),(1062,3416445),(1077,3383679),(1082,188022327394329),(1102,3416405),(1110,25636610158),(1142,14832804046),(1152,968389928563171462),(1163,4612194978517433884692),(1213,391851652635893768),(1215,3514697),(1231,633901471333153050184327233708),(1236,12101392913613734617113),(1240,125357748035653),(1262,118211795779732),(1276,1108003719121903763),(1281,1153045212014444718),(1294,188022595969049),(1306,9076843046387410583663),(1318,1153054008375967889),(1332,1013432526336352460),(1338,1121528813467541688),(1341,4464440867097980248089),(1354,1711436585461653564),(1359,25636610095),(1374,99135643833552435346219033),(1376,3129403),(1392,1040453574143393993),(1398,1878069770868924493),(1404,1878069770869030957),(1406,544953148775776264),(1424,122060220317767),(1428,8412674679794329354372),(1429,14647975849153043570705),(1441,563012082741321769),(1442,1134969235417374761),(1446,544975688764145681),(1480,13134644792563807584292),(1482,4464440851152645595156),(1486,139104932782264),(1530,1013411081497002132),(1606,210015110439015),(1629,31133566511758590756855849),(1649,122060220211335),(1652,1720563081526566937),(1653,188022327492633),(1668,207266130042959),(1688,1711436585126027349),(1715,12544348975607361216585),(1718,14020088513050138288205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693899 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x72003c0391739 0x4c0018007168a 0x2c02487e10016 0x32c3f240038fb6) (w 0xf04175400b8006 0x2ca410f88ed0726 0x11401b808f00a6 0x16b42d78009001e)) (q (w 0x3e0d585f104e6 0xc00582c10075 0xe4018400b8fca 0x2c207802d0fb2) (w 0x3c00f40138006 0x54c134400f8fc6 0x1f8401e8a4d0f1e 0x5631080390092))) (q (q (w 0x1f8c07d803b001e 0x2064273881e801f 0x1243ec822b088e 0xea00dc00901f6) (w 0x3c00d80fb002a 0x56001800b0026 0x200405a8cbb103d 0x3c00d80151032)) (q (w 0x12407d80130be2 0x3e00480030016 0x1f5a00ac6550fb1 0x1f8403787150256) (w 0xe4024803d008a 0x745a187e08037 0x4c00580490036 0x14ea00dc00f0006)))) (q (q (q (w 0x19443587b1191a 0x12cc03480c30eda 0x2e43d38233122e 0x5400485f10046) (w 0xc007801b0026 0x1f7400580490fc2 0x2e04e8bf48007 0x3e01f82b7015d)) (q (w 0x1f9a009c07b0fb1 0x5600187d90216 0x136c00285af04dd 0x30c4cf8b290166) (w 0x3dc456807d0a9e 0x3c3c78b4d00c6 0x196c1f5837102d2 0x21ac3ae884d0ece))) (q (q (w 0x17842f885cb0eb6 0x8bc05180030c4a 0x1600a87d90012 0xb4c2488b211351) (w 0x30c07b89dd080e 0xdc40a78b9515fa 0x172c3b2897f07d6 0x1431287d900ce)) (q (w 0xec00180470fae 0x28c14087e6800b 0xc240809a801f 0x147c53483ee802b) (w 0xa9c13a816308d2 0x1f5c55e839f0fce 0xc312800f002a 0x742e5876512fe))))) (q (q (q (q (w 0xef200ac03b000a 0x2af429986cb1656 0x88c501401b9ace 0x28c3128163007a) (w 0x4200fc003045e 0x46001862507a6 0x443eb82d90035 0x1400a8aed003e)) (q (w 0x196c44e886b12fe 0x1d9c3ae875b0eca 0xec00184810b96 0x1843f187db003a) (w 0x2402002c7db0006 0x46570871319c6 0xaa00ac52f1ad9 0x21ac4248a1d1582))) (q (q (w 0x2be400285cd0eb6 0x20fc252805f070a 0x1d6c2f0875d109a 0x6e002801d0b9a) (w 0x21d45608a9f05b9 0x2be200fc00519d2 0x6c675801f0b42 0x1d6c43588490eba)) (q (w 0x6e00e80050b9a 0x15a00fc0cb0009 0x7a40c740218b76 0x1140a180010082) (w 0x6c01d40018012 0x72a00dc7e5003e 0x7e001801b0c3e 0xc00d833514e9)))) (q (q (q (w 0x9c05687a2804f 0xae001801b0c3e 0xcd402580f70015 0x1f5c3d187d90fc2) (w 0x74001802b004e 0x2e00d8049000a 0x3a43f0830512f5 0x12400280fb00ce)) (q (w 0x2c00f80030036 0x1f8414f804a803f 0x2c00f80fb0fb2 0x124002840f003a) (w 0x8400640058036 0x2e004803d08c6 0xdca002c0050fc5 0x187415387d9008e))) (q (q (w 0xa006c0090fce 0x12dc0d4400f801e 0x74002800f0b96 0x524001401b8006) (w 0x1642d88a34803f 0x1e3c17e800300a2 0x14044d8856714f6 0x343f0801f0fae)) (q (w 0x6c01d87e70226 0x171c2e5875b10d6 0x1400787db0ae2 0x1f92006c0090006) (w 0x1f6c00687e7000e 0x1c0488004800f 0x11dc05284e2801b 0xc5403c801113f2)))))) (q (q (q (q (w 0x170c27a831b0162 0x1f8400180050ae2 0x4a008c0a30046 0x1d7400887d7013e) (w 0x148c3d085cb0516 0xc00680a3003a 0x1602006c007000a 0x2cac56083b90066)) (q (w 0x1400184810656 0x12d42bb80168023 0x1f5c4d88067157a 0x1a4436b80110a02) (w 0x54698832f0d02 0x44c3f0807b0fb2 0x171c2b88003060e 0x20fc3b3867d0cb6))) (q (q (w 0x1d944bf875b10d6 0x34240d487630c5e 0x213425985e10a46 0x1400385cf0eba) (w 0x24006801d0076 0x4c2003c00300c2 0x28c00c800b09ea 0x1c3ed400b82c6)) (q (w 0x1f82006c0cb000f 0x153c2a885930016 0x148c3d0828b060e 0x103c0028003003a) (w 0x2005c00d000e 0x164c02281630af2 0x2a54259828b087a 0x173c3ae884d003a)))) (q (q (q (w 0x103c00280030016 0x24a000c00d000e 0x43f2400b8146 0xa2c0938b90801b) (w 0x224169802902d6 0x114012840d0b76 0x28c001800508c6 0x2e00e800b0fce)) (q (w 0x1f6401d80bb0fc1 0x3c00680490016 0x20a005c007000a 0x12401c87e11686) (w 0x120400587e50fbe 0x400380050006 0x12 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h27 h28 h32 h44 h47 h52 h58 h59 h63 h64 h78 h91 h108 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u96 := (R (R (R Z4050 u27 27) u32 32) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2693899 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4120,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1157 85),(R (R Z2143 u44 44) u58 58),(R Z3206 u122 122)⟩,⟨Z187,(R u21 Z1458 21),Z2435,Z3519⟩,⟨Z521,Z1771,Z2683,Z3749⟩,⟨Z922,(R u37 Z1961 37),(R (R Z2885 u52 52) u64 64),Z3883⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4151,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u96 Z1216 96),(R Z2218 u108 108),(R u96 Z3308 96)⟩,⟨Z400,(R u96 Z1539 96),(R Z2487 u108 108),Z3602⟩,⟨Z603,Z1808,Z2753,Z3780⟩,⟨Z972,Z2016,(R u57 Z2926 57),Z3923⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1280 121),Z2332,Z3337⟩,⟨Z455,(R u96 Z1650 96),Z2583,Z3654⟩,⟨(R u78 Z721 78),Z1863,Z2794,Z3823⟩,⟨Z1041,Z2043,(R u121 Z3028 121),Z4027⟩⟩,⟨⟨Z158,(R Z1339 u122 122),Z2367,Z3488⟩,⟨Z495,Z1732,Z2636,Z3708⟩,⟨(R u78 Z818 78),(R u37 Z1906 37),Z2838,Z3861⟩,⟨(R u85 Z1103 85),(R u57 Z2070 57),(R u63 (R u57 Z3106 57) 63),(R (R Z4058 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4126,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1169 85),(R (R Z2167 u108 108) u122 122),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩,⟨Z285,(R u85 Z1493 85),(R (R Z2459 u47 47) u64 64),Z3534⟩,⟨Z547,Z1775,Z2687,Z3760⟩,⟨Z929,(R Z1983 u47 47),Z2900,Z3895⟩⟩,⟨⟨(R u65 Z70 65),(R u96 Z1222 96),Z2276,Z3317⟩,⟨Z406,(R u78 Z1543 78),(R u121 Z2516 121),Z3620⟩,⟨(R Z615 u108 108),(R Z1817 u97 97),Z2767,Z3786⟩,⟨Z990,Z2022,(R u121 Z2935 121),Z3931⟩⟩,⟨⟨(R u65 Z128 65),Z1296,Z2343,Z3380⟩,⟨Z469,(R u96 Z1654 96),(R Z2591 u122 122),Z3663⟩,⟨(R u15 Z736 15),(R Z1868 u108 108),(R Z2802 u117 117),Z3827⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2048,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4038⟩⟩,⟨⟨Z173,(R u96 Z1433 96),(R u78 Z2371 78),Z3498⟩,⟨Z499,Z1749,Z2644,Z3715⟩,⟨(R u96 Z823 96),(R u37 Z1911 37),(R (R Z2853 u117 117) u127 127),Z3866⟩,⟨(R u85 Z1108 85),(R Z2086 u33 33),(R u63 (R u57 Z3118 57) 63),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4134,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1189,Z2185,(R u63 (R (R Z3237 u47 47) u59 59) 63)⟩,⟨Z300,(R (R Z1521 u14 14) u32 32),Z2465,Z3560⟩,⟨Z566,(R Z1788 u33 33),Z2691,Z3764⟩,⟨(R Z934 u81 81),(R u101 Z1988 101),Z2907,Z3906⟩⟩,⟨⟨(R u1 Z90 1),Z1227,(R u101 Z2304 101),Z3322⟩,⟨(R u1 Z420 1),Z1553,Z2551,Z3639⟩,⟨(R u78 Z650 78),Z1831,Z2771,Z3810⟩,⟨(R (R Z1011 u28 28) u52 52),Z2028,(R u121 Z2939 121),Z3937⟩⟩,⟨⟨Z146,(R (R Z1312 u28 28) u58 58),(R Z2354 u14 14),Z3432⟩,⟨Z479,(R u96 Z1658 96),Z2606,Z3670⟩,⟨(R u15 Z782 15),(R u37 Z1875 37),(R u63 Z2811 63),Z3832⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2052,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4046⟩⟩,⟨⟨Z177,(R u96 Z1437 96),(R u78 Z2375 78),Z3506⟩,⟨(R u78 Z503 78),Z1754,Z2675,Z3721⟩,⟨Z897,(R u101 Z1934 101),Z2859,Z3875⟩,⟨Z1129,(R u121 Z2102 121),Z3158,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4144,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1203 u32 32),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3304⟩,⟨(R (R Z352 u69 69) u79 79),(R u96 (R u78 Z1529 78) 96),(R Z2483 u108 108),Z3569⟩,⟨(R (R Z588 u28 28) u44 44),Z1798,Z2696,Z3774⟩,⟨(R (R Z957 u17 17) u27 27),(R u101 Z1998 101),Z2911,Z3910⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1245 57),(R u101 Z2322 101),Z3328⟩,⟨(R u65 Z440 65),(R u96 Z1636 96),(R (R Z2565 u52 52) u58 58),Z3649⟩,⟨(R u78 Z714 78),(R (R Z1843 u44 44) u52 52),Z2790,Z3817⟩,⟨Z1031,Z2033,(R u121 Z2943 121),Z4022⟩⟩,⟨⟨Z154,Z1331,Z2361,Z3437⟩,⟨Z488,Z1726,(R (R Z2616 u52 52) u59 59),Z3694⟩,⟨(R u78 Z814 78),(R u101 Z1891 101),(R u63 Z2815 63),Z3854⟩,⟨(R u21 Z1081 21),Z2057,(R (R Z3101 u108 108) u122 122),(R (R Z4054 u27 27) u91 91)⟩⟩,⟨⟨Z183,(R Z1444 u91 91),(R (R Z2431 u79 79) u127 127),Z3512⟩,⟨(R u15 Z513 15),(R Z1761 u97 97),Z2679,Z3742⟩,⟨Z903,(R u101 Z1939 101),Z2875,Z3879⟩,⟨(R u21 Z1140 21),Z2135,(R (R Z3180 u58 58) u64 64),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4121,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1159 85),Z2152,(R Z3207 u122 122)⟩,⟨(R (R Z269 u5 5) u14 14),(R u21 Z1461 21),Z2450,Z3521⟩,⟨(R u15 Z525 15),Z1772,Z2684,Z3756⟩,⟨Z923,(R u37 Z1970 37),Z2886,Z3884⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4152,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u96 Z1217 96),(R Z2219 u108 108),(R u96 Z3309 96)⟩,⟨Z403,(R u96 (R u78 Z1540 78) 96),Z2488,Z3603⟩,⟨Z612,Z1811,Z2764,Z3782⟩,⟨(R (R Z983 u81 81) u91 91),Z2017,(R u57 Z2927 57),(R (R Z3924 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1282 u81 81) u91 91),Z2335,Z3339⟩,⟨Z459,(R u96 Z1651 96),Z2586,Z3656⟩,⟨(R u78 Z723 78),(R Z1865 u108 108),Z2796,Z3824⟩,⟨(R u21 Z1044 21),Z2044,(R u121 Z3039 121),Z4030⟩⟩,⟨⟨Z159,(R Z1340 u122 122),(R u78 Z2368 78),Z3491⟩,⟨(R u78 Z496 78),(R Z1734 u33 33),Z2641,Z3710⟩,⟨(R u96 (R u78 Z819 78) 96),(R u37 Z1907 37),Z2839,Z3862⟩,⟨(R u85 Z1104 85),(R u57 Z2074 57),(R u57 Z3111 57),(R (R Z4061 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4129,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1170 85),(R Z2168 u122 122),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨(R u78 Z287 78),Z1500,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3545⟩,⟨(R (R Z559 u79 79) u91 91),Z1782,Z2688,Z3761⟩,⟨(R Z930 u81 81),(R u101 Z1985 101),Z2902,Z3900⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1223 96),(R u37 Z2281 37),Z3318⟩,⟨(R u1 Z408 1),Z1544,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3632⟩,⟨(R Z616 u108 108),Z1818,Z2768,Z3787⟩,⟨Z992,Z2023,(R u121 Z2936 121),Z3932⟩⟩,⟨⟨(R u65 Z129 65),Z1305,Z2346,Z3399⟩,⟨Z473,(R u96 Z1655 96),(R Z2592 u122 122),Z3665⟩,⟨(R (R u15 Z748 15) u47 47),(R Z1869 u108 108),(R Z2803 u117 117),Z3828⟩,⟨(R u85 Z1060 85),Z2049,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4041⟩⟩,⟨⟨Z174,Z1434,Z2372,Z3500⟩,⟨Z500,Z1750,Z2645,Z3716⟩,⟨Z883,(R u37 Z1913 37),(R (R Z2854 u117 117) u127 127),Z3868⟩,⟨(R u85 Z1109 85),(R u121 Z2093 121),(R u121 Z3137 121),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4137,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1194,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3301⟩,⟨Z333,(R (R Z1523 u14 14) u32 32),Z2469,Z3563⟩,⟨Z567,(R Z1791 u33 33),Z2692,Z3765⟩,⟨Z936,(R u101 Z1995 101),Z2908,Z3907⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1228 96),(R u101 Z2311 101),Z3323⟩,⟨(R u1 Z421 1),(R u63 (R u15 Z1569 15) 63),Z2560,Z3641⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z1839 u44 44) u52 52),(R Z2776 u53 53),Z3811⟩,⟨(R (R Z1013 u28 28) u52 52),Z2029,(R u121 Z2940 121),Z3938⟩⟩,⟨⟨Z149,(R Z1313 u58 58),Z2356,Z3433⟩,⟨(R Z480 u14 14),Z1712,Z2610,Z3680⟩,⟨(R u15 Z784 15),(R u37 Z1879 37),Z2812,Z3833⟩,⟨(R u21 Z1077 21),Z2054,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4047⟩⟩,⟨⟨Z178,(R u96 Z1438 96),Z2376,Z3508⟩,⟨(R u78 Z504 78),Z1755,Z2676,Z3722⟩,⟨Z898,(R u101 Z1936 101),Z2862,Z3876⟩,⟨(R u21 Z1130 21),(R u121 Z2106 121),Z3166,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4145,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1206 u32 32),(R (R Z2196 u47 47) u59 59),(R u96 Z3305 96)⟩,⟨Z372,(R u78 Z1532 78),(R Z2484 u108 108),Z3570⟩,⟨(R (R Z589 u28 28) u44 44),Z1799,Z2697,Z3775⟩,⟨(R (R Z962 u17 17) u27 27),(R u101 Z2000 101),(R u57 Z2923 57),Z3914⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1256 u17 17) u27 27),Z2325,Z3331⟩,⟨(R u65 Z443 65),(R u96 Z1644 96),(R (R Z2567 u52 52) u58 58),Z3651⟩,⟨(R u78 Z718 78),(R (R Z1844 u44 44) u52 52),Z2791,Z3818⟩,⟨Z1037,Z2034,(R u121 Z2944 121),Z4024⟩⟩,⟨⟨Z155,(R Z1336 u122 122),(R u78 Z2362 78),Z3439⟩,⟨Z489,Z1727,(R (R Z2618 u52 52) u59 59),Z3697⟩,⟨(R u96 (R u78 Z815 78) 96),(R u101 Z1895 101),(R u63 Z2823 63),Z3858⟩,⟨(R u21 Z1083 21),Z2058,(R (R Z3102 u108 108) u122 122),(R (R Z4055 u27 27) u91 91)⟩⟩,⟨⟨Z184,Z1447,(R (R Z2432 u79 79) u127 127),Z3514⟩,⟨Z516,(R Z1763 u97 97),Z2680,Z3745⟩,⟨(R Z906 u17 17),(R u101 Z1941 101),(R (R Z2880 u52 52) u64 64),Z3880⟩,⟨(R u21 Z1142 21),(R (R Z2138 u44 44) u58 58),(R (R Z3181 u58 58) u64 64),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4122,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1166 85),(R (R Z2164 u108 108) u122 122),(R Z3209 u122 122)⟩,⟨(R (R Z272 u5 5) u14 14),(R u21 Z1462 21),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3524⟩,⟨(R u15 Z530 15),Z1773,Z2685,Z3758⟩,⟨Z924,(R u37 Z1971 37),Z2890,Z3885⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4162,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 Z1219 96),(R Z2220 u108 108),(R u96 Z3310 96)⟩,⟨Z404,(R u96 Z1541 96),(R u57 Z2490 57),Z3604⟩,⟨(R Z613 u108 108),(R Z1813 u97 97),Z2765,Z3783⟩,⟨(R (R Z988 u81 81) u91 91),Z2019,(R u57 Z2928 57),Z3928⟩⟩,⟨⟨(R u65 Z118 65),Z1288,Z2340,Z3341⟩,⟨Z462,(R u96 Z1652 96),(R Z2588 u122 122),Z3658⟩,⟨(R u15 Z727 15),(R Z1866 u108 108),Z2797,Z3825⟩,⟨(R u21 Z1046 21),Z2045,(R (R Z3050 u91 91) u127 127),Z4031⟩⟩,⟨⟨Z160,(R u96 Z1431 96),Z2369,Z3495⟩,⟨(R u78 Z497 78),(R Z1735 u33 33),Z2642,Z3712⟩,⟨(R u96 Z820 96),(R u37 Z1908 37),Z2842,Z3863⟩,⟨(R u85 Z1106 85),(R u57 Z2076 57),(R u57 Z3112 57),(R (R Z4062 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4131,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1180,(R (R Z2169 u108 108) u122 122),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩,⟨(R u78 Z288 78),Z1507,(R (R Z2461 u44 44) u64 64),Z3546⟩,⟨(R (R Z564 u79 79) u91 91),Z1785,Z2689,Z3762⟩,⟨(R Z931 u81 81),(R u101 Z1986 101),Z2904,Z3901⟩⟩,⟨⟨Z87,(R u96 Z1225 96),(R u37 Z2284 37),Z3319⟩,⟨(R u1 Z415 1),(R u78 Z1545 78),Z2541,Z3635⟩,⟨(R Z617 u108 108),Z1819,Z2769,Z3789⟩,⟨Z995,Z2025,(R u121 Z2937 121),Z3933⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1310 u28 28) u58 58),(R Z2351 u14 14),Z3412⟩,⟨Z474,(R u96 Z1656 96),(R Z2593 u122 122),Z3666⟩,⟨(R (R u15 Z749 15) u47 47),(R Z1870 u108 108),(R Z2804 u117 117),Z3829⟩,⟨(R u85 Z1062 85),Z2050,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4042⟩⟩,⟨⟨Z175,Z1435,(R u78 Z2373 78),Z3501⟩,⟨Z501,Z1752,Z2646,Z3718⟩,⟨Z894,(R u101 Z1932 101),(R (R Z2856 u117 117) u127 127),Z3873⟩,⟨(R u85 Z1111 85),(R u121 Z2096 121),(R u121 Z3138 121),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4139,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1195,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3302⟩,⟨Z336,(R (R Z1524 u14 14) u32 32),Z2471,Z3564⟩,⟨Z576,Z1796,Z2693,Z3769⟩,⟨Z943,(R u101 Z1996 101),Z2909,Z3908⟩⟩,⟨⟨(R u1 Z92 1),Z1235,(R u101 Z2313 101),Z3325⟩,⟨(R u65 Z434 65),(R u63 (R u15 Z1573 15) 63),(R (R Z2562 u52 52) u58 58),Z3644⟩,⟨(R u78 Z698 78),(R Z1840 u44 44),(R Z2777 u53 53),Z3813⟩,⟨(R (R Z1014 u28 28) u52 52),Z2030,(R u121 Z2941 121),Z4017⟩⟩,⟨⟨Z150,(R (R Z1314 u28 28) u58 58),Z2358,Z3434⟩,⟨(R Z484 u14 14),Z1723,Z2613,Z3689⟩,⟨(R u15 Z786 15),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2813,Z3835⟩,⟨(R u21 Z1078 21),Z2055,(R (R Z3099 u108 108) u122 122),Z4048⟩⟩,⟨⟨Z181,(R u96 Z1439 96),Z2409,Z3509⟩,⟨Z505,Z1758,Z2677,Z3724⟩,⟨Z899,(R u101 Z1937 101),Z2863,Z3877⟩,⟨(R u21 Z1131 21),Z2117,Z3178,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4146,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u96 Z1213 96),Z2215,(R u96 Z3306 96)⟩,⟨Z373,(R u78 Z1536 78),Z2485,Z3598⟩,⟨(R (R Z590 u28 28) u44 44),Z1800,Z2698,Z3776⟩,⟨Z968,Z2009,(R u57 Z2924 57),Z3916⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1268 121),Z2329,Z3333⟩,⟨(R u65 Z449 65),(R u96 Z1645 96),Z2579,Z3652⟩,⟨(R u78 Z719 78),Z1854,Z2792,Z3820⟩,⟨Z1039,Z2035,(R (R u121 Z2945 121) u122 122),Z4025⟩⟩,⟨⟨Z156,(R Z1337 u122 122),(R u78 Z2365 78),Z3449⟩,⟨(R u78 Z491 78),Z1728,(R (R Z2619 u52 52) u59 59),Z3703⟩,⟨(R u78 Z816 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u63 Z2824 63),Z3859⟩,⟨(R u21 Z1085 21),Z2064,(R (R Z3104 u108 108) u122 122),(R (R Z4056 u27 27) u91 91)⟩⟩,⟨⟨Z185,(R u21 Z1449 21),(R (R Z2433 u79 79) u127 127),Z3515⟩,⟨(R u15 Z517 15),Z1765,Z2681,Z3746⟩,⟨(R Z908 u17 17),Z1958,(R (R Z2881 u52 52) u64 64),Z3881⟩,⟨(R u21 Z1144 21),(R (R Z2140 u44 44) u58 58),(R (R Z3184 u58 58) u64 64),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4125,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1168 85),(R (R Z2166 u108 108) u122 122),(R Z3210 u122 122)⟩,⟨(R u78 Z284 78),(R u85 Z1490 85),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3525⟩,⟨Z542,Z1774,Z2686,Z3759⟩,⟨Z927,(R u37 Z1974 37),Z2897,Z3886⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4163,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1221,(R Z2221 u108 108),(R Z3311 u127 127)⟩,⟨Z405,(R u96 (R u78 Z1542 78) 96),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3613⟩,⟨(R Z614 u108 108),(R Z1814 u97 97),Z2766,Z3784⟩,⟨Z989,Z2020,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3929⟩⟩,⟨⟨(R u65 Z125 65),Z1294,Z2341,Z3376⟩,⟨Z463,(R u96 Z1653 96),(R Z2589 u122 122),Z3661⟩,⟨(R u15 Z730 15),Z1867,Z2798,Z3826⟩,⟨(R u21 Z1050 21),Z2046,Z3052,(R (R Z4034 u27 27) u91 91)⟩⟩,⟨⟨Z161,(R u96 Z1432 96),(R u78 Z2370 78),Z3496⟩,⟨(R u78 Z498 78),(R Z1737 u33 33),Z2643,Z3713⟩,⟨(R u96 Z822 96),(R u37 Z1910 37),Z2851,Z3864⟩,⟨(R u85 Z1107 85),(R u57 Z2080 57),(R u63 (R u57 Z3117 57) 63),(R (R Z4063 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4133,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1182,Z2170,(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨(R Z296 u69 69),Z1518,Z2464,Z3548⟩,⟨Z565,(R Z1787 u33 33),Z2690,Z3763⟩,⟨(R Z932 u81 81),(R u101 Z1987 101),Z2906,(R (R Z3902 u27 27) u91 91)⟩⟩,⟨⟨Z88,(R u96 Z1226 96),(R Z2299 u47 47),Z3321⟩,⟨(R u1 Z417 1),(R u78 Z1546 78),Z2548,Z3637⟩,⟨(R (R Z643 u5 5) u14 14),Z1822,Z2770,Z3791⟩,⟨Z1001,Z2026,(R u121 Z2938 121),Z3936⟩⟩,⟨⟨Z141,(R (R Z1311 u28 28) u58 58),(R Z2353 u14 14),Z3417⟩,⟨Z475,(R u96 Z1657 96),Z2594,Z3668⟩,⟨Z777,(R u37 Z1873 37),Z2806,Z3830⟩,⟨(R u85 Z1066 85),Z2051,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4043⟩⟩,⟨⟨Z176,Z1436,(R u78 Z2374 78),Z3505⟩,⟨(R u78 Z502 78),Z1753,Z2674,Z3719⟩,⟨Z896,(R u101 Z1933 101),(R (R Z2858 u117 117) u127 127),Z3874⟩,⟨(R u85 Z1112 85),(R u121 Z2100 121),(R (R Z3155 u117 117) u127 127),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4141,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1201,(R (R Z2194 u44 44) u59 59),(R u96 Z3303 96)⟩,⟨(R (R Z347 u69 69) u79 79),(R u96 Z1527 96),(R Z2482 u108 108),Z3568⟩,⟨(R Z587 u44 44),Z1797,Z2695,Z3773⟩,⟨Z946,(R u101 Z1997 101),Z2910,Z3909⟩⟩,⟨⟨(R u1 Z99 1),(R u57 Z1242 57),(R u101 Z2317 101),Z3327⟩,⟨(R u65 Z437 65),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R Z2563 u52 52) u58 58),Z3645⟩,⟨(R u78 Z713 78),(R (R Z1842 u44 44) u52 52),(R Z2778 u53 53),Z3816⟩,⟨(R (R Z1015 u28 28) u52 52),Z2031,(R u121 Z2942 121),(R (R Z4018 u27 27) u91 91)⟩⟩,⟨⟨Z151,Z1317,(R u78 Z2359 78),Z3436⟩,⟨(R u78 Z486 78),Z1724,(R (R Z2615 u52 52) u59 59),Z3690⟩,⟨Z795,(R u101 Z1889 101),(R u63 Z2814 63),Z3841⟩,⟨(R u21 Z1080 21),Z2056,(R Z3100 u122 122),(R (R Z4053 u27 27) u91 91)⟩⟩,⟨⟨Z182,Z1440,Z2413,Z3510⟩,⟨Z512,(R Z1760 u97 97),Z2678,Z3735⟩,⟨Z901,(R u101 Z1938 101),Z2869,Z3878⟩,⟨(R u21 Z1133 21),Z2124,(R (R Z3179 u58 58) u64 64),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4150,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1215,(R Z2217 u108 108),Z3307⟩,⟨Z375,(R u96 (R u78 Z1538 78) 96),(R Z2486 u108 108),Z3601⟩,⟨(R (R Z591 u28 28) u44 44),Z1801,Z2699,Z3778⟩,⟨Z969,Z2011,(R u57 Z2925 57),Z3922⟩⟩,⟨⟨(R u65 Z115 65),(R u121 Z1271 121),Z2330,Z3335⟩,⟨(R u65 Z450 65),(R u96 Z1646 96),Z2580,Z3653⟩,⟨(R u78 Z720 78),Z1860,Z2793,Z3821⟩,⟨Z1040,Z2042,(R u121 Z3027 121),Z4026⟩⟩,⟨⟨Z157,(R Z1338 u122 122),Z2366,Z3467⟩,⟨(R u78 Z492 78),Z1729,Z2630,Z3707⟩,⟨(R u96 (R u78 Z817 78) 96),Z1905,(R Z2829 u53 53),Z3860⟩,⟨Z1102,(R u57 Z2067 57),Z3105,(R (R Z4057 u27 27) u91 91)⟩⟩,⟨⟨Z186,(R u21 Z1456 21),(R (R Z2434 u79 79) u127 127),Z3517⟩,⟨(R u15 Z519 15),Z1770,Z2682,Z3747⟩,⟨Z920,(R u37 Z1959 37),(R (R Z2884 u52 52) u64 64),Z3882⟩,⟨(R u85 Z1156 85),(R (R Z2141 u44 44) u58 58),(R Z3205 u122 122),Z4117⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
