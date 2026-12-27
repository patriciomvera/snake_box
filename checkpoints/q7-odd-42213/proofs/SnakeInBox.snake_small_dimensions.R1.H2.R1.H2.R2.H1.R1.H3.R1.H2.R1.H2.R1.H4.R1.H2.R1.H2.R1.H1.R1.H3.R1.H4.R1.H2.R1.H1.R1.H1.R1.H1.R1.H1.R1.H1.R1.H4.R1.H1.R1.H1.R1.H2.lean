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
private def s2692155 : Store4 := (node (node (node (node (node (lf 57349) (lf 12684992677) (lf 188022327394326) (lf 3260675)) (node (lf 110511187370117) (lf 101716973658265) (lf 9445746397716005126304) (lf 3227973)) (node (lf 1677910023) (lf 127007486189767) (lf 68726792429613) (lf 3285391)) (node (lf 55528894308389) (lf 16040714439) (lf 1859763) (lf 126455112319016))) (node (node (lf 11074084997) (lf 16040452239) (lf 1810525) (lf 3375385)) (node (lf 113261375774854) (lf 11658900734477227950124) (lf 1062977070778040516) (lf 3260747)) (node (lf 10330320810210796666888) (lf 1477224663142154308) (lf 1957999) (lf 3506553)) (node (lf 1026915284316102788) (lf 62128917192721) (lf 136905708339384) (lf 1884262))) (node (node (lf 10134560903) (lf 97318524493969) (lf 14832853205) (lf 3326247)) (node (lf 12013756563) (lf 55531042054213) (lf 8781695141208057757862) (lf 3490135)) (node (lf 119859250946194) (lf 745551) (lf 62129856946257) (lf 3506559)) (node (lf 26940786647049) (lf 8855446076609906966728) (lf 1711436586065690684) (lf 131955623329876))) (node (node (lf 22541666230281) (lf 33538661720085) (lf 122610177982670) (lf 3375413)) (node (lf 12147925139) (lf 954875284611965060) (lf 132506789388457) (lf 3391845)) (node (lf 270361) (lf 13758931085) (lf 9445818463007429755056) (lf 109961363914776)) (node (lf 8560118009301034107016) (lf 51132995510293) (lf 25636585582) (lf 131956831289446)))) (node (node (node (lf 1204357) (lf 15906218125) (lf 999917328870719638) (lf 3375365)) (node (lf 110512261177481) (lf 101716906541208) (lf 6913040483) (lf 3227975)) (node (lf 5838659591) (lf 127007083520135) (lf 139104396091621) (lf 3457393)) (node (lf 55528894275589) (lf 8781650092566125265038) (lf 16712130775) (lf 109963242962996))) (node (node (lf 11074183301) (lf 62125695688745) (lf 53332555767885) (lf 3490073)) (node (lf 7674638247921714299016) (lf 139100905971885) (lf 1892455) (lf 3293521)) (node (lf 1261025489527668744) (lf 114912455614661) (lf 7584210991) (lf 3375485)) (node (lf 56627600613383) (lf 132505178595529) (lf 8389615707) (lf 116561655005256))) (node (node (lf 11208417415) (lf 1080961229026328744) (lf 15101305045) (lf 3457321)) (node (lf 46730922074131) (lf 55531042021381) (lf 132506789404901) (lf 3277149)) (node (lf 12684894349) (lf 1794255) (lf 1657386792661942320) (lf 1179664)) (node (lf 1333091880732508168) (lf 5839167571) (lf 141304224768237) (lf 125358687682646))) (node (node (lf 79790579942186610048679940) (lf 1387141674136010772) (lf 193520556802080) (lf 3506485)) (node (lf 12147957909) (lf 1630279) (lf 136905372803273) (lf 3539301)) (node (lf 2214797329) (lf 1695823) (lf 811091) (lf 125354526933016)) (node (lf 1433773) (lf 12544200348022960848916) (lf 141304224751857) (lf 138554572243056)))) (node (node (node (lf 1409359877) (lf 7449485359) (lf 1794139) (lf 3547567)) (node (lf 1207006482650996740) (lf 16845873339) (lf 59930162274341) (lf 3408201)) (node (lf 117657945956498) (lf 963883583378350214) (lf 139104396091565) (lf 3359091)) (node (lf 125905692598437) (lf 62128917192783) (lf 3080313) (lf 126455917625396))) (node (node (lf 1105927) (lf 26941055115281) (lf 12839492374438441861204) (lf 3359007)) (node (lf 1204243) (lf 175925887369248) (lf 1612349146651181094) (lf 3424597)) (node (lf 101715631349909) (lf 1044949476249747652) (lf 132507192058063) (lf 3473789)) (node (lf 127005338443943) (lf 123709085556937) (lf 16980599003) (lf 126457259802696))) (node (node (lf 1122313) (lf 1378133375302656018) (lf 139103053717709) (lf 3195179)) (node (lf 46732801155093) (lf 117111747322053) (lf 136905372803303) (lf 3375457)) (node (lf 846764701211852940) (lf 6241755205) (lf 141303419363537) (lf 123154966773776)) (node (lf 101716168335497) (lf 5839151123) (lf 141304224522429) (lf 125359358771296))) (node (node (lf 92918464454791) (lf 103916265447589) (lf 141302345490653) (lf 3375425)) (node (lf 117110136316053) (lf 47833655336967) (lf 8855486620552901755048) (lf 3457383)) (node (lf 10805780625) (lf 7449731143) (lf 2056439) (lf 138548666662936)) (node (lf 1417261) (lf 120960574963860) (lf 141304157634800) (lf 1417261)))) (node (node (node (lf 4630683653) (lf 11879702671) (lf 16846151899) (lf 3178765)) (node (lf 11611021453) (lf 8389107771) (lf 1603340847750348836) (lf 3539273)) (node (lf 18143619768341) (lf 44535120453701) (lf 139104127393965) (lf 3408249)) (node (lf 125905692565637) (lf 62128917192781) (lf 141303956185273) (lf 1736788))) (node (node (lf 1543626759) (lf 7583703081) (lf 123709890978005) (lf 3326245)) (node (lf 10134659219) (lf 21475229728) (lf 127008828350631) (lf 3359063)) (node (lf 828746454143238280) (lf 1044949476249747592) (lf 131957436235982) (lf 3383707)) (node (lf 126455515504774) (lf 132506252353737) (lf 2072701) (lf 117661971955796))) (node (node (lf 13745036271621) (lf 102266662445202) (lf 123710025195735) (lf 3522861)) (node (lf 10182981059645083369476) (lf 125907571875973) (lf 136904835915945) (lf 3490145)) (node (lf 157232310468630) (lf 14832771277) (lf 9445818464107210014928) (lf 136349106503696)) (node (lf 101716705222793) (lf 14698602707) (lf 1153060609606779068) (lf 126459138850916))) (node (node (lf 110512261111943) (lf 846777897163571348) (lf 141302345474209) (lf 3506497)) (node (lf 117110136283269) (lf 12027664488512367419398) (lf 62129722662957) (lf 3244397)) (node (lf 1351717) (lf 14027448519) (lf 2056419) (lf 116559507521576)) (node (lf 7315365933) (lf 1761367) (lf 3187075) (lf 7315365933))))) (node (node (node (node (lf 155653) (lf 11611185293) (lf 122609976533143) (lf 3293443)) (node (lf 110512261111941) (lf 136901614280873) (lf 1153045214564843680) (lf 3293509)) (node (lf 5838675991) (lf 113812943986823) (lf 13429734148748914294828) (lf 3375473)) (node (lf 55528088969221) (lf 13893165199) (lf 1728691) (lf 131952670539816))) (node (node (lf 13221568645) (lf 1450033) (lf 53332555817045) (lf 3408153)) (node (lf 1187857) (lf 12685107381) (lf 1062977070778040484) (lf 3293515)) (node (lf 1261025489527685140) (lf 1477220814650114056) (lf 7584211047) (lf 3539321)) (node (lf 1026919682631049348) (lf 101553310987325458780586000) (lf 140754200363192) (lf 1966192))) (node (node (lf 11208302727) (lf 132503030849705) (lf 16980353243) (lf 3375401)) (node (lf 7748434236364146507923) (lf 46734143692805) (lf 9076843046387410583718) (lf 3539287)) (node (lf 10805797013) (lf 181425459019852) (lf 62129856716849) (lf 3539327)) (node (lf 10920688686960707141640) (lf 8855378520966094717072) (lf 1711436586065559612) (lf 136353669906516))) (node (node (lf 40133852274697) (lf 1387141674136125476) (lf 1843297) (lf 3391797)) (node (lf 14295408787) (lf 1026932878649892996) (lf 136904835899593) (lf 3424613)) (node (lf 6509830169) (lf 15906611405) (lf 1007715) (lf 116558433779736)) (node (lf 385069) (lf 1531274456545771588) (lf 3129466) (lf 136354877866086)))) (node (node (node (lf 1204359) (lf 1433647) (lf 1108007568553951382) (lf 3416479)) (node (lf 110512261243017) (lf 136351858458792) (lf 15504023779) (lf 3293511)) (node (lf 118207768879251) (lf 127008023109831) (lf 132507057823949) (lf 3482023)) (node (lf 10773348923201055662084) (lf 1712209) (lf 16577781975) (lf 117659824472116))) (node (node (lf 13221666949) (lf 3288719377) (lf 68725987057749) (lf 3522841)) (node (lf 7674638256168252850316) (lf 16980091061) (lf 61029808365639) (lf 3342673)) (node (lf 101715094462613) (lf 128106595147973) (lf 7449927759) (lf 3391869)) (node (lf 1324083581899038726) (lf 114912858284177) (lf 8389615675) (lf 117661166649416))) (node (node (lf 13355901063) (lf 1466419) (lf 139103322218701) (lf 3506473)) (node (lf 46732801122323) (lf 11953868503918762827780) (lf 136904835916005) (lf 3293533)) (node (lf 14832377997) (lf 14631420108) (lf 1657386792527724592) (lf 109960827043856)) (node (lf 1333091880732491784) (lf 6107603027) (lf 141304224768221) (lf 126458199326806))) (node (node (lf 79791760533807327459983364) (lf 103916265447603) (lf 1585320401323032608) (lf 3522869)) (node (lf 14295441557) (lf 47834058006599) (lf 136905372803241) (lf 3359079)) (node (lf 53328528744465) (lf 5436465223) (lf 811059) (lf 126454038577176)) (node (lf 1532077) (lf 1531274456545656852) (lf 141304224751841) (lf 1532077)))) (node (node (node (lf 2483101701) (lf 7449468967) (lf 8255152219) (lf 3383707)) (node (lf 1207006484530069517) (lf 12550824091) (lf 1603340847750594628) (lf 3424585)) (node (lf 117657945956486) (lf 1035941177416278150) (lf 139104127590605) (lf 3391859)) (node (lf 99517145063557) (lf 53331750412305) (lf 3080313) (lf 131953475846196))) (node (node (lf 1543577607) (lf 62125695672361) (lf 12839492374438441861196) (lf 3522847)) (node (lf 1543675923) (lf 21475328048) (lf 1612345298024710182) (lf 3473749)) (node (lf 101715094446217) (lf 936859236700815496) (lf 132507192058031) (lf 3506557)) (node (lf 127004935774343) (lf 132505178579145) (lf 16980598971) (lf 131954818023496))) (node (node (lf 22541666164743) (lf 12550840499) (lf 14832804045) (lf 3244331)) (node (lf 46732801122309) (lf 125907840344261) (lf 132506789404873) (lf 3408225)) (node (lf 990879889287708812) (lf 7315497029) (lf 132507057856721) (lf 125353990062096)) (node (lf 101716705222821) (lf 14430150867) (lf 139104127525053) (lf 126458870415456))) (node (node (lf 110510650499207) (lf 103916265447573) (lf 123710025212065) (lf 3408193)) (node (lf 12147925125) (lf 56629748359175) (lf 1941613) (lf 3506535)) (node (lf 15100813465) (lf 5302181903) (lf 2023651) (lf 98967321215016)) (node (lf 3288703013) (lf 117112082825364) (lf 141304157569248) (lf 3288703013)))) (node (node (node (lf 4630814725) (lf 16040468655) (lf 14967070875) (lf 3293453)) (node (lf 13758505101) (lf 4094074925) (lf 130307766132933) (lf 3162443)) (node (lf 13745439023113) (lf 40136939708425) (lf 1080994217999302828) (lf 3424633)) (node (lf 125906229436549) (lf 62128917192777) (lf 140754200477928) (lf 1753174))) (node (node (lf 2617434119) (lf 62125695639569) (lf 139103322218715) (lf 3211559)) (node (lf 12013707411) (lf 175925887369248) (lf 131407143297191) (lf 3408215)) (node (lf 828750302635278472) (lf 1044949476249731208) (lf 131957436039342) (lf 3408255)) (node (lf 1384489) (lf 123709085524113) (lf 68727732019293) (lf 123159530176596))) (node (node (lf 22541666164741) (lf 1482805) (lf 123710025162959) (lf 3211569)) (node (lf 10268876947) (lf 125908377247941) (lf 128108608430249) (lf 3514795)) (node (lf 157232310468622) (lf 15906513101) (lf 9445818464107210014896) (lf 92369177608216)) (node (lf 8560081976655523119240) (lf 14430134419) (lf 1139548160517701820) (lf 131956697071716))) (node (node (lf 84122371432581) (lf 828761849185206420) (lf 1153045214564942032) (lf 3522881)) (node (lf 1237015) (lf 12027736546106405347334) (lf 68727060930637) (lf 3309933)) (node (lf 29140078370853) (lf 14966989007) (lf 2056403) (lf 117659019165736)) (node (lf 90673421238059478307602444) (lf 188022327492678) (lf 3195139) (lf 90673421238059478307602444))))) (node (node (node (node (lf 141838207991812) (lf 15906218149) (lf 135804653068439) (lf 3326211)) (node (lf 92919001391241) (lf 136901614280857) (lf 1153045214430625952) (lf 3162439)) (node (lf 47830433718279) (lf 127008023060679) (lf 13429788193594314162220) (lf 3408241)) (node (lf 55528894341157) (lf 16040845519) (lf 1126035161941164210) (lf 136350717116456))) (node (node (lf 11074117765) (lf 3288719401) (lf 68725987057755) (lf 3424537)) (node (lf 97317584773257) (lf 16980091067) (lf 1044961022799544484) (lf 3342667)) (node (lf 1261021641035644936) (lf 1477224663142154248) (lf 62129856897103) (lf 3187075)) (node (lf 1368103) (lf 101553901350691461298487312) (lf 2056315) (lf 2031736))) (node (node (lf 13355786375) (lf 132503030849681) (lf 123709890928845) (lf 3408169)) (node (lf 1220629) (lf 55530236715013) (lf 9076870068535266164902) (lf 3178845)) (node (lf 12684894363) (lf 1695949) (lf 1657386792662171728) (lf 83572547584016)) (node (lf 1333091880732508196) (lf 8855446076609906966672) (lf 14020088513050138345532) (lf 138552693194836))) (node (node (lf 40134926016521) (lf 1387141674136125460) (lf 53332555735073) (lf 3424565)) (node (lf 117110136283283) (lf 1026937276696404100) (lf 136904835899561) (lf 3457381)) (node (lf 270353) (lf 15906480269) (lf 1007699) (lf 117657945423896)) (node (lf 483375) (lf 1531274456545771540) (lf 3129454) (lf 138553901154406)))) (node (node (node (lf 9798992004) (lf 3288719399) (lf 1108003719927611542) (lf 3449251)) (node (lf 6198790635083801870468) (lf 136351858360472) (lf 15436906723) (lf 3342663)) (node (lf 118207768879239) (lf 118211393151111) (lf 132507057823917) (lf 3506545)) (node (lf 10773348927599370608644) (lf 53331750412361) (lf 2039929) (lf 123157382692916))) (node (node (lf 13221798021) (lf 7583703087) (lf 68725987057741) (lf 3277083)) (node (lf 7674638256168252850312) (lf 16980091053) (lf 61029808136231) (lf 3375445)) (node (lf 101715631349911) (lf 110514274869385) (lf 7449927727) (lf 3416479)) (node (lf 1324114368627269638) (lf 132506252353743) (lf 1007707) (lf 123158724870216))) (node (node (lf 13356032135) (lf 3959857203) (lf 15101305037) (lf 3522857)) (node (lf 29138736029701) (lf 11953940561512800755716) (lf 128108608659657) (lf 3342685)) (node (lf 14832607393) (lf 5436448837) (lf 141303419363565) (lf 116557896908816)) (node (lf 101716168335525) (lf 5704933395) (lf 141304224653533) (lf 131955757547606))) (node (node (lf 79791760605864921497911300) (lf 101716973740197) (lf 193520556703776) (lf 3178813)) (node (lf 99516071190661) (lf 56630151028807) (lf 132506789159081) (lf 3408231)) (node (lf 6509830169) (lf 7449747535) (lf 679987) (lf 131951596797976)) (node (lf 1532079) (lf 117112149942421) (lf 141304224686305) (lf 1532079)))) (node (node (node (lf 4630585349) (lf 7449468943) (lf 14967087323) (lf 3178761)) (node (lf 9731940485) (lf 1548349) (lf 1603340847750594596) (lf 3457353)) (node (lf 117657878806662) (lf 1035945575865442438) (lf 139104127590573) (lf 3252619)) (node (lf 125906229469349) (lf 53331750395977) (lf 3080313) (lf 136351522422836))) (node (node (lf 2617319431) (lf 7583703085) (lf 12839492372788973043788) (lf 3178789)) (node (lf 1812127763) (lf 21475328032) (lf 1612349146650951718) (lf 3490133)) (node (lf 720660063086346376) (lf 8560226109437932765320) (lf 132507191861423) (lf 3539325)) (node (lf 95668787273862) (lf 132506252353741) (lf 16846119099) (lf 136352864600136))) (node (node (lf 40133852209159) (lf 12148170899) (lf 16980353237) (lf 3309867)) (node (lf 10182836929063844724740) (lf 125908377215173) (lf 132506789404841) (lf 3440993)) (node (lf 990895282450497676) (lf 7315628109) (lf 132507057856689) (lf 126453501706256)) (node (lf 101716168319113) (lf 14698586323) (lf 1153060609606910172) (lf 131956428636256))) (node (node (lf 92919001325703) (lf 101716973625493) (lf 141302345490641) (lf 3440961)) (node (lf 14295408773) (lf 56630687948871) (lf 68727060930661) (lf 3539303)) (node (lf 15100813457) (lf 7449731087) (lf 2023635) (lf 1376296)) (node (lf 4094042157) (lf 990909030104334484) (lf 141303889133792) (lf 4094042157)))) (node (node (node (lf 78582687194285503361908741) (lf 11745419407) (lf 16846119067) (lf 3178773)) (node (lf 13758472325) (lf 8389107765) (lf 128108474179749) (lf 3195211)) (node (lf 18143619768329) (lf 44535120453641) (lf 1135039063399170220) (lf 3449251)) (node (lf 810742502202318980) (lf 53331750363153) (lf 1153058410315186360) (lf 1835104))) (node (node (lf 4764917767) (lf 7583703057) (lf 15101305051) (lf 3227943)) (node (lf 10403111059) (lf 1613893) (lf 9076870068535266394310) (lf 3424599)) (node (lf 828750302635262088) (lf 647245) (lf 131407076245678) (lf 3441023)) (node (lf 26940786663461) (lf 132505178546321) (lf 68726792364093) (lf 125358553464916))) (node (node (lf 40133852209157) (lf 33538661834789) (lf 1008928926708973774) (lf 3227955)) (node (lf 99516071190675) (lf 125907840311429) (lf 136905372803301) (lf 3539297)) (node (lf 157232310435854) (lf 14832738501) (lf 8892402629997261095088) (lf 98966247473176)) (node (lf 8560118005452542083208) (lf 14698569875) (lf 1153060608667254972) (lf 136354743648356))) (node (node (lf 92918464454789) (lf 846776247694688404) (lf 1013431976714698912) (lf 3547567)) (node (lf 1677910035) (lf 12027736550504854511622) (lf 68727060930605) (lf 3342701)) (node (lf 55528357437477) (lf 16040730831) (lf 2056371) (lf 123156577386536)) (node (lf 11879686309) (lf 188022327492630) (lf 3227907) (lf 11879686309))))) (node (node (node (node (lf 1106053) (lf 15906349229) (lf 1108007568553951430) (lf 3350935)) (node (lf 110511187435657) (lf 136901614182553) (lf 1859683) (lf 3211591)) (node (lf 5838659603) (lf 118210990497927) (lf 13429788191944442740780) (lf 3441009)) (node (lf 55528357404677) (lf 14966972559) (lf 16712130791) (lf 1474612))) (node (node (lf 13221601413) (lf 26941189333009) (lf 68725718605909) (lf 3473689)) (node (lf 7674566190327676371080) (lf 12685058221) (lf 1062975421309026468) (lf 3359055)) (node (lf 1261025489527685128) (lf 1477224663142137864) (lf 7584211023) (lf 3219847)) (node (lf 56628003282983) (lf 123709085573321) (lf 1024123) (lf 2064508))) (node (node (lf 10134610055) (lf 132503030833321) (lf 139103322218709) (lf 3424553)) (node (lf 29138736029715) (lf 55531042086981) (lf 9076870067985174806694) (lf 3244381)) (node (lf 12684894357) (lf 1794253) (lf 1657386792662171696) (lf 92368640737296)) (node (lf 1333088032240467976) (lf 1728595) (lf 1711436585126035516) (lf 123159664394326))) (node (node (lf 40134926082057) (lf 1387137825643986964) (lf 193520556802128) (lf 3473717)) (node (lf 10268876933) (lf 1026937276964839556) (lf 128108474212521) (lf 3506533)) (node (lf 794657) (lf 8707854109071898083468) (lf 1007667) (lf 123155503644696)) (node (lf 163831125229612) (lf 1531270608053633044) (lf 25636585582) (lf 136355548954736)))) (node (node (node (lf 1089541) (lf 3288719375) (lf 1108007568553853078) (lf 3514795)) (node (lf 7379454317793297612932) (lf 12685107355) (lf 1876069) (lf 3375433)) (node (lf 83573018345606) (lf 127008023044231) (lf 139104396091597) (lf 3539313)) (node (lf 99517413531813) (lf 62127843434569) (lf 3080313) (lf 125356405981236))) (node (node (lf 7231862348606289805445) (lf 3288703017) (lf 68725718556749) (lf 3326235)) (node (lf 7674638256168252833928) (lf 1135011022429913260) (lf 1612349146651181126) (lf 3391829)) (node (lf 101715094462601) (lf 128106595131529) (lf 13503521126143398363182) (lf 3441021)) (node (lf 96218610196615) (lf 123709085573265) (lf 1007675) (lf 125357748158536))) (node (node (lf 7305658333200028598407) (lf 3557187603) (lf 16980386013) (lf 3162411)) (node (lf 46730922074117) (lf 11953940565911115702276) (lf 128108608659625) (lf 3318163)) (node (lf 14832607373) (lf 6241787981) (lf 141303419363561) (lf 117657408552976)) (node (lf 101716705222823) (lf 6107619411) (lf 141304224653501) (lf 136353804124246))) (node (node (lf 84122371432583) (lf 103915996995749) (lf 1585320401323032608) (lf 3350935)) (node (lf 117108257235077) (lf 56630687899719) (lf 136904835670185) (lf 3424615)) (node (lf 6509830161) (lf 5436465167) (lf 1666398938913718322) (lf 136349643374616)) (node (lf 12483674284) (lf 120960574963908) (lf 141303956250849) (lf 12483674284)))) (node (node (node (lf 2483200005) (lf 11879702695) (lf 16846135515) (lf 3211529)) (node (lf 112709673787525) (lf 4094124085) (lf 1603336999258325028) (lf 3490121)) (node (lf 1253401) (lf 1646665) (lf 130307497500845) (lf 3375481)) (node (lf 125905424130181) (lf 62127843418185) (lf 3080313) (lf 1638472))) (node (node (lf 4764803079) (lf 3288670225) (lf 12839492374438441812044) (lf 3309861)) (node (lf 3422740499) (lf 175925887369248) (lf 128108608413863) (lf 3539285)) (node (lf 828750302635278484) (lf 1044945627757707400) (lf 131407143362735) (lf 3359103)) (node (lf 126455515512999) (lf 123709085556881) (lf 138555311210682) (lf 138551887888456))) (node (node (lf 40134925950983) (lf 12550824083) (lf 16980353229) (lf 3326251)) (node (lf 10182981044251920580612) (lf 117111478853765) (lf 136904835915977) (lf 3473761)) (node (lf 990895282853150860) (lf 14027432133) (lf 141303419347121) (lf 131951059927056)) (node (lf 128104447385737) (lf 14295916691) (lf 1153060609606910140) (lf 136354475212896))) (node (node (lf 110511187370119) (lf 846777897163571364) (lf 141302345490593) (lf 3473729)) (node (lf 14295670933) (lf 56630687883271) (lf 62129722662989) (lf 3178861)) (node (lf 123705863905425) (lf 12322920481182758518798) (lf 2023603) (lf 109962437656616)) (node (lf 7315267629) (lf 120960574849172) (lf 3162371) (lf 7315267629)))) (node (node (node (lf 10000343173) (lf 16040452263) (lf 9224371956933029675162) (lf 3277077)) (node (lf 918828891648401540) (lf 8389107757) (lf 130307497435301) (lf 3244363)) (node (lf 18143619751945) (lf 44535120437257) (lf 1135037413527748780) (lf 3473785)) (node (lf 1026919682631073957) (lf 62127843385361) (lf 140754200477880) (lf 1867876))) (node (node (lf 4765048839) (lf 91882494582086001678942224) (lf 139103053766869) (lf 3309863)) (node (lf 12013723795) (lf 46734412161093) (lf 9076870068535266394278) (lf 3473751)) (node (lf 1270064576834265106) (lf 745549) (lf 1974385) (lf 3473791)) (node (lf 22542605918217) (lf 132506252353681) (lf 1711436586065690716) (lf 126458065109076))) (node (node (lf 40134925950981) (lf 29140480991253) (lf 123160269373646) (lf 3309875)) (node (lf 117108257235091) (lf 125908377182341) (lf 132506789388489) (lf 3375461)) (node (lf 1318945) (lf 15906480325) (lf 9445818464106941382832) (lf 1245208)) (node (lf 8560118009301034123400) (lf 1744981) (lf 25636585582) (lf 138553766936676))) (node (node (lf 92919001325701) (lf 846777897163456660) (lf 1153045214564941984) (lf 3178821)) (node (lf 47830433718291) (lf 118211393167559) (lf 68726792429645) (lf 3211631)) (node (lf 29139809902597) (lf 14966972615) (lf 1859795) (lf 125355600674856)) (node (lf 15906250925) (lf 1540278906820018198) (lf 3252619) (lf 15906250925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfea3f5c2ef07f5 0x11542ed47ed85ea 0x1b523f8c2950fdf 0x1fd631287f38e3a) (w 0x1fde079819304fd 0xff23fcc5a70bc5 0x15941f147fb8792 0x15942f147fd8b7e)) (q (w 0x200626d83348fff 0x200e03b80810019 0x1c14402c72d0dc1 0x184c35c8400900f) (w 0x202e09388098c42 0x99204fc361013d 0x1ce435c480d81a2 0x1caa408c68f101f))) (q (q (w 0x205636988138e5a 0x10b423488178b7e 0x160425f481989fe 0x148c2f0481b8aee) (w 0x142401582e2903b 0x16c42ea83ef07e2 0xa3c0a0481f87aa 0x1882410c15302ae)) (q (w 0x20961fe8823901e 0xac413c0e30019 0xfc2414c3ef07e2 0x20b62ea882b8af6) (w 0x1024205858b0625 0x20c639c8736905f 0x170c2f188338e52 0x103a41bc5a7106b)))) (q (q (q (w 0xbfc204c4090aea 0xb5c1f9440f88b6 0x1c1241dc0f91073 0x15142df883d9026) (w 0x21060818400907f 0x17922f3c5630bcd 0x1752421c6130e6e 0x122425748458ae2)) (q (w 0x1cdc39c8716908f 0x3c41f848498b26 0xac442186709097 0x183438d8594909b) (w 0x1ab2428c6d5109f 0x12ba429c6b90e72 0x1cb433945e78bce 0x215e39c86d090ab))) (q (q (w 0x216e23688598e6e 0x15ba42ec85307cd 0x178a388c6130e22 0x19c442fc6130e6e) (w 0x218e38e866490c3 0x2196378870b0d7d 0x1e5c433c4ef0b45 0x15a424b48698f4a)) (q (w 0x184c39b85de90d7 0x21a6434877490db 0x1b4c437c72d0d5d 0x21ce27384a090e3) (w 0xfec42bc8570d71 0x21de42186d090eb 0x1b6243cc3050985 0x21ee33c86d98db6))))) (q (q (q (q (w 0x2154331487d88da 0x2206182840c90ff 0x1ac2441c5a70bbd 0x19a413348858e3a) (w 0x177a443c6b50c1e 0x222e1fd88898aca 0x11ba446c60f0e81 0x1abc305888f8da6)) (q (w 0x224e42d85e29123 0x165244ac2d107dd 0xf9c357860b0e32 0x226633982ba912f) (w 0x219a44dc3070811 0x1ce4338489d8506 0x213e4278674913f 0x19c415c48a18572))) (q (q (w 0x9a2451c7370c26 0xac6158867510c6 0x9e2452c4e90b45 0xb441fb48a78aee) (w 0x22ae1dc84849153 0x1e62456c7390e05 0x125a457c78701e2 0x14242ee48b18ac6)) (q (w 0x195436786a29167 0x167a45ac1e70686 0x95413c48b78b12 0x22ee072800c9173) (w 0xdce1b983751115 0x195a1bac4ef0b41 0xfc232bc1e70c0e 0x15ac24b488b87a6)))) (q (q (q (w 0x22fe15585d8917b 0xae2460c2e907f5 0x148c2f248c390fa 0x231e22a83f0918b) (w 0x1104464c4530695 0x1e1c14087749197 0xcdc1ab8338919b 0x23463968662919f)) (q (w 0x115c469c50f0bb9 0x1ad436d866891ab 0x236644383e691af 0x236e372870b0d65) (w 0x1cda46ec49707ce 0x228c2f2489f913e 0x224644883ea91bf 0x1762470c6db0d69))) (q (q (w 0x13cc2ee48e388ee 0x19d438e871a91cb 0x23a6437871891cf 0x1baa44dc4591135) (w 0x16b42f148eb8e72 0x23be2b385e291db 0x32478c5b1083d 0x10842ec48f381b6)) (q (w 0x23de221834a91eb 0x79a47cc56d07cd 0x22b439b46558caa 0x23ee2f28549115b) (w 0x23f626d81b303bd 0x14f247fc44f117d 0xd7c2ac49018702 0x24161ae834a9207)))))) (q (q (q (q (q (w 0x12141bf8907882a 0x159c13349098906 0x198c486c5e31217 0x1cde309860b0e6e) (w 0x2072487c6710ce6 0x218c39749119146 0x244e465882890c7 0x170a48ac71d0e5d)) (q (w 0x22ea48bc26910c6 0x8e415848bb81f2 0xf4c48949198302 0xb4407a83f69237) (w 0xf5c1a5800d08a6 0x22a248ec91307aa 0xf541a588a988a6 0xcec1ac83f6923f))) (q (q (w 0xf5c1a5880305a2 0x15742f9492187aa 0xd2c21f89238a3e 0xfc416882d50652) (w 0x32194c92107e6 0xca4490c0ef01be 0x23ce07388f28653 0x1702492c5a70b85)) (q (w 0x241c1f849278b4e 0xf4c205892107e6 0x24a61428786920f 0x172c2c2492b8ebe) (w 0x4ac08583f104b2 0xad22e5c3d3120e 0x215439549078ce2 0x4f2496c2b510ab)))) (q (q (q (w 0x1c7433a492f81ce 0xd7c28e49318c8e 0x13418083289267 0x1292194c4bb096e) (w 0x16d42c2493585aa 0x244c07b891e926f 0x184c35c83fa9227 0x24e62b68264923f)) (q (w 0x1af249dc16708d1 0x24fe39e893d8e3a 0x59c15c494187f6 0x251638e86929287) (w 0x252619289478daa 0x1943a2494b88da 0x253e38a85fc929b 0x14724a8c0050ca6))) (q (q (w 0x254e25084a5040a 0x11b24aac71d0c8d 0x183436a895782ce 0x253c34f49598d26) (w 0x119a4a7c343000a 0x20542e14817902e 0x256e39485c0902b 0x1ab24aec7150d3d)) (q (w 0x1cb4348495f923e 0x144c25049618d5e 0x259628984a292c7 0x7bc12b85b30b09) (w 0x128c16e8191001a 0x7ba16ec5130942 0x23da4b3c2a5055a 0x60424b48f788ae))))) (q (q (q (q (w 0x25ae42c85e292d3 0x18124b6c1671125 0x155c49946058c0e 0x128c0f084a503fe) (w 0x124a2abc283032a 0x1b841f186078ad2 0x6d2370c60b0d5e 0x1b642334933809a)) (q (w 0x25c6369846892df 0x1b6c36049738c16 0x25de136828892eb 0x3445cc0e11171) (w 0x16942f149798fee 0x25f60c081c492f7 0x1af4306873d0ff1 0x6d235ec3c907f6))) (q (q (w 0x169c2df497f842e 0x260e2d885849303 0x16cc1a5851903dd 0x259c2ee85d90b62) (w 0x60424c451991ee 0x21d643a8468930b 0x261e3cf84f50f45 0x2626132887f0569)) (q (w 0x11a24c5c39b08dd 0x7fc2ac4815902a 0x26362ac851f0abe 0x73e10b81cf0369) (w 0xaec4c7c8550b81 0x1ae44204991853a 0x17024cac6131327 0xe6c44944fd89fa)))) (q (q (q (w 0x265e081880a9127 0x1b6c34b499982c6 0xc944cec64b1337 0x267e11c839b0392) (w 0x12dc4d0c5870b35 0x18ae308862a9347 0x11b24d2c0fb024d 0x161c2ce49a78742)) (q (w 0x26ae16083e29353 0x1e1a4d6c38b08dd 0x221439749af8506 0x170c2b283e49363) (w 0x1834307872f0d6a 0x12307c6650cd2 0xf92332c5ff0bfa 0x1cbc2b6860d0d62))) (q (q (w 0x1ac630785c304ca 0xf924d9c6230251 0xf924afc3c912be 0xe2c2ac49b58ada) (w 0x16dc20e80c2936f 0x9d40cd8585001a 0x267a061c1ed04da 0x1dfc3ed841d80ce)) (q (w 0x25ce4b9872a9373 0x15740cd835705c1 0x26ee2df84f30946 0x182c06186231349) (w 0x16fc1a5872b07b2 0x128425284f30a16 0x26ea061c5a70b72 0x1e5c03380c312e6))))))) (q (q (q (q (q (q (w 0x169c0da82890eea 0x30e0b6842b07be 0x30a4d2c02d0339 0x16e42f9858712fe) (w 0x19c19140c388c6 0x34414e86b092ff 0x157436a89ac8d63 0x16fc34984f30c1a)) (q (w 0xba403389730646 0x5b42d387750856 0xe2c279855c8c1b 0x1836306879692e7) (w 0x1e5a4d6c0fb0245 0x18344ddc79f0582 0x13406181b5042e 0xc1425c84bb096e))) (q (q (w 0x16e42f9875f0616 0x1ac44d789a308c6 0x30e3af842b0b4e 0x11bc306c7f30c8d) (w 0x1936308864c8c8f 0x169c21586b10f0d 0x1fdc12a800c8fe7 0x161c2d049bd84f2)) (q (w 0x6c40f749bf896e 0x30e06189be9383 0x19c4e1c39b0649 0x1846308866a938b) (w 0xb82335c95103cd 0x191c0e1495186be 0x1d5c11b839d0c8f 0x271e0b68067133e)))) (q (q (q (w 0x8e403083a10c8d 0x5b44e387b30e96 0x159c30782648c8f 0x183e358829d01a2) (w 0x79a358c39b0641 0x26c41f246538ca6 0x158c24949c78b7e 0x272e34f83429393)) (q (w 0xa8e15382a303dd 0x26f60d88283137a 0xf8c4e6c5650b85 0x273e30586af0e56) (w 0x1b5c384c70b0e11 0x274e237854b13a3 0xc824eac9470641 0x15f413e49d78582))) (q (q (w 0xe6c4eb49d9917e 0x2776100819c93b7 0x1a424bbc1cd12ed 0x278624c89df900a) (w 0x67e1388201033d 0x1e8a4f1c23912f9 0x27961748797083a 0x1e5c4f288930f05)) (q (w 0x12e42c385850b4a 0x17a40e6816d12ee 0x1d7c0d283051346 0x67c47b85da9127) (w 0xf6c006802d0942 0x12dc02688930af6 0x67e0e6830b0972 0x71c24c88050c89))))) (q (q (q (q (w 0x1e0c3ed80670582 0x27844eb48938f66 0x1e5c4dc839b0582 0xf641a585131126) (w 0x67c27985c90b0a 0x161c17481cd12ee 0xc2c18284b9034a 0x268c2f481790ebe)) (q (w 0x224e010808e833f 0x9e220ec41d0ee9 0x67c2d048f78402 0x99a0cfc4b70b0e) (w 0x17a428c497781a2 0x26e618581b10f46 0x1a524f0c5e90f45 0x279631386958e16))) (q (q (w 0x7ba060c0c104b1 0x145420f85850526 0x128c1a585cd0b92 0x279409442dd85ba) (w 0x275c4f2812293cf 0x1e1c3cf839b01a2 0x3ec16e816d0f2e 0xf9a16ec2e9105e)) (q (w 0x26ec4eb882f92c2 0xd2c06889650f3e 0xf643cb87870736 0x13417482dd078e) (w 0xc2c18284b9096e 0x251c23642dd8362 0x1e7c1cd816d13ae 0x258618282e90f2e)))) (q (q (q (w 0xd2c015841b02a9 0x173c2e682e1004e 0x258425184a512ca 0x12e44df828305ba) (w 0x67c185830507be 0x1d7c4dc8587096e 0x67e18581b10a32 0x107216ec09502ad)) (q (w 0x67c3af81a505d2 0x19c4f389c2833f 0x4a43fa846e8837 0x146628a84a2883b) (w 0x258625282bd07cd 0x67e182819f0f2d 0x12dc2c389e10b35 0x21bc311419f833e))) (q (q (w 0x26fe21483e29373 0x270e2fc85f70009 0x1e9a4bcc28312f1 0xf92061c0c3033e) (w 0x19220cfc60b0d5e 0x278631386498e16 0x2236360888d0bbd 0x11b42b383fb06da)) (q (w 0xb341a1818112ee 0x17e42ff867f0d3e 0x3fc00285f70bfa 0x48c1f3805300b6) (w 0x198435686d10252 0x5b406883c90c42 0xfea4f3c4230852 0x18444bb49e98792)))))) (q (q (q (q (q (w 0x1e6c17486bc93d7 0x1e6a4f6c0c30f4e 0x27be06882e912be 0x279c03683930685) (w 0x17e42ff86150d3e 0xc7c00285f70bfa 0x11b407f8105002a 0x1b44091812907ce)) (q (w 0x1ae430986210d5a 0x5b417483c907f6 0x27bc211842901a2 0x17de38e86248727) (w 0xe4c3cd45f98cea 0x1dd411c82b88727 0x1ae430986710f46 0xaac4bc816d1082))) (q (q (w 0xe4c3c3804d05d2 0x1d7c06189ed0bd2 0x161c2cd80c30f36 0x11542ee40c3896e) (w 0x11b44ca86d08727 0x30c3cc45fd8736 0xf1c22a88288bff 0x1b4430986b907f6)) (q (w 0x11b2312c39b08da 0x247234fc39b13aa 0x1e6a420c04d0602 0x13422a882907a6) (w 0x1e5c31287a29053 0xba4420882902da 0x268c2ff85e9009a 0x17f43d146258ebe)))) (q (q (q (w 0x17f6174879b0f2e 0x20a602683011225 0x210602688bb1379 0x18942db49138eea) (w 0x25e602683110692 0x166a4d1c2df0949 0x268c28f855d0be6 0x25e42c283d7001a)) (q (w 0x12dc2c3826b04e2 0x118c31284b90976 0xd1410b81ed03d2 0x134414831106f2) (w 0x344d1892284d7 0x118c13d827184aa 0xc441bc83451176 0x66c49149798b3a))) (q (q (w 0xf5c4dec00d1247 0xc441bc83450b0a 0x9ac4bc826f0b3a 0x118c0f482171052) (w 0x12dc25d84b90c4a 0x18942db8587009a 0x20a4188834903da 0xc2c48d426b809a)) (q (w 0x9ae026826b04df 0x32137c04d04dd 0x160c1eb827d005a 0x13445d83f107ee) (w 0x9544de45b784d6 0x246e2ce827904fe 0x2a2136c26d04e1 0x157432380ad0296))))) (q (q (q (q (w 0x6841eb83f3093e 0x5e44498923001a 0x246c2cd826d04fa 0x161c17485b70842) (w 0x12e425d84b7034a 0x189442088bb0ebe 0x8740f4891308c6 0xde41a2826b042e)) (q (w 0x134414826f0622 0x9ae03381268297 0x134420814b0369 0x4a2061c0c30f32) (w 0x88c4b9414b819a 0x1ca415d846d0b82 0x71a136c6710da2 0x9bc2ff42718302))) (q (q (w 0x1e5c15e86b084df 0xba41a2830112a6 0xc422dbc68f0a7e 0x1342db8647923a) (w 0x17fc31284b9096e 0x1e6c17489928b6f 0x191e02686469053 0x1d2411180510159)) (q (w 0x57c0b5854b064a 0xc043cb85fd0736 0x261c323838306f2 0x184c34787030b6e) (w 0x1e9c2ff853f1052 0x9bc174875f0c4a 0xa744ca826c82d7 0x1e6c0b587a302da)))) (q (q (q (w 0xba413787a70b4e 0x18943af84bb096e 0x9be2b385c282d7 0x182c331872b04ca) (w 0x100442b846c8b6f 0x17fe4f281268bfb 0x21d2305c2df07ed 0x1e1a309c425079e)) (q (w 0x992061c0c302d6 0x24ac2d0416b8ace 0x30c08b84b70b0e 0x2b60b880ac8c4b) (w 0x1262323c68f13ad 0x1282331c6db0dce 0x144c4b2872b934a 0x67417084a49053))) (q (q (w 0x16c42c282590012 0xd2a420c8290696 0x20a4420885787b2 0x1a5c4ed87969053) (w 0x1e8c4f1864b0db6 0x17a417481a50f3e 0x7b42cd85cb1052 0xa1c02681b503d2)) (q (w 0x190a325c25b0b42 0x192c3cc46978e72 0x6d40f6859b0b96 0x96c2d08287009a) (w 0xc2c2d082870eea 0x30c25c84b70b0e 0xa1c2d044b98c4a 0x30c25b85870b97)))))))) (q (q (q (q (q (q (q (w 0x19405687488c97 0x1e8c3cb899f00a2 0x2b61c1837905d2 0x2b41c1c5e90abd) (w 0x192c0da8775042e 0x30c25d84b7034a 0x13425c831106f2 0x12e6182879a815b)) (q (w 0x1ae439c86711285 0x8e425c879913d2 0x17a417487750f46 0x118c0e781e90652) (w 0x1684143804d036a 0x2b425b85870b36 0x16fa056c7a70186 0x20c413640c389ea))) (q (q (w 0x17cc14e81670bc6 0x12dc2d385b908c6 0xaba056c0ad0976 0x22c09e426d851e) (w 0xabe11b82ba851f 0xf8a194c2850b41 0x24a42d044b98ffe 0x2b605686248977)) (q (w 0x151a061c7330185 0x166a312c5df115a 0x2b62c384b7015a 0xf8a25bc2bd07ed) (w 0xb04325c5c71362 0x210632681c49053 0x1b7a449c3d307e5 0x15ac24a48ad8e72)))) (q (q (q (w 0x4a248dc2671227 0x247603381c913c2 0x9da491c0670391 0x7fc2eb857d03fa) (w 0x25ce38e873c83ff 0x161c265848b0985 0x245648a86e292f3 0x101a4c9c45b080d)) (q (w 0x10324cac3d908b2 0x1a5c35c499f87b6 0x1fec42983e4937b 0x19c030874a93ab) (w 0x12d436d86f28e97 0x1cb437644b58d82 0x276e0bc827e8d83 0xc8a4f3c3810a75))) (q (q (w 0x14b445a49ed93be 0x204419149ef8a56 0x27c626b85a09023 0x151c4f9c71d0e0d) (w 0x1c0c2a449f58dde 0x13d44fa84b093ef 0x9ea4fac4890a46 0x27e6076813d0042)) (q (w 0x12ba4fdc8070a8d 0x12d41fd49fd8a46 0x158c25744b58a46 0x112c1d8848493ff) (w 0xfa44d885c49403 0x1b8e38e86e28b8b 0x175a501c8db0925 0x25cc3774a0589e6))))) (q (q (q (q (w 0x1bc638586f092e7 0x120a357c6c10d5d 0x1baa360c3ad08b6 0x20449746978d2e) (w 0x24be27a85c08dd7 0x69429082e9098d 0x198e33186b4940f 0x168235ac70b0dc9)) (q (w 0x9fa372c5870996 0x27cc349470b81d2 0xe7c193854b0d27 0x15f413c4a0980ca) (w 0xf9c21080c50bb2 0x281424c4a0b87c6 0x9fc13c81790afa 0x28364078716940b))) (q (q (w 0xf24507c58f07fa 0x284e22785d89423 0x125a50ac8490ff1 0x23a41f24a17857a) (w 0x28661e488e98b1e 0x1efa50dc5090bad 0x1ae250ec7c10a46 0xb041ff8497115a)) (q (w 0x130a35cc48905de 0x28342c748ad808a 0x287e07883f2941b 0x20f62df883d0a95) (w 0xc9a510c58104ed 0x160413d4a23873e 0x289e1ad8484944b 0x28a626f83b90abd)))) (q (q (q (w 0x20f2302c6050009 0x194193483d8b4e 0x2136291884c9457 0xce2516c4890961) (w 0x23dc13d4a2f8612 0x1c6e4f9871a91ef 0x27ce00480070229 0x276a518c82f0645)) (q (w 0x8dc3ab49db852a 0x11e409e4a338472 0x19ee33e867a946b 0x152a15bc743056e) (w 0x12242594a37873e 0xff251dc2ef1473 0x24fe2d385e3127e 0x2c0884a3d81f6))) (q (q (w 0x25cc2f241118226 0x1bbe38e86ee8227 0x12f238ec44707e1 0xf244ea4a3f8916) (w 0x18ce33e863293ab 0x1a02331c66307c5 0x2576166834312ba 0x129a451c8a30ff1)) (q (w 0x290e2ea8a418af2 0x68208ac2550229 0x27a522c0250406 0x16242cd409f804e) (w 0x30614980c0948f 0x2292149c5890b41 0x1e447e4a498bde 0x292e2c389f091fb)))))) (q (q (q (q (q (w 0x28220ffc2a903fd 0x180c0024a098476 0x17ee2fd80048c07 0x72002c6010009) (w 0x193c0f3401d8c12 0x79e32881e68c03 0x9420fdc65903f5 0x197c12846098cba)) (q (w 0x193e34d834284a3 0xd0a328c69d0685 0x1a8c1a146598d42 0xd0e35283428cbb) (w 0x15ba1bbc6a706ed 0x1ce4318456f8e26 0xdde39c83768c63 0x18a22b7c72d0add))) (q (q (w 0x19f40fd46298db6 0x197e392868483f7 0x193a300c7250c01 0x1c9c2fd464f8e4a) (w 0x79e39381e68bf7 0x18f2328c7270ca1 0x1c54340463d8e2a 0x1a0638a86888cfb)) (q (w 0x12304c7150c11 0x1c0432c40058e02 0x186e367861a8cb3 0x1a2a341c6cf0d05) (w 0x1b3c35446858d9e 0x1a2e36786ca8d13 0x1972301c6cf0c05 0x19bc31c465d8d9e)))) (q (q (q (w 0x18be337862e8c73 0x207a320c66f0c81 0x13942ab466f868e 0x1a6e0c0891a8aaf) (w 0x98a34ec84f0575 0x32350c181117a 0x1a961eb86a385ae 0x1a9e127824d0cd5)) (q (w 0x1aa6134826502fe 0xee426f82d50675 0x23dc01081a08d97 0x201435046cf84f6) (w 0x244c13146a191a2 0x1cbc30886e30db7 0x60427a85c10e6a 0x146c10385d88e03))) (q (q (w 0xfdc1af857b0e27 0x111c38ac82d07e2 0x65412a827a8e4b 0x164c47382b48e4f) (w 0x8f427a8a368e5b 0xee427683388e73 0xf441788664903f 0x2282427c3fd0802)) (q (w 0x1c4c2ea48bd847a 0x239e1d6847a8e27 0x152a489c3d70019 0x1ad424a471b8e36) (w 0x1c0413185630cce 0x11a248dc4f50302 0xaf41fa4a378842 0x1c042b3891a949b))))) (q (q (q (q (w 0x246e01482768e03 0x193c0c1867f0595 0xe6c1c884950926 0x158c2d4842b085a) (w 0x1c2449785c70a96 0x19cc33b88051026 0x293e11c84f50576 0x294613f8a4502ad)) (q (w 0x294e1e683cb129d 0xfaa52ac39b064d 0x72a4dcc1291372 0xe644e94a578c9a) (w 0x5e424b49d389ee 0xf8c062856904fe 0x81428d4a5987d6 0x21bc4028a5894b7))) (q (q (w 0x9dc1b18a5a94b3 0x15c42bb85d70bb2 0x21bc47c826494bb 0x6a433548f991a2) (w 0xe641a14a5f834e 0x16b42ef4a618722 0x146c2be85da94c7 0x291404c809b04fa)) (q (w 0x15ec2064a6582ae 0x17842d7865694cf 0x29a6476854314c2 0xa86300866d0541) (w 0x11b2336c62b0e1d 0x1bec2834a6b8dba 0x298423645078cba 0x23b442c84688df7)))) (q (q (q (w 0x3f40914a6d8846 0x192438f4a6f8192 0x29ce211846894e3 0xf9253ac42111c9) (w 0x1b4443788310ffe 0x176253bc4690da6 0x29cc37d4a798b66 0x29ee4bd85d88df7)) (q (w 0x20c436c816d146e 0x17d415c86710cf2 0x28de0b6853f08c6 0x27a4e9c42913a5) (w 0x55c1fa8a650412 0x15f422a80f70bb6 0x55c522827c813f 0x299253ec45501ee))) (q (q (w 0x29963a7845501ee 0x187a04fc09f14f9 0xf4c04f461f800a 0x193c3628434813f) (w 0x29fe01682e294fb 0x1154540c0f707e1 0x2252542c3d31507 0x1a4c1934a8788a2)) (q (w 0x27f624489fc9513 0x12460e584910a95 0xc9a51bc2ab146d 0x1bea545c0670582) (w 0x150c2ef85af0cae 0xe64237454388da 0x8cc11485428733 0x1c8436c87171062))))))) (q (q (q (q (q (q (w 0x16bc2f145438b2e 0x14c08081268df7 0x1e642a18a36951b 0x27c532454382c6) (w 0x8ec29f81bb02be 0x11b204fc543146e 0x20c4119822914d2 0x165c39086d90e2e)) (q (w 0x1e941558a37013e 0x261c2158980813f 0x124a2a1c7990f4e 0x169c4974a3789ea) (w 0x29a61e98a8094cb 0xfd41b0802705c5 0x11b2547c0f702ae 0x16ac2e14a918db2))) (q (q (w 0x2a5650a87a69527 0x160c1f8409f813e 0x2a660b682b8952f 0x260204fc09f0f49) (w 0x13d44c04a9b9026 0x2a7e10885e0953b 0x9fa550c2110bc9 0x58c2344aa3851a)) (q (w 0x165c39086d9154b 0x193c37b8504954f 0x101a555c1f71553 0x1412556c58b060a) (w 0x14bc2f04aaf83ee 0x2a4e14c8a928a5f 0x12ca30fc61f01b1 0x33c0944ab1807a)))) (q (q (q (w 0x1ad438f4ab380b6 0x12242ca8495156b 0x2ac601d8ab0956f 0x49c55cc62b0e45) (w 0x12242494abb8b2a 0x49c07e85fa957b 0xd5424c4abf951a 0xd545554ac186a2)) (q (w 0x194437f852e9557 0x2b0424a8ab70ac6 0x1c5c4188719100a 0x195c37e452f8b2e) (w 0xa5415a46ff955e 0x70409480c51546 0x19ec0dd811702f2 0x165c0b687230c56))) (q (q (w 0x2ade4768aaa955f 0x1254561c5630bc5 0x20c438c8805156e 0x179255bc5970e2e) (w 0x1c5c4188ab706da 0x27c2368aaf0b2e 0x165c39086d9154e 0xd542494aaf82da)) (q (w 0x2ade55c859686ab 0x2ac2562c3050979 0x13cc2ea4ac78912 0x11b41b685de9593) (w 0x364327861c9597 0x60c09381290166 0x16f415a40d98382 0x5b456580d90a5e))))) (q (q (q (q (w 0x1094216842b04b6 0x1b64391862b0cf6 0x1c5c4188a9f0e42 0x170206cc5970b4e) (w 0x2cc30f41c19392 0x187e24487108a5f 0xad24e4c88b0f31 0x3645574acd8532)) (q (w 0x27e3cf809f154e 0xae206cc5110341 0x16c0e54aa78cf6 0xf4c4404aaf8306) (w 0x27e04f88a0959f 0x27263cc80f71391 0x48a568c6290245 0x29c40e54ab7956e))) (q (q (w 0x27840e54a718b2e 0x58c04f49e18252 0x2b4e0bc8498813f 0x253a56ac5af0bc1) (w 0x2acc5398a8d14de 0x2a34537866a95af 0x18ac566866b9566 0x2b6611782250cf6)) (q (w 0x10ac56c86dd08d1 0x2a9e55386dc95b3 0x195256dc42b08d2 0x1e9256ec225045e) (w 0x251c193409f813e 0x19ec566494788da 0xae449881c8959b 0x2b8633d82b495bf)))) (q (q (q (w 0xad24a4c94908dd 0x1bec45a486190c2 0x2b961e583e295c7 0x176a2fcc5f90251) (w 0x16c41a54ae78b66 0x245648a849295d3 0x7ba556c3d31559 0x16cc26184bd043e)) (q (w 0x17742ec85110af2 0x2bb61a2845e95d7 0x134c577c3050671 0xea41d9834a95e3) (w 0x2b6656c8ada8767 0xfc41f9835d05c5 0x2bce00480e515b7 0x175a496c92d1249))) (q (q (w 0x2bcc0874af58b66 0xf4c20584070096 0x19c3cb4af78b12 0x2bee29984c495f3) (w 0x17a457ecad90f4d 0xbf44a2832295ff 0x2afc56b86870daa 0xe0a55fca8d1566)) (q (w 0x179415c85210446 0x18842fb88310cea 0xe2c25484d1157e 0xe0e4a38395071a) (w 0x2a345378ab30cc9 0xae45558468951b 0x201433a86d50926 0x272c54686230bee)))))) (q (q (q (q (q (w 0xe0c3d0848914da 0x251c3d3838d072a 0x1e644dd838395b2 0x1e7c29f811715ee) (w 0x2aae04f8af90f2e 0x205255fc2bd0645 0x3dc1f948158b4e 0x1c087840c95b3)) (q (w 0xd7422f82e306fe 0x2b6407b83f1082a 0x45c1e98af308c6 0x24141f94ad98b12) (w 0x14fc1c1490587e2 0x1e7c56c87991376 0x2be404f87971556 0x263e4c782b48707))) (q (q (w 0x2352555c2ab13b1 0x2b5a56cc5e90556 0x19d433c85f70db2 0x17de46f82b90a4e) (w 0x1e8c11c839b1185 0x11a21c1c3830f2e 0x1fd423648c38856 0x10ac3d34ad78252)) (q (w 0x296414a89ce95ef 0xe0e0b18382939f 0x147a52cc2ff0695 0x2942ae827d040a) (w 0x29140a840a5829a 0x914055415184fa 0x2940a882a3029e 0x1cc0068255017a)))) (q (q (q (w 0xce422f8385070e 0x114c52c8407081a 0xf7c4e480f70882 0x118c1de83d31076) (w 0x1ce3a485890376 0x17a40398afd0f31 0x1ce04f83830b32 0x2961ef88cb1391)) (q (w 0xf4c055ca830be5 0x274c2fb414f88c6 0x1e643cf87a30472 0x1ce039814f02a3) (w 0x20ea122c9d108d5 0x215415d43bd87a6 0x233c17383368bef 0x12f410f81b49077))) (q (q (w 0x21c41f549d38986 0xce4020808c95f3 0x29417f83a9081a 0x16240dd8117029e) (w 0x542046c3bd07a6 0xe0c046879915fe 0x1cc051809f0b32 0xce446783c480e7)) (q (w 0x28e1bd8338811b 0x8c198408d811a 0xb9c19840a58672 0xf1607283f2829f) (w 0x168427484630155 0x27c03983d30b12 0x21c41f240ab8706 0x246c13c4afd88d2))))) (q (q (q (q (w 0x13a405581509237 0x27c2c480730b42 0xf7c16540738706 0x124c2a185bf06a2) (w 0x19344028813155e 0x195438787050d06 0xa7c14c8547034e 0x12244c385a713ea)) (q (w 0x1e9c52782390a46 0x2ae3cf87a30f42 0x2aa2a1c5a71221 0x166c26b84e9062e) (w 0xe0c04f858900e6 0x2ac54281508157 0xe0c039859b09d2 0x151a039c09f0b12))) (q (q (w 0x1c2424a8a2d037a 0x1cf439f88050dde 0x12242d385df0e76 0x3204fc4f50a46) (w 0x21642ef40ab87b6 0x58c039415188d2 0x6f604d815680e7 0xe0e07b82a304f1)) (q (w 0x9f2039c0730f35 0x1fe2387ca450b06 0x36413b485990b2 0x15c42bb85d71236) (w 0x24461be853a81b3 0xb8a115c22b0571 0xfc17c491b86be 0x1b9c47083e293eb)))) (q (q (q (w 0xdb41b584ae948b 0x1702542c46d149f 0x1b643904aff853a 0x2c0e16a81a09603) (w 0x20fa582c0e904f1 0x1cea41fc5230b4e 0x169c3124b078ade 0x17ac2cf4b098a46)) (q (w 0x2c36043813c9617 0x4f2587c37f0629 0x238a588c08101da 0x17b42ea48e388e6) (w 0x2c5622383f69627 0x151258bc5090ba9 0x1c242a44b198e12 0x1b8c30383e89637))) (q (q (w 0x1ce258ec72f110a 0x171239cc39f1512 0x22b22e2c5630ad2 0xbbc4a548ad8086) (w 0x2c7e40783fc9513 0x15941fe4b218da2 0x13d448a85c69647 0x2c8423445c7853a)) (q (w 0x2c862798492922b 0x39c592c07b0279 0x2ca62f4859e964f 0xc4a595c4e30b41) (w 0xf6c206840b06fe 0xbb42574b2d8b12 0x20c446242ed8a4a 0x1522597c6d10a4b))))))))) (q (q (q (q (q (q (q (q (w 0xb044484245848a 0x2cbe597846e9663 0x2972599c10d0275 0x12740d040d981b2) (w 0x10409e4a5d805a 0xb5c5814b35826e 0x270c33f82cc9607 0x2ce647b81a0966f)) (q (w 0x16bc45a4b3b84f6 0x17942f183710a52 0x2cf6407883107f6 0x2c062c78b0108cd) (w 0x32331c2c10cc5 0x2b425f4b3f81ce 0x214c4d540ad897a 0x122c2514b418fd6))) (q (q (w 0x2d1626e859c9687 0x2d1e265848b0941 0x10325a4c4e90be5 0x3840064b4b87a6) (w 0x2c0e58183f681c3 0x2c7a5a2c5e91689 0x11b44b686d10aca 0x25ae4b58468963f)) (q (w 0x161c265848b0159 0x2d3e29385de969b 0x2d4607f81050c09 0x213e4e58343109e) (w 0x149c175837306ed 0x12ba1b9c831101e 0x2196200837790ca 0x2d1258cc4f31631)))) (q (q (q (w 0x28da5a9c509108a 0xc141984a378912 0x2d5e15e83ee96ab 0x23725acc3d307dd) (w 0xfba5adc4890582 0x18c5114b5d85aa 0x2d7e0818a109447 0x17725b0c68f0649)) (q (w 0xee42b04b63888e 0x2d9e50183e696cb 0x3825b4c4890929 0x21242f040e181e6) (w 0x2b443344b6b8b4e 0x2db614e870095a3 0x2dbe1f7802b07e1 0x9925b8c17308fd))) (q (q (w 0xee423d4b7391ae 0x3d416b83f696eb 0x164455a849296ef 0x17b41df8480956b) (w 0xa040ca827e8903 0x27604e882096f3 0x8dc5bdc1651141 0x247e48f868e96fb)) (q (w 0x6725bfc58b0819 0x22c09c4b81840a 0x22062c588809707 0xfca5c2c49f07e9) (w 0xc1419b4b8785aa 0x53e052814e9713 0x2e2e5b283b90a1e 0x1ba25c6c28706e9))))) (q (q (q (q (w 0x17ac47f48419082 0x2e461d78482971f 0x10325c9c6110dd1 0x102a5cac40b06fe) (w 0x57c0ab4b978b12 0x2e6e14282789733 0x2e76388866104c9 0xfca5cfc4d71341)) (q (w 0xae25d0c3f106ba 0x13442cd4ba3846e 0x132c4d04ba58b0e 0x2ea60b082b8974f) (w 0x102a5d5c44507ed 0x146a5d6c4070096 0xc342044baf86be 0x16241e98bac861b))) (q (q (w 0x10241bd88569763 0x162419c88cf081a 0x166a42bc0430092 0x128a467c5890bde) (w 0x201c2a24bb38a12 0x145c0ce4bb58926 0x2ede2b88b8e8a2f 0x2c542ba849b0b35)) (q (w 0x143c1714bb9905a 0xf4c5434bbb8a12 0x2efe07588c6977b 0xea419d4bc187a6) (w 0x17625e2c2e71787 0x289c2ee4bc78af6 0xec416983329793 0x2f362918b6a9797)))) (q (q (q (w 0xfda5e7c1610569 0x2f4e0788bd185aa 0xd2a5eac1730909 0xfc2207c40f1136) (w 0x142457a489b87ae 0x116c086830c95eb 0xc1c5e5840e861b 0x14725e5c077021a)) (q (w 0xf5c5c34bd78412 0x2f6e24584a497b3 0x4d2478c45911e1 0xf9a5eec0fb00a2) (w 0x15ec2ea4b7396e6 0x2f7e1ab835b07de 0x152227ec29f09f9 0x14725f0c23d073e))) (q (q (w 0x13642d04be3840e 0x2f9e11c854897cb 0x22025f4c5b90be5 0x215c2614beb87b6) (w 0x135c182858913a6 0x2fb642d85e490af 0x1b3a5f7c48b10ad 0x3ac44546cf8116)) (q (w 0x2fce15588b297e3 0x2fd62b0837d0ab5 0x156a5fbc2d50661 0xb545ac4bf98a6a) (w 0x2bb61a38aec97f7 0x102a5fec1a50391 0x86c29e4bff87b2 0x12945c084a09803)))))) (q (q (q (q (q (w 0xee419d4b818afe 0x301606f8bd89807 0x4da603c0770275 0x17b44594c0982e6) (w 0x124c2108ac89817 0x97e12f856e981b 0x1fe22b7c5e90b39 0x111c1f74c0f9062)) (q (w 0x304e078827a9823 0x3056011802b0271 0x15ba60bc85f0e2d 0x37413d4c1989a2) (w 0x1b3c09c4c1b832a 0x80e101819c8d9f 0x2aa60ec29d0569 0x162c204840b061e))) (q (q (w 0x307e10d853a8157 0x30860ca825304ed 0x156a4f4c2f513d1 0x17744b385330486) (w 0xbbc0df83229847 0x162c5674c259476 0x128410089a4959f 0x17542bc89a58946)) (q (w 0x309e2f485091166 0x12bc25982130355 0x10ac2d381509853 0x7bc4b38ae69857) (w 0x32c069860495cf 0x10ec1ec88f0985b 0xe9c1d8834a91e3 0x1a9e3538264985f)))) (q (q (q (w 0x4d244ac4451129 0x21243ff4c3182be 0x1ae2424ca0d07fa 0xbbc4cc46b98792) (w 0xe6c4a4499980ce 0x30ce1608496941b 0x2ae62c98ab90251 0xfd2424c1031091)) (q (w 0x13cc24a4a17942e 0x222644483fc986b 0x9ea61bc0610251 0xf4c5c34c398b06) (w 0x2b162458ac49877 0x22da089c1130961 0x169c40e4c3d850a 0x16842bb8c12987f))) (q (q (w 0x2bee0d88afa9883 0x310e25f83810621 0x1682622c35b0941 0x2392623c58709a2) (w 0x82428d48e5852a 0x10a41cc4c4986ca 0xa5422a85d88733 0x31362bd83f49897)) (q (w 0x4d225bc0c5096d 0xdec2424c4f8116 0x10d61a7843498a3 0x2b2c1b5856507f5) (w 0x315606288c698a7 0xb825f5c10b17d5 0xed42b04c57805a 0x112c5e44c598a1e))))) (q (q (q (q (w 0x316e1e9871c9793 0x2e5a1b2c36517ad 0x161c0564b9787a6 0x2f5e1ac8bde815b) (w 0x306a5a9c5e916a5 0xa146204bdf8502 0x2bee26a8afa9837 0x2cb2337c43f0cdd)) (q (w 0x5941154b2d8016 0x31060b388de8457 0x308a5c5c5ed1715 0x15cc2624c2389aa) (w 0x9545ef44c18982 0x2bce1eb8af2898b 0xdca5efc4dd184d 0xac41d4373871e))) (q (q (w 0x2e44cf4c27866e 0x108c2148342933f 0x25a6244896898bb 0x22fa5f9c44f17e5) (w 0x317e22a80f71056 0x1d2e3a5894d0ec1 0x55a4a6c25f07cd 0x31862ee8c499892)) (q (w 0x318e2ca88f90e31 0x9a2632c18904cd 0x108414a83e511ae 0x22fa46bc5d50bae) (w 0x15ba633c5b10886 0x1abc51d4c6989d6 0x1ad4612849698d7 0x1ab435988eb0d2a)))) (q (q (q (w 0x31b624483c91356 0x315a637c35f0bb9 0x12842518c7186ba 0xffa5a9c50916a6) (w 0x31ce17783d101fe 0x31d61338b93092d 0x208e09188230ff5 0x1276016849d05c5)) (q (w 0x122463bc2ef095d 0x144415485dc98f3 0x31f62278c6098f7 0x253a582c2811609) (w 0xfec07f8c7f85ea 0xbbc1ff4c818ff6 0x270c30e80d49907 0x32160f9818c81ab))) (q (q (w 0x4da592c0ed1649 0x304a643c10b01ba 0x11fa59cc0f11672 0x84c2a44c5198a2) (w 0x15945a74c89841a 0x3236402869a9917 0x15142a481f70a0d 0x324642d881c991f)) (q (w 0x1022649c29f0b85 0x22d264ac041008a 0x125c24a835309f2 0x162c1828994992f) (w 0x326e08183fc9933 0xaca346c68d05f5 0x203264ec7350cf6 0xebc1a5480d849a))))))) (q (q (q (q (q (q (w 0x5840934c9f876e 0xd3c2344ca18206 0x17a42cd4ca388da 0x16245944ca58b12) (w 0x16842c387a09653 0x23bc0b38988994f 0x56401c815a9953 0x10d40658c2d027e)) (q (w 0xd0c327862f0d8a 0x11a42368ca306da 0x19e436c86710c62 0x5662668ac48073) (w 0xad221ac63f0355 0x178c2d78ca90072 0x17940b387f911da 0x13bc04581e08073))) (q (q (w 0xe457087428d8b 0x5040aa4ac582ce 0x5060048029004a 0x2b8610281fd0ab9) (w 0x44e24485230225 0x1b430ac9c30c29 0x194c31e81aa80db 0x32ae1cd85489953)) (q (w 0x4ea656c42315f9 0xbac1904caf80ea 0xd746374cb1871a 0x32ce0c0826698df) (w 0x22d265ac6b512d1 0x81c0ab4cb789fe 0x27b42494cb98412 0x1c5c4188b4e93db)))) (q (q (q (w 0x32ee17583fa969f 0x32f60b081031045 0x162c0d9830f0985 0x35605980d4997f) (w 0x33061b1835b08f9 0xfda661c2bf129d 0x1772662c2d701de 0x303c38b4cc7889e)) (q (w 0x332e0c081ca9993 0x33364e5868105f5 0x333e09d80b90279 0x30fa668c5231955) (w 0x3440924cd39062 0x335e2c48b2a99ab 0x1c3266cc4211249 0x210424a496f92de))) (q (q (w 0x336e1608c6c9083 0x1a3266ec2ef0641 0x694491468d8c0a 0x338627a854699bf) (w 0x250a395c72b0945 0x5844504ce38cf6 0x3042673c22319cb 0xf4c5b74ce987a6)) (q (w 0x1ffc3f54ceb888e 0xaca676c80f1062 0x148c620487f90fe 0x9341278a5e99df) (w 0x33ce215860e99e3 0x1aa67ac2c112d1 0x109c2df406b8c2a 0x150463c46158b52))))) (q (q (q (q (w 0x5844cb4cf793ae 0x33e62bb8276932f 0x6e267dc0670395 0x98415d4cfd809a) (w 0x25f434b8a2c99ff 0x34062ba8bbe945b 0x1b442b188eb18ed 0x148c1cd846d1922)) (q (w 0x340e1648c809923 0xa745624d0587ce 0x3426301863e9a0f 0x5e41344d0b9852) (w 0x343e17789fc9a1b 0x1bbc3f5856918ed 0x3446441873d127a 0x2072689c39b08cd))) (q (q (w 0x34562d386f10e7e 0xc8268bc0d111f1 0x68268cc49313be 0x26c44d54d1b8282) (w 0x207268ec5bf1363 0x34544fe4d1f9282 0x15a43778c769a2b 0x148c40e8d1f0e7a)) (q (w 0x60413146ef85de 0xaec49881ca9a3f 0x30fc44f82b29263 0x348e16083e69a43) (w 0x14ba692c52b0bbd 0xb0447c452f8032 0xa745e74d2781a2 0xb042138ae49a53)))) (q (q (q (w 0x34ae25681c695cb 0x34b60be822f0395 0xe54193835108dd 0x34c656e82b89a5f) (w 0x1522631c0d118c5 0x19c1934d338a4e 0x34de1dd847c9a6b 0x177269cc2390565)) (q (w 0x8d41594d3b852a 0x30760b68c1c9a7b 0x196632c86c90865 0x27fc40e46c986a2) (w 0x34fe011813c93ff 0x182a6a0c3710685 0x158c258460b81ea 0x148c6a2c81d1a87))) (q (q (w 0xdb61b688b49a8f 0x152a6a4c0ef0271 0xb044354d4b83f2 0x19926a6c9ab10d7) (w 0x4140924d4f81a6 0x40c55b4d5180a6 0xbdc1ff4d5382c2 0x23fa6aacb510c0a)) (q (w 0xd541f148ff8bda 0x113c5554355858e 0x220a6abc5ed1557 0x32026acc3fb06e2) (w 0x10ca6adc80f0792 0x108c4e54d5d8682 0xfec651846906d6 0x17026afc3c908da)))))) (q (q (q (q (q (w 0x8340d64d618a02 0x31726b1c1c70396 0xfc0e34d6596a2 0x2fce2f68bf29acf) (w 0x6b22e0c5ab0b81 0x32140c681c903c6 0x148c647418d9ac6 0x323e25685e4990b)) (q (w 0x9426b4c2f51169 0x61413442518c06 0x104c6a04d6b8536 0x217a6a0c5e30bca) (w 0x35b62ca87170826 0x22aa6b0c29f1ac1 0xdc42f24d6f8bda 0xd4441886591ae3))) (q (q (w 0x165438b880f07f6 0x187c17d4d738792 0x272c3028681016e 0x220c2d383710686) (w 0x35b46b9803d1062 0x203c1fd83e506a2 0xb041648a110e2e 0x165438c886f07ce)) (q (w 0x12ac388461f8792 0xd042098a6305f6 0x1b1c21982fb9062 0x2dc33f867d0cbe) (w 0xf41a88b37059a 0x178a05bc80f07f6 0x18f40c642cd8826 0xd0632789cb0c6a)))) (q (q (q (w 0x10ce28484df0ac1 0xbac18d82ef0681 0xc6c177818c8683 0xd0c320863912ba) (w 0x6c6958ccc831b 0xdc40c682c3002a 0x2da0c6c4271106 0xd4442f84130682)) (q (w 0x284440783fb007a 0x165438b87230c9a 0xbec6b440b78792 0x18ec3298609035a) (w 0x8bc56e868503ce 0x72c0e3820d0df6 0xc16180150036 0x20c4391864d016e))) (q (q (w 0x203c1fd803d06a2 0x28441e485950e2e 0x20c4391864d031a 0x203c1fd803d06a2) (w 0x28441e485950e2e 0xb0c175894e816f 0xf9405b83e6831b 0xf242ca871910de)) (q (w 0x18146a040b78c3e 0x8946b888b485f7 0x19ec4a1822f0df6 0x203c1fd83510846) (w 0x1c8c38b88310792 0xf941f380b70b2a 0xf242ca871910de 0x27642798ad2816f))))) (q (q (q (q (w 0x5c0e5431b8bba 0x323c6b143418022 0x89411786530c7a 0x4400b8341038e) (w 0x2d7c37d80d5007a 0x20c4391864d016e 0x1c5c40783fb007a 0x2de50883c90b2a)) (q (w 0x104e1b583710a89 0x9a2113c2270ca5 0x2432255c17b0536 0x84c32946098036) (w 0x1794130829b038a 0x19943018add0566 0xbea30fc0d30196 0xbee1f383510c12))) (q (q (w 0x178c1b885ad0685 0x18e641886098bca 0x21bc1f283e706a2 0xfec01e86050e32) (w 0xf242ca8717101e 0xdc432c463d9422 0xdc62f185e50b5a 0x18f650881070c79)) (q (w 0xf9431e800305f5 0x1c6443787230c22 0xf2440783fb007a 0x165438b88311422) (w 0xc37d861e8007 0x1c8c326867b016e 0x203c1fd803d1062 0x28441e485950e2e)))) (q (q (q (w 0x9a40fc85048007 0x1d7a05bc1810d36 0xdac23642fb96be 0x187e0b988aa8a0b) (w 0x8a611982290ca5 0x18f621784271395 0x1f42113c231044d 0x113c3d64231889e)) (q (w 0x19f6227879c8cbf 0x89c106806b038d 0x3572113c6650ca6 0x89c0e2433d867a) (w 0xd4459b422794be 0x290a33fc3e507ce 0x142445982951a1a 0xafc178818c8d03))) (q (q (w 0x1b1e227861e831b 0x4241ff80371acd 0x80e0128202921b 0xc8a12ec25d0e21) (w 0x12824a7c2f100ae 0x17b43d1495d8af2 0x13242504a438f3a 0x2cde008832695a7)) (q (w 0x2b4a5afc5150339 0xd3c59b4ad38916 0x323e11c854a966f 0x94431f81e50355) (w 0x211c25882f70c06 0x122447587110912 0x79606888e88357 0x300a128c8531905)))))))) (q (q (q (q (q (q (q (w 0x128a388c08b09da 0x214e27081910a1a 0x23a63c380d10ebd 0xffa686cab11851) (w 0x13e42a543ff806e 0x133c5ed4d2b846a 0xa5c14d865497b7 0xa3e0b9828e9a83)) (q (w 0x1e4a6aec489092d 0x1da26b3c76d01a2 0x2d923c7c78f01a2 0x13d424c4d6989da) (w 0x2f6e0ca8bda9adb 0x35c6121824703dd 0x24ea6b9c4891851 0x24ee2cb87210db2))) (q (q (w 0x357a6bac15f026d 0x2cc069866502ce 0x357e1e483fb007a 0x1fc3a984c50019) (w 0x157a042c075010a 0x19fa3a9c3b909da 0x59415a401b8036 0x1dd233fc22b1a82)) (q (w 0xdac1a14d778006 0x11b45398ca316a2 0x326bcc119019e 0xb0c6614d7b8172) (w 0xc9e1a783269987 0xf8c06a8b3706e1 0x21bc2f185ad1986 0x1c844cd88310e32)))) (q (q (q (w 0x2cc50a83fb007a 0x203c1e48cbb1422 0x2ce08b858f0e2e 0xe742f188b10109) (w 0x57c0088017128e 0x4dc06a83e10272 0x1c6440280b31276 0xfec01e80fb1062)) (q (w 0x35dc14081171422 0x163c38b880f0792 0x2163fc8370802f 0xc640428d7508d9) (w 0x5c50c83e706a2 0x1b64418871910de 0x203c1e483fb0e42 0x284407d858f0e2e))) (q (q (w 0x5e0748d770502 0x35dc1408b830f2d 0x3a4508801701f6 0xd0c0678b50802f) (w 0x21243af4085884e 0x12241aa4017802e 0x1962059c80510de 0x35617a881d0b5a)) (q (w 0x225a00bc0170f0d 0x2a7c159428191d2 0x2cde2948546912f 0x32c06986650c79) (w 0xfea5c1c3e707c6 0xc9a408c2ef1022 0x1e5c33f860900d2 0x18140b98617189e))))) (q (q (q (q (w 0x34c01e85fb0c06 0xf9c1fd80c50196 0x21bc40788311336 0x1c5c39080fb0cf6) (w 0x163c50887230e32 0x45c00b80030792 0x1b646af83e680d3 0x1c5c390886f101e)) (q (w 0x1e742c78a110e32 0xa0400b83c900d2 0x1a600b825b0792 0xfec418835106e1) (w 0xf242c78717101e 0xc6439086d912ae 0x163c38b880f07f6 0x27bc2f242818792))) (q (q (w 0xc9c14d8038864f 0xe617a83510cb2 0xe4666836b12ad 0xdc6657800c8073) (w 0xa0650a828100d1 0xcdc26d80d50f41 0x203c41883fb05d2 0x1c443d1858f0e2e)) (q (w 0xaf450a83c908c6 0x1e5c045806906a2 0x1bec01c40d58502 0xfec01e842306a2) (w 0x1c8440788310db2 0x1e742c78a110e2e 0x5c1e4828101aa 0xe617d8069142a)))) (q (q (q (w 0x20c41f182bf0c11 0x203c1fd803d185a 0x313a034c3c907ca 0x24ec3ce40d582e6) (w 0x21bc034879701aa 0x1c6438b80fb018a 0x1d7c2c78a111432 0xf2400b803903ca)) (q (w 0xa3a001c0030eea 0x310c261401781d2 0x279c25f403989b2 0x3564e8854880d3) (w 0x180a0f2c3c91479 0x35e41fd4281820a 0xf244ba86d90ff6 0xbee081893e851f))) (q (q (w 0xd4616080630e71 0x284a30bccc307cd 0x1abc4fe467f8bd6 0x1c4626c89a88d5f) (w 0x1e9239cc1910a31 0x14cc25f493b8006 0x28460b3891493a3 0x17b4509c3bf0909)) (q (w 0x28f603a800c9433 0x9461e482511355 0x2d861b982eb16c1 0x310e28484e10945) (w 0x7ba385c2ab0e15 0x14640f74c4f8a2a 0x85c1558c211442 0x170a28cc1dd03c2)))))) (q (q (q (q (q (w 0x2cd408a45c39362 0x3a40b98c0904f6 0x329a4d8c3f9022b 0x4f407d81d70d72) (w 0x5e40b980e91812 0x168a4d8c7971362 0x32be2758c218bde 0x32da4d8c9b11275)) (q (w 0x82c2d485ab0a02 0xa5415185c31052 0x125a280c0e904fe 0x1cec28081791586) (w 0x1ad44e786911962 0x10ac1e489ab0d66 0x1e9c3cb89bb0f3a 0x28f2280c9b1091e))) (q (q (w 0x94c58245ab80fe 0x192a2e1c2a303de 0x128c21582bd09e6 0x289414a879d094a) (w 0x13940ca8b79022a 0x3a41e483f90f3e 0x9fa08ac5011276 0x77410b80e90546)) (q (w 0x65426285ab03c2 0x140408a87df09ca 0xb9c19d41159276 0xc541a28bc48a03) (w 0x90c41d81df009a 0x9ec2f982a30326 0x22c00b80e9160a 0x85c67e8c26802f)))) (q (q (q (w 0x13bc36281dd04f6 0x2e342c385770116 0xd141bc85008c97 0x155c00b45019076) (w 0x15cc2bb85870b46 0x4542778b8d0116 0x5e49d83f907be 0x1e8c17786af07cd)) (q (w 0xf243cb87a11376 0xd6c230847a822b 0x1c4c2ea8345068e 0x125c4ef89d68aaf) (w 0x77a357c48905de 0x12fc01c821b00ea 0x170c58281b10b02 0x1abc3d084d90556))) (q (q (w 0x26ec3ce87a30736 0x31a458583f90f2e 0x281446d8a0a8073 0x1606522849683bf) (w 0x1c2c0bc818f0071 0x34aa01cc93b002e 0x1b7c4028b3d0e0a 0x1abe4388d128b87)) (q (w 0xaac45346c59356 0x3a400b80390fbf 0x1f7e07487de8073 0x146201cc0390f3d) (w 0x13142d58519832a 0x5c49d803909ca 0x12c07486ce8073 0x64c41d8501062a))))) (q (q (q (q (w 0x292c2bb85190c96 0xe42778b8d0116 0x24ec1fc83df002e 0x1e8468a87a2802f) (w 0x148c68840398f4e 0x1e9c3cb87a30f42 0x168427584d9098b 0x26da325c93b0a03)) (q (w 0xbbc63c83210a42 0x203c3f58ca68d9f 0xf2416083e70d5a 0x1e7c26284eb0f2e) (w 0x15dc2c3827b018a 0x356a262c93b0c96 0x33c36f842f084e 0x2d6c24b8581020a))) (q (q (w 0x1d7c3d084890d72 0x161c0bc82c10792 0x131449d85010f4e 0x13163cf8797002e) (w 0x77a280cbb718d1 0x160606281df8556 0x1acc475869519ed 0x16045b383e70d5a)) (q (w 0x122417785010f46 0xf242f587110f42 0x17a42d145018582 0x1364653458189d6) (w 0x47c08a464b8f42 0x192c2548c911022 0x14043ce85810f46 0x45616083c90ebe)))) (q (q (q (w 0x24ea280c58717c9 0x1e5c2628017022a 0xac4a841158f3e 0x9ec262c4a50946) (w 0x6542d085730aee 0x24ec1ef811509ca 0x5e436f8b68822b 0x324067827b0356)) (q (w 0x320d5c3c9018a 0x199403c80830162 0x18f415e82c9066e 0xbd40d589c716ce) (w 0x169c29182e905ee 0x1e8c4c380390912 0x1e840dd87a70f3e 0xf2400b84ef0ebe))) (q (q (w 0xdd42bb88670bd6 0x24ec08a8a4b1492 0x2c65838ad48073 0x24441a282e71001) (w 0xc24260821b183e 0x6ae03c81b311fa 0x230a2c0c0170ebd 0x1e9c3ce816d10b2)) (q (w 0x94c0c781ee8c7b 0x63e151827904fe 0xa8e2c080390c79 0x192e1c882f50bf9) (w 0x180c3d084351a8d 0x31a401881ab0f46 0x63c453800d0416 0xf7c15587f71172))))))) (q (q (q (q (q (q (w 0x1bcc06284ef0376 0x33c3ce828f0e82 0x31a40d5418f8192 0x30a20d5c4ef0b0e) (w 0x317419a864105d2 0x11b454282bd0716 0x21bc37886d107ce 0x10d635d86bf101e)) (q (w 0x1ab40c38b3d1551 0xb241f388dd16ce 0x10a421a89e91902 0x12240b683c9195a) (w 0x6ac3d08afd030f 0x22e4006803100f2 0xf7c3cf82ab0fee 0x16e427781bb0792))) (q (q (w 0xa8c0c7879d02da 0x24ec08a80390b02 0x128c1698be28073 0x15cc67c84a5031f) (w 0x65427783751492 0x5c3af863d0357 0x5e01c893b022a 0x1c9a151c5eb10cd)) (q (w 0x1e4041800d01c2 0x13bc01c80170a32 0xd2a00bc93b022a 0x45621e8039889a) (w 0x30a21aca0307c5 0xf8c21a88e10ac6 0x5c3c340c389ea 0x14662b18c96802f)))) (q (q (q (w 0x16061b9868f1961 0x3231ecc0d07c5 0xa0c3d246f3999e 0x5e3c38003002e) (w 0x10d2393c2e112a5 0xb0424486cf09e6 0x1acc34a86ad11d6 0x305221ac3c91356)) (q (w 0x3a40ef46cf93e6 0x7bc4e089d083bf 0x10ec225834a9003 0x1aec437894c9053) (w 0xb041e48c830d72 0x1cec3fc46b98912 0x62444b86a69077 0x1adc30882691ad6))) (q (q (w 0xf9c47c86730e76 0x236e1168b369187 0xc5247ecc0f0e51 0x253619b833b06f2) (w 0xf9c46e825d0d59 0x219617a886484bb 0xdc24a8c3c905f5 0x30240b980db01ce)) (q (w 0xbec3af4371850e 0x24ec0f283c906e2 0x15cc25242fb8f4e 0x26c6683801686e3) (w 0x1faa4dbc3c91681 0x273e1e482c110ba 0x1884437880f1a09 0x61c02881290c46))))) (q (q (q (q (w 0xf2465681bb0852 0x5c0688823020a 0x1af20c3cafd02da 0xbec3ce49df85de) (w 0x6e610b81b885f7 0x85e3d389b105f5 0x22d217dc5271169 0x16824d8c42f084e)) (q (w 0xb0406149e989ca 0x280e293868c8187 0x169c4418541138d 0x1b4c233842b0792) (w 0xf94356886f1062 0xdda2a0c42b0792 0x1bbc17787eb0ac6 0x1b4c55243778a46))) (q (q (w 0x2e0a4e3c3e510de 0x24f41fd82eb031a 0x1cec39e842710de 0x1fe441b81070212) (w 0x21c4233418d927e 0xed4242487187ca 0x28161438cae927f 0x219a505c1610245)) (q (w 0x29163af8a3d850e 0x5c06883c9030d 0x61445a418782da 0x2c1651e87969587) (w 0x1e5a583ca3d0f5d 0x2c1c3b44a45948a 0x2c1c27285a2960f 0x2d0617b8c7e960f)))) (q (q (q (w 0x17941b7821515c5 0x25d4319874102ba 0x28443fd834f0d86 0x59c53683c9163e) (w 0x5bc11e82b886df 0x99c14d818a9423 0x21f45084b6784ca 0x230a43ec3a102de)) (q (w 0x9762b5856704ba 0x188c35d83ff0249 0x1b241f243ff820a 0xb246b2456787ce) (w 0x1b261e483e707ca 0x1b4c6328d6508d1 0x1b2435b886f0c22 0xdba461c16d01a2))) (q (q (w 0x56a1b7cac50536 0x18c609f86710c62 0x2fe2426c23d1099 0xa9615289671ae2) (w 0xa9457a8d7117e9 0x32f2152c4e10a12 0x1a546584a1181a2 0xf9c12e86b31186)) (q (w 0x208c08283c90582 0x9a212ec0d102da 0x234443788f90036 0xb4c4ae85d48037) (w 0x108457e48c38a26 0x25762f5879c91f3 0x269a57ac2171276 0xdbc57a49a782de)))))) (q (q (q (q (q (w 0x27bc2f34b79802e 0x29cc37d8ca30536 0x1b443a08167158a 0x1afc40789750de2) (w 0x14a41168c408bcf 0xa6c14b86030caa 0x1e8c5c1cac50212 0x2bd410b893b0bd2)) (q (w 0x2de400b80d30196 0xb2428388da976f 0x29841c886050cae 0x1b4438183e708da) (w 0xa5c2148b3d0d5a 0x41c6568a770536 0xf240b38ac50212 0x2bd410b85b9002e))) (q (q (w 0x8f406a89a694c3 0x29843d149a78742 0x2edc10b893b0bd2 0xdcc30b4a6196f2) (w 0x11b436986d110de 0x185e1e48cad0736 0x28163af8a050f45 0x259c5754af58f3a)) (q (w 0xe5c32c4aeb95f6 0x1ab4347832107c6 0x2bd657a893a95f7 0x1e825bcc01701a2) (w 0x23a45dbc2870e22 0x24ec12d83c906ee 0x2f165bc801714c2 0x197c24785710aad)))) (q (q (q (w 0x28f4583859f0f5a 0x14fc5e2875f050e 0x85c49d83f916f2 0x197e00b80d114c2) (w 0x1e8417785e70fd5 0x24ec14387110792 0x1d7c32f801714c2 0x24ea2f3c01701a2)) (q (w 0x1d7c2f38a61160a 0xb9a2f3c01701a2 0x7540ec8c4318b2 0xee440f80a50662) (w 0x179c65e8af48cbf 0x1e7c2108b16947b 0x15c417789cf12be 0x13ac388859d0f42))) (q (q (w 0x5e446b459d8f46 0x15cc3cf85091886 0x1d7c2cd825d0ae2 0x1e8c275859d050e) (w 0x179c53080170792 0x97651e82171276 0x1b24565829502d5 0x21bc36887410bb2)) (q (w 0x203c4ba85b10c22 0xfec1a586c30d76 0x1e7c57582e90602 0x161c61185090a1e) (w 0xf2457e84211046 0x2ba458b416b89d6 0x61c3cf82a51186 0x13ac3cb816b0f42))))) (q (q (q (q (w 0x5b457e84210b72 0x24ec530825d148a 0x5c2f38a3d042e 0x1d7a0b5c7a30792) (w 0xf241bb8cbd176e 0x5ac2f38a611276 0x29142f38cbc82d7 0x5ae49d8a6102d6)) (q (w 0x169443788050c79 0xf2464186b90d76 0x282a0c3c4890582 0x259c2ec42178206) (w 0xa960bc896084bb 0x16760c082c111b1 0x72a2f3c88707c9 0x13cc4c2460d8c1a))) (q (q (w 0x18f621083e10bba 0x1e5a35cc4d70b35 0x221e3d08711973e 0x28aa461c03d1405) (w 0x1abc1f248d9873a 0x13743ec46af8792 0x13743d1496189a2 0x138c3cf49cf8f3e)) (q (w 0x298c5a04a038f2e 0x28f627185a29417 0x1e1a362c3c90d89 0x3a43c34a45914e) (w 0x2bae3848caa94c3 0x2bd64688805016d 0xb042ce856b11b9 0xeec3a4459d8302)))) (q (q (q (w 0x184435a869a960b 0x1a6a583c6b70d66 0x1774308880509e6 0xff421086c30d76) (w 0xf925a0c3c913aa 0x18441344b79960e 0x1fec14a86c3176f 0x1a6a5a0c1811682)) (q (w 0x166a5e2c26911ca 0x81468d4be589c6 0x2fd64ec85dd0b66 0x17625fcc5310981) (w 0x104c6664c0d8b62 0x14a429385188827 0x146637d85e50bc6 0x2d7e2508b5f0949))) (q (q (w 0x303e16c819b0949 0x1a6a024c0490985 0x21bc40283e514ea 0xee42194a7591a2) (w 0x2fe61808bf88867 0x12fa4b1c2d312c5 0xd2c0f789c10a6e 0x14de2b885b10b66)) (q (w 0x1e924d4c2891351 0x14cc0f74c15973e 0x14442bc85b3015a 0x308e28881ee983f) (w 0x1b2260acc150f2d 0x238436c83fb0a0a 0x208c3308669101e 0xf240c080d104d2)))))))))) (q (q (q (q (q (w 0xa54562450582da 0x250c10a86308d93 0x2b7432a862d1882 0x29b40848603000a) (w 0x59c1b7829b052e 0x1606580d3158a 0x85660a85e91275 0xf92316c0d1138d)) (q (w 0xf2437388e1000a 0x355437e80b68c63 0x1acc12786110d6a 0xb241f285e70d6e) (w 0x60424488dd058e 0x125205bc0d10792 0x6043d084890c62 0x176427984210f3e))) (q (q (w 0x166a318c5e90bae 0x18c62f486310ae2 0x1e7233fc67f0fa5 0x1bf6068875f0d8e) (w 0x1764279842116f2 0x176411885e90bae 0x13a4318859b0ae2 0x17a410a83c90f2e)) (q (w 0x2d4405986388463 0x21d436986d1019e 0xf242348afd122a 0x8c611887868167) (w 0x199c27986b516d1 0x18c60c0826911ae 0x18c22acc5350ab1 0x1e7c1e487a10dfa)))) (q (q (q (w 0x13a4364859b0ae2 0xa542f482150f2e 0x1bc454242318462 0x32044e586d10d7e) (w 0x18e61e486651ab6 0x18e40c182c911b9 0x2bf408280ff0852 0x12241e48823195a)) (q (w 0x1bf644f88ee8c73 0x340a118c2310f0d 0x32b408284290d76 0x208c3168a7511ba) (w 0x6041e480d102da 0x2aa45b4462d8912 0x179c33384230d6a 0xa5c113824f04ce))) (q (q (w 0x237416382c90536 0x2b14113c4890302 0x1aec3768ab10fda 0xf2453a8b410c8a) (w 0x18b631684890b72 0x210246bc53f000a 0x93c3018a5f15ba 0x9a42558977052e)) (q (w 0x13cc5b486e90c22 0x16e405b84210bba 0x243424488dd0592 0x29d432281810d76) (w 0x1b1c3b740b78792 0x1ed429f80b70d8f 0x34436340b78fae 0x235c3eb80b70d8f))))) (q (q (q (w 0x2b7451640b78f6a 0x3fc4f78a5f0c06 0x32b414d8297020a 0xb240b685051046) (w 0xf240c088dd058e 0x108c55445058912 0x21bc402869b07ca 0xf4113864511a2)) (q (w 0xb1c2dc83fb0fda 0x12241e4818111ba 0x93c4e142278536 0x1bc413386f71562) (w 0x1aec35f861115ea 0x1bde24481810d86 0x16e437b82271589 0x60446e82c70592))) (q (w 0x89e28284890792 0xa5c4f788651551 0x201413484ab0d36 0x1b0c35d84230c22) (w 0xb1c11387fb13aa 0x6042dc83c911ba 0x17b43eb80050912 0x2278a7e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8120885333),(2,3579060210200035532821),(11,92914571714612),(13,69288037731723697356571476103392280582),(14,124521868339641412000743429),(28,123709890969806),(36,74357498236005667501695111),(52,609139043437913678974176051366),(53,21761550277852453192908804),(54,21762140573662811898560516),(57,8412530502476195242009),(66,2535531483601038758157806876155925),(70,594281344819665938696702656648),(78,66498963782546636447826053),(79,563012082741321769),(81,8560293666731079549064),(82,1044949476249747589),(85,1040453574142902404),(86,9187550532977523703905),(88,4501501003825714520114),(89,255046177048816335315712344089),(91,23386847579162215607420480167669876299781705736233),(96,12081062043),(97,37783101282031965672456265),(106,1589832798251384880),(108,633901773785923822537653264552),(112,12147925126),(136,14362542231),(137,62129320009766),(138,15101305038),(160,8117549280517546090629),(165,10330415389651463372805),(167,70126110207823587592184006),(168,549499634189041696),(172,9076870067985376272585),(181,11342110805),(195,5192923287328272520189087588982806),(198,37782141979277040374218805),(199,5111761501465225093724939937620132),(207,1878051627853299732),(213,623997043881724875403685175465),(220,126455716831366),(222,8117490733720645304465),(224,114861087508179586625601596),(231,101716705206406),(239,5192923311811972143683494210060356),(242,83021517217877),(243,216057927548972),(253,130870204740245898366582796),(255,9445872477612233072813),(257,98967322140813),(266,76473450461666313763463240),(267,153937466564628),(275,2865990164977465290595979840708731027224698921),(276,1783487578738401321),(277,21475221521),(280,42041886283445288095158133836455936041),(290,34156213124709237045723168),(296,31133566511758590756855830),(302,1153060609606779054),(303,126035018141776923609833493),(309,10330505466592283009046),(310,1135011022027194523),(311,1711436584052031539),(312,10920927384338228887560),(320,14942254526617757040644),(327,15827743312241110491157),(329,136904768676024),(336,4575067281746565644332),(337,9335174021312796885161),(338,841869352861222881433045213204),(343,1441184868859117585),(344,2213848006016092078100),(347,210560503644192),(358,25636347995),(366,8117414157133011886213),(374,13208377720165357969481),(381,34156249986663389503799340),(390,1013428127551135879),(397,7221171720672784290419942993207364),(403,14093776392558840594476),(404,1121531562716209305),(414,1567320846489067599),(416,1333091880732368901),(417,224306412503116),(424,37783101282028116575985681),(426,107606942186589563183054925),(434,138554573168781),(438,33551012273072582468943916),(439,436896998315434006),(440,1112516666678870180),(441,1860048774350102601),(442,1121531560635859113),(443,508963388580839497),(449,959367887847833774),(457,1153060608667197628),(460,12987016787981436035104),(473,132505782591689),(478,968391031363379333),(482,959382182505652371),(511,15348082927575582801927),(516,122060220711062),(519,8302003219252859027591),(521,7464206541237453882706492878544902),(525,279803768023161506162335227924),(526,29319845686869884097691656),(537,77380587593330983593124016),(538,5192893615755261203664819746152521),(576,76473450434700800018350225),(584,7464659628802952667877398832029704),(590,1049450876786745509),(597,1387137825308483604),(602,4169428079254237134886),(603,120960573808661),(604,1720561980806963268),(605,1121531562715979828),(608,1071984270166769830),(610,70126147164364328548991125),(638,1711436586065731629),(640,136904701313193),(643,37480722248671019093557292),(651,71637304344289428509073540),(652,14094915815910627033124),(658,27716886631),(663,3099363781346339233798),(667,626473528533912943053329760425),(672,4612194978517433884692),(673,563012082740887584),(683,633901773896658352168423358678),(684,77380144848956864553672879),(691,841836706956646873289265365012),(695,9335174032860353724600),(704,4169401057656271609924),(718,30528513261097222461005844),(725,92919001399433),(731,15385147558008749203476),(736,1711436585125773371),(737,883923343930813304242212307020),(738,309517654471344368206515503124),(739,37783101282035264676986933),(741,1121531562716111001),(755,27808430166953311500271636),(763,209460992016416),(764,1445673074249859080),(765,216055242866692),(766,3579060207452397240342),(767,1481701871268839432),(768,213858904293420),(769,222652312633348),(770,224851335888900),(771,1603340847750471748),(772,224326008275015),(773,125908847075461),(774,1589797059492610056),(775,563000536660877337),(776,3547445),(777,4612122917624860950560),(778,1711436585126027349),(779,2292152471877532973570451325468678),(781,3318029),(783,9445818456959310438553),(786,549501284329029680),(788,3514649),(789,3547417),(790,23386847497473012020911357322219318870992803405844),(791,3350811),(792,348491185633265131640499836321929690947604),(793,3547423),(796,2089338282383718942434189916708884),(798,59155838735741774290433435736448770069),(800,3350823),(803,15200572027033648439366),(804,3481897),(805,34155954870289456265691158),(806,3547433),(807,213861052039244),(808,216060075294796),(809,217707194990636),(810,222105241501740),(811,224854020571180),(812,4575224926977527496780),(814,222657145061452),(815,348491185451042871521867967460605647331497),(817,32644723786275777512284196),(818,218254266122244),(821,693272113813509267138646638617),(822,3023129),(823,9445872508950864896200),(829,3547457),(830,16980353120),(831,76473782584184913745723488),(832,6247616059698279057990599152410644),(833,3318085),(834,3318087),(836,3318097),(837,3318109),(838,30830486416546749686530052),(841,3023177),(842,3481929),(843,2941225),(845,107605761626495690282967060),(846,66524480405536),(847,4169401049959086194720),(848,15385039458423552778281),(849,959377234770149510),(850,959382732597141638),(851,762589200042650530362150666244),(852,762589200042650530363560067078),(855,34155733486842574017208340),(856,12101573072442572193860),(858,3481957),(860,1153058410315178185),(862,68725315903558),(864,9445818456958974943392),(866,34155881083315910743859273),(867,42540427928838137373659605012090101781),(868,12684369973),(869,8892362091552025682056),(871,963878634501906565),(876,3514721),(877,107605761626495690752827428),(880,15385071001765033975876),(881,3449189),(882,136904701681848),(885,905324690909896837),(887,549501283859095625),(888,3481959),(889,6789122479187261702276),(893,3129403),(894,2629683),(895,307042983687456031321362907180),(896,4612194980714644938793),(900,3481969),(901,1139511872942538905),(903,68916557090809215412502669),(904,140754200354888),(905,77380587633869427754893516),(906,77380587588826833874493588),(909,1697919189174059056),(910,1139534415078768788),(914,77380587588826834210037908),(915,5111761501465225093730987721425028),(917,71335183677961894102401192),(918,8120664096),(923,1878228097321697300),(924,9335097462319832473769),(933,900803498021822473),(937,77380144857960215047700649),(967,8412526029114077519893),(1007,1139546507760279705),(1013,1540287703248683081),(1015,1139548160517644476),(1016,1139548160517644349),(1017,810716658913681433),(1018,2892057),(1019,846777897163497605),(1020,3129469),(1021,188022327517206),(1022,114860497212369227316109380),(1023,3129427),(1024,609139345669368582630597296297),(1025,110511187443849),(1026,3416421),(1027,3023205),(1028,154487222747158),(1029,3210048738393241862152),(1030,11363577188362718978073),(1031,3383639),(1032,3800421137436625109000),(1033,3416445),(1034,563003285909766176),(1035,4612235516962065317968),(1036,4612235513113774497824),(1037,1071984270166614182),(1038,210014909112423),(1039,8892344063958369771656),(1040,8117549265121833009292),(1042,154487222845462),(1043,117107988676740),(1044,139103322218702),(1045,138003474981012),(1046,9445872506202152935572),(1047,1481731012152557588),(1048,3383679),(1049,3137917),(1050,68727664771132),(1051,8389361724),(1052,959382182840926341),(1053,3407997),(1054,4612194984565083340848),(1055,4612194984565821636688),(1057,3383406),(1058,1153060609405583580),(1059,1612349146651205702),(1060,8120885273),(1061,990909030104211609),(1062,508963386768490513),(1063,846778190912226228570169745412),(1064,2891897),(1065,1085493419445690537),(1066,3121473),(1067,9187519004480523280552),(1068,2891901),(1069,210562986934304),(1070,1544781406935744532),(1071,3383418),(1072,8187772960),(1073,3121461),(1075,1153058407294894249),(1076,1153022667730255912),(1077,13134536690778379984932),(1078,27716960366),(1079,3416405),(1080,3579082728200118861844),(1081,8707894651363880632489),(1082,3579082729299630407712),(1083,2891886),(1084,74357498236005668642955430),(1085,2892097),(1086,7584096273),(1087,20737130544),(1088,1040449725517078678),(1089,25636610158),(1090,3449173),(1091,140754199298120),(1092,1720563081526566934),(1093,120960709206164),(1094,23019339886),(1095,1873550777474744352),(1096,29319845709414273399390228),(1097,118211795779732),(1098,1013427028241260745),(1099,1720550987703746607),(1100,228702445502496),(1101,120960574455955),(1102,1153058407294869673),(1103,3137857),(1104,8120565792),(1105,8389001248),(1106,1153058409979388088),(1107,1112492474403037332),(1108,117111747322004),(1109,9445818456959310438560),(1110,9076843046387410083975),(1111,84122639433780),(1112,1603349094087557156),(1113,9445872508951536042172),(1114,3320765255823988736044),(1115,140754200223928),(1116,103366442524819),(1117,117110136283270),(1118,66528037044241),(1119,1153060609606779061),(1120,188029843726418),(1121,279808000333450337330925813764),(1122,25636511847),(1123,139102516822164),(1124,121510666346702),(1125,14832804046),(1126,101715093651496),(1127,1121528813937500375),(1128,3416373),(1129,9445872508950931939516),(1130,1153060609002676412),(1132,12101501001654058950673),(1133,202317723697199),(1134,30528992889958886600376340),(1135,7382368288),(1136,3514709),(1137,9335178524913900683425),(1138,1153060607592603709),(1139,9445818456959444811983),(1140,98966247743509),(1141,3383655),(1142,3129435),(1143,3129395),(1144,1139534415481462938),(1145,10268876934),(1146,1153060609606516829),(1147,828761849185280148),(1148,8153897776478224121876),(1149,62129789599792),(1150,3121277),(1151,1139548160853287093),(1152,131407076188334),(1153,77380144857964063808397509),(1154,981901830849675412),(1155,27649343520),(1156,9445746390018014355616),(1157,1387176308752285716),(1158,103374078441400680801665031),(1159,176475173322772),(1160,131957436063918),(1161,117112149426308),(1162,3579082729299630096406),(1163,37783433282875301464145940),(1164,34155880916661280966967316),(1165,1067478469435760772),(1166,22064667280066536146149396),(1167,180875501912134),(1168,117108257235078),(1169,10920801280799883444249),(1170,208915598639164),(1171,208915598770236),(1172,136901614051380),(1173,136901613223960),(1174,68725651243040),(1175,14020088513050473963580),(1176,2213825484169664528392),(1177,109413085282471),(1178,8560320698775009566884),(1179,9076816018191502762162),(1180,1387154318989631508),(1182,3449175),(1183,9445818456959310471328),(1184,210562315862086),(1185,21475631152),(1186,3449161),(1187,3579028678406580731912),(1188,29319845686892427106058248),(1189,3579028678406714949640),(1190,70126184003803232857030790),(1191,12101455965657785245703),(1192,68725315903513),(1193,76171182117838041390874820),(1194,3449129),(1195,23623114832),(1196,22079610960),(1197,1855551774141546556),(1198,141304224751712),(1199,414379000178720788),(1200,1121528814003601508),(1201,9335097462319832735945),(1202,9335097462319832735908),(1203,16980091054),(1204,13134545706772720951337),(1205,67076719607840),(1206,8188076112),(1207,202866405638224),(1208,228704928890912),(1209,3137895),(1210,3514711),(1211,11363577184513824161817),(1212,1121523316177813670),(1213,3129595),(1214,10920927384338698674214),(1215,12101392913613734617113),(1216,208915598770268),(1217,9335160511064878760114),(1218,13134568224770857803817),(1219,131956697178221),(1220,270245118056071188),(1221,12987016787981905764384),(1222,633901471333153050184327495884),(1223,563017030878855200),(1224,4612235516959112167456),(1225,9076811512392852299974),(1226,1108009218089869510),(1227,47833453633544),(1228,3800466176181677662233),(1229,3514697),(1230,2695465),(1231,1108003719121903763),(1232,140754200363239),(1233,8560320698775009263749),(1234,71335183677961894706446504),(1235,62129789739025),(1236,77380439978847093761835160),(1237,12544240884268099321929),(1238,1261090910939324436),(1239,136901614182452),(1240,37782363340203724858834988),(1241,1873515038850056200),(1242,1531274456545517588),(1243,3800484193329906098249),(1244,27808430103891370167140360),(1245,125357748035653),(1246,2810153),(1247,12544222866021097775172),(1248,1040433780048076967),(1249,213856219611140),(1250,99136086609449551411879961),(1252,120960708943956),(1253,217709342736460),(1254,1711436584052219964),(1255,136904834941028),(1256,74357830281905344559308966),(1257,74357498236005667501834374),(1259,12101519022650443767878),(1260,77380587498732848476881044),(1261,828761847171096613),(1262,851279296895164548),(1263,563006584109310025),(1264,14508622630536774728974344),(1265,10920981453922841731110),(1266,2695449),(1267,131957435981998),(1268,1121531562514907305),(1269,15975263202941212065817),(1270,32644723813290777401393160),(1271,4095641104608263618604),(1272,1121531562649264312),(1273,14362534021),(1274,12027664488512367419431),(1275,1855545176266244144),(1276,6789217068524942598277),(1277,1607847196761096240),(1278,1612350795918647366),(1279,14094924823110485860422),(1280,9445872500153832251552),(1281,136904834842696),(1282,1121520013615693848),(1283,9076838540031285583911),(1284,4169450589554852831249),(1285,945819439274491066463190925316),(1286,34155733486834876428845064),(1287,66526292623382),(1288,47834460495897),(1289,9445818456959310102673),(1290,1024121),(1291,881479806750528373025441333284),(1292,9335137992517052792977),(1293,9445872513900143747260),(1294,1080990368634101844),(1295,959382182505652377),(1296,1022420481855627428),(1297,12101573059248096747537),(1298,1022418282630906004),(1299,9445800442560800989344),(1300,77380144857962415681773744),(1301,12101424440460393652241),(1302,33249260523574189116170278),(1303,8560329696077853819015),(1304,25692699261640218597556232),(1305,131951059410985),(1306,77681785940469776760602760),(1307,13134644792563942072388),(1308,1612345298226036774),(1309,13208332683068834390054),(1310,1153058409174081720),(1311,9076870068535266418886),(1312,1130533264211607716),(1313,141304223629408),(1314,1112492474402766900),(1315,140754200363223),(1316,1121528813467541688),(1317,136904701452472),(1318,990909030103941189),(1319,1612345298024800335),(1320,564567155771016743521914978452),(1321,3136320334185749331972),(1322,12101573072442572177416),(1323,1950085029682249736),(1324,981902929958609095),(1325,1080994217999302821),(1326,1049447026616762533),(1327,31131979875570177766735876),(1328,10268876852),(1329,25636487259),(1330,1711436585461653564),(1331,1130538760830238870),(1332,120960709206197),(1333,237501021814816),(1334,53332421550112),(1335,1261054627055607827),(1336,544961945942654984),(1337,1585320401255964704),(1338,69291202203601757821288934124799991828),(1339,436899747094331412),(1340,1153060607593251003),(1341,1720515812124229820),(1342,4575211414528975290444),(1343,1026932878649893029),(1344,120960574963893),(1345,139102516822197),(1347,1139527817807634633),(1348,31133418915284153847250952),(1349,99135643833552435346219033),(1350,14647975849153043628057),(1351,564567156693471051244407005344),(1352,235851754373152),(1353,208915598639163),(1354,2064505),(1355,120960574709908),(1356,175928370397209),(1357,229256563884124),(1358,1711436585461653596),(1359,210014908588079),(1360,25635987503),(1361,74960337607122626161082516),(1362,193520556802073),(1363,23689822240),(1365,9445872500152221335700),(1366,1040453574143418569),(1367,10920927381589449711621),(1368,1612345298024325127),(1369,10330559509787811454981),(1370,544994935318528068),(1371,544953148775776276),(1372,544953148775759880),(1373,544953148775776264),(1374,1603340847884836932),(1375,1477288984572379144),(1376,1603336998922854436),(1377,250091091644622525645818544165),(1378,6510051381),(1379,1612345298225651719),(1380,1153060609606778989),(1381,14094897806459651350560),(1382,238052656504864),(1383,1040449725718405270),(1384,1391629878721429524),(1385,1085497268072390852),(1386,25636487227),(1387,3579028655863706583048),(1388,1139547611097309365),(1389,8412674679794329354372),(1390,222105241526313),(1391,216195324652552200),(1392,8892402627796626940069),(1393,14093717839166614913068),(1394,12544348975607361216585),(1395,1139540462862188716),(1396,139105066926284),(1397,15680241429890661425200),(1398,15034212557),(1399,8560329699926614810760),(1400,8892371093253386739848),(1401,1026937826452086931),(1403,138544975421525),(1404,1589821251701473300),(1405,560805946011791250887820170135550737039428),(1406,3579082728200118468628),(1407,1711436586065690677),(1408,66526963794000),(1409,66498779297098099254927508),(1410,123709085523984),(1411,12581165902558564524052),(1412,563012083076882480),(1413,1139547611433017528),(1414,7416419867933875011729),(1415,1035950524204638342),(1416,7416419879479216906373),(1417,9335178533710866424028),(1418,1139534415078654100),(1419,9445872513900143747292),(1420,1914160141344555088),(1421,1914091971422060592),(1422,115154169269927495758020628),(1423,436896997979717654),(1424,1603411766250586180),(1425,188024743452694),(1426,6789217058628868120709),(1427,828750302635237509),(1428,1139547611097391288),(1429,1121531562515046584),(1430,9187514494832574906515),(1431,4169428084752466444320),(1432,250093207781356229803358027796),(1433,7932928701997742358663),(1434,828750302635262087),(1435,1657386792527462447),(1436,564565040003244952883033219204),(1437,68915560935102388437680260),(1438,124825760244742921369780268),(1439,84122639941766),(1440,5192923286723293092522915545661460),(1441,1062977070912282788),(1442,9335174032860353700024),(1443,1121526065091354820),(1444,9482761497897642754249),(1445,1108003720128938134),(1446,1121527164602982497),(1447,207266130042959),(1448,1842020078028251140),(1449,5132066196709777689115737057722552),(1450,8560329699926614810820),(1451,120960574963781),(1452,120960709206212),(1453,31133566480230643780583444),(1454,1031445275242807497),(1455,626467786025566774630070681732),(1456,4169356017811707207688),(1457,9445872506202488479932),(1458,77380144848956865694474416),(1459,762659319474213650280250245124),(1460,1603340847884836900),(1461,8389599342),(1462,563012082606710825),(1463,120960574963845),(1464,1153045214564941977),(1465,25692699239116721896177684),(1466,9445818456959444811977),(1467,120960574890117),(1468,267425577257171169379289997332),(1469,8120565777),(1470,8120508433),(1471,1040449725517054102),(1472,70126147096801536703266948),(1473,34155733464305880021483524),(1474,71637304411861567680061588),(1475,1031441426750709908),(1476,8560329699926145007752),(1477,5132046386948918436923737523142832),(1478,1121531560635736217),(1479,1139548161390158005),(1480,9445746397715132317841),(1481,2924853),(1482,1108003719927685270),(1483,1121518367436087446),(1484,990895282047778849),(1485,9187325324955051303060),(1486,36875853429412795251048468),(1487,140754200355017),(1488,117112082899092),(1489,175924612169745),(1490,140754200436967),(1491,140754200355045),(1492,21475229721),(1493,1013427027905642644),(1494,1108007568553951367),(1495,1080994217999245484),(1496,1121518367436087431),(1497,9335137996365948010660),(1498,34156213174253781957345348),(1499,1950091627557322772),(1500,5192923331458787924176897119510676),(1501,9335137999112780685444),(1502,1139528917520589001),(1503,139102516822169),(1504,139102651064473),(1505,8892375592454497796232),(1506,59156893428488453847937601113900220436),(1507,1153060607593439420),(1508,9445872500153832145056),(1509,8449622213886123122823),(1510,68727597834343),(1511,21475328025),(1512,1031445275242733716),(1513,8449599694788474871961),(1514,1153045214430625945),(1515,1153060607123661005),(1516,1031441426146295955),(1517,1040457421158785193),(1518,720660062951104521),(1519,76473745654667421699965096),(1520,1657386792661884945),(1521,1135039063399170237),(1522,1153058410315161801),(1523,1657386792661942313),(1524,141303352131709),(1525,1040449724912705683),(1526,60479649742880),(1527,9187519006129790722216),(1528,120960709206169),(1529,1139543212245655733),(1530,42540427936261848416067296963075571860),(1531,8560320691627848442054),(1532,8892375605649040023718),(1533,1031445275377049801),(1534,1333157302144147464),(1535,1108007568822427798),(1536,131407076245681),(1537,8892375602350102446216),(1538,1031441426146336915),(1539,7416419867933875028103),(1540,1013411081497002132),(1541,9335137994716412084412),(1542,1153060607593504956),(1543,8560320698774204096645),(1544,1139534415078768836),(1545,7859141737249454194841),(1547,3088506),(1548,9335174032860353716408),(1549,9187523500931043066009),(1550,1441220606745288729),(1551,626473529161147283604921704545),(1552,1121528813937500344),(1553,1139543212782207150),(1554,7261914757906635710466344683380773),(1556,108209708004949294739423238),(1557,563010433071095840),(1558,1842018980395655174),(1559,123709689569481),(1560,689133216292995105),(1561,13134536697925339783204),(1562,1603411766250586148),(1563,10330361346455935025169),(1564,950360688592978068),(1565,1031442526463664276),(1566,1153058408234393753),(1567,210015110439015),(1568,7382769712),(1570,8560320698774741164228),(1571,136905372786872),(1572,72544293960510362747142292),(1573,1153060609606721597),(1574,1130524467044843668),(1575,1139541013222080686),(1576,1153045214430617760),(1577,945892588104166460805685567520),(1578,139102516822037),(1579,954875284611965093),(1580,77380587593332632860598448),(1581,1139534415213011092),(1582,1837521980522930254),(1583,140754468642997),(1584,633901773527669423098173849748),(1585,4464494909193460293657),(1586,11363649242107861958661),(1587,140754468692149),(1589,12581143384562709635110),(1590,255046176864326375480163336233),(1591,1153060606586691772),(1592,995412079304810661),(1593,12618036865012607426579),(1594,30528992813381748808515604),(1595,13208364209366475923529),(1597,9445872508950931742893),(1598,633901773527669425846952919188),(1601,12618036865013211799574),(1602,7464233777429512374122667938791500),(1603,7932928713543084351635),(1604,1657386790648406055),(1605,210014304886863),(1606,126041880375618785197236244),(1607,1657386792527724585),(1609,1711436586065559597),(1610,122060220211335),(1612,1040455223679312073),(1613,188022327492633),(1614,25568968752),(1615,123709689569425),(1616,153937466564616),(1617,193520556679200),(1618,1139547611097530583),(1619,136904768421990),(1620,2140029502325107515398),(1621,13577312605487772540976),(1625,11363649242107862130708),(1626,15680196388944639074345),(1628,1067474069577007252),(1630,47834460266516),(1631,8560329705974398263431),(1632,1067476821644779680),(1633,27203967239142594794635270),(1634,990909029500002437),(1635,1153060608667295932),(1636,3088509),(1637,10920927384338698674184),(1638,30830929165428868883472390),(1639,828750302635253896),(1640,13577312601639481843760),(1641,227057540669543),(1642,10330559516384411435016),(1643,1121522215726686392),(1644,208922041360444),(1645,31133566511758590756855849),(1646,12101528030949210136644),(1647,10921224632909221404697),(1648,13577366650333441073200),(1649,29058932784),(1650,8120565785),(1651,11879260185),(1652,1139534415213011140),(1653,1139534415213011077),(1654,227056064061513),(1655,62129319977008),(1656,31131795439656287464644612),(1657,563003285439946777),(1658,107598198429891477224464425),(1660,1112492474403037348),(1661,10920801280799883427865),(1663,11806154924345126027285),(1664,139104798548121),(1667,8389402677),(1668,162179173105668),(1669,886396201584064465941450244100),(1670,108209708004949294739423255),(1671,13208377720165559361609),(1672,563010433473765449),(1673,1585329197751697481),(1674,563012082741321798),(1675,15384967400829514850329),(1676,32644723813294625893433412),(1678,309521886043794948981476966473),(1679,11363649245956354228265),(1680,563012082740985904),(1681,12544240880419607224340),(1682,210014909030479),(1683,126034243319974085320417305),(1684,175930249486361),(1686,1333121018059104264),(1687,106397573627091220791820296),(1688,1819630175210774560),(1689,1657386790648668208),(1690,12101424440460393652249),(1691,8302034753246343725201),(1692,175929444237353),(1693,1153060608667254845),(1694,175929444237357),(1695,7268845915344198598789),(1696,222105442885678),(1697,1612356293946564646),(1698,14094924823110485860390),(1700,7859141721854412128389),(1701,13577312588992682000429),(1702,107606942186586264648097828),(1703,14647097629632178044934),(1704,10330568516986596392967),(1705,66526292156436),(1707,9335137992514435580052),(1708,14094852772111974023247),(1710,1603338098971279396),(1712,1711436586065633325),(1713,89471357796387604540751878),(1715,8855247886883912065045),(1716,77380144848953015792959657),(1717,1387164214124453908),(1718,13134644792563807584292),(1719,9335137992517053128864),(1721,108209708004950944006864902),(1725,83023128215684)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692155,get4 s2692155 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692155 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5dc3ac82370561 0x32f43b78d6f02be 0x19a447083e50842 0x6043da83c904d2) (w 0x2dc36487d7052a 0x1f7410a87e3044e 0x1f5c36382310f2a 0x1e5411380b70d92)) (q (w 0x8c43f187dd0f6a 0x7f42b040b7842a 0x15cc4d28a1a842b 0x13742f485090ae2) (w 0x89e26e85e90b36 0x8542514231816e 0x110c2bc83b30e56 0x137c28485dd0bae))) (q (q (w 0x1cac0fe84a2842b 0xecc2ac834a8563 0x15e458b84570886 0x85415689670e56) (w 0x1ed405b84df0a12 0x110c2ed42158462 0x59c57e45058b62 0x17b43eb85598842)) (q (w 0x148443686ac8d8f 0xaf457083e70def 0x169439584a10946 0xecc36385db0af2) (w 0x1b2426f85090a0a 0x1e542f687d70792 0x1e542f687d7000a 0x2dc11887b5042a)))) (q (q (q (w 0x27bc63b40b78eea 0x12ac2f185630b5e 0x108c30886f10e82 0x1b0c35f89750852) (w 0x85617787eb12be 0x178a118c1810cc5 0x8c22d7c9750e82 0x17a42798c1f11ea)) (q (w 0x26ac37b80ac8cc7 0x175c21085790b4a 0x198e2f486630bba 0x1b7c2ec883112f5) (w 0xf2411884990842 0x1e82118c2c10302 0x13cc2ee8421136e 0xf2433182318462))) (q (q (w 0x273a24cc79f0bd2 0x14fc24c84d10462 0x3462118c6c90bd2 0x12661c584f305d2) (w 0x8c605b82310f0d 0xcf4032834f0749 0xbbc63683230642 0x19fc2108434867b)) (q (w 0x26842cd85710bb2 0x154c5ea43a58bd2 0xe943af844f0bba 0x167406885e90f3a) (w 0x5cc5ee43a58792 0x2b743d081cb030e 0x1ba43088263049a 0x15c42ea84f3130a))))) (q (q (q (q (w 0x1d7c4d0859b089e 0x191406880c50302 0x253c06980cb0c06 0x167416086a10d22) (w 0xcf43d041878792 0x1b343ce818709a2 0x1a444a78c2d0d56 0xb041d282950d42)) (q (w 0x14fc2dc83c90b3a 0x1e7c05b82310bd2 0x31bc62b40b78f0e 0x286c2bc84a10946) (w 0x61e26e85090bd2 0x1e943ba8227016d 0x89e2648b42816f 0x2de2118cb9f0f59))) (q (q (w 0x20c4477433d8792 0x179c1e483e50d5a 0x10d61e48181074b 0x10d42f3cb9f0f5d) (w 0x72c01a806a886b 0x1b0c0b7864d13c6 0x8e40c083fb10ea 0x25f44de83fc80d7)) (q (w 0x1ac346803f007a 0x2e7c3d9406b8472 0x198c03582308cc7 0x32c1a583690bce) (w 0x12a41e480d101a6 0xf241d24435886a 0x19fe11c8cee874b 0x1aae3d0868d8f46)))) (q (q (q (w 0x115c21a86c78f3a 0x10d605b84210886 0x60419e88e504d1 0xf9435b86110bce) (w 0x104c1fd44438792 0x191435d8705121a 0x10a4211866314ea 0x13cc0c084a90792)) (q (w 0x1b3435c87ac8d9b 0x34ca35cc5870bba 0x8e448c8ccd08ca 0xfec3fd8663007a) (w 0x8c425483c90846 0x1c2447083e7058e 0x19843338669101e 0x60435c829504d2))) (q (q (w 0x2dc22185e70792 0xa545db4443886a 0x18b631687e08d73 0x24341fd881d0825) (w 0x191435d87050e76 0x10a4211862d14ea 0x151a209c1810792 0x148c53a862d8e0a)) (q (w 0x104c3ea87d30472 0x176427985a5067a 0x1e8a19ec3c90bba 0x9a446886731a72) (w 0xcf619e82950302 0x176427985a50c49 0x19fc3ec44138bba 0x110c19e87db0fa2)))))) (q (q (q (q (q (w 0x243219ec435016e 0x1b7c616864d101e 0x1ac31e8c5d0dd2 0x34c1e484130a4e) (w 0x8e40c080d10196 0x149c4b785488827 0x1ae11c806b0722 0x198c11886c90825)) (q (w 0xcf436384a90bce 0xe8a118c0b7086a 0x184293863f0d12 0x151c0d683e5069e) (w 0x2cdc64789e30396 0x191438283ff160e 0xf242ee8a7509e6 0x2d0219ec1810472))) (q (q (w 0x199c32481cb023a 0xcf414a891904d2 0x18b208ec1810472 0xcf62ee8a7509e6) (w 0x20c41278a0b13f9 0x16943308b9d11d6 0xcf414a863104d2 0x148c46e82c9058e)) (q (w 0x8e40c083c90912 0x28046288ae88593 0xcf63b581730aae 0x1e8c16487b1023a) (w 0x1e7c227846307f2 0x47611880b70e22 0xb262ea8a270e25 0xcf6227833d0f61)))) (q (q (q (w 0x2c21a7c9fb16d1 0x175452f85a5049a 0x28b41a784f309f2 0x1e8c11c84890a46) (w 0x1c4419e879f0302 0x2dc1e483f9089e 0x47406880cb01a6 0x922058c7750462)) (q (w 0x47605780a70432 0x250c14d8b3d0ce1 0x8c62148423158a 0x8e41e48181074a) (w 0x17ac3ce879f0f46 0x1f52124c0b1016e 0xe8e2f5833d800a 0xe9632286bb1219))) (q (q (w 0x1cf4326893d1219 0x14a417d43ff8e86 0x8e41e4823085f7 0x104c677806a8827) (w 0x34406580d30792 0x1e7c1d1895d0472 0x1ae05880b70492 0x1dd2058c1711619)) (q (w 0x16cc627406b80d6 0x144c22b85d48493 0xa542ac85d88747 0x166c2b88ac50792) (w 0x1762209c79709c6 0x10d614a85710cfa 0x6c221c6730565 0xbdc25a401b8792))))) (q (q (q (q (w 0x12d63d084578352 0x8401480fb1861 0xdc45af87fb0576 0x234415e880f0ce6) (w 0x93c1328b730cc2 0x1e8c11c84b50036 0x168c14483c90ae6 0x138c2cd89a1086a)) (q (w 0x1ac3cb848f0826 0x1dd200dc775016e 0xe2c47d4413800a 0x148c2278173090a) (w 0xa2411c879d110e 0x104c3d184e30b46 0x2dc00d87970eea 0x11940cf401b80d6))) (q (q (w 0x231447d88df0e76 0x31020cfc2390a46 0x104e3d08b4d0a42 0x1e8c11c83c9033e) (w 0x67e2f5879d0eea 0x310221ac0050f05 0x34c3018d410a52 0x104a232c2390196)) (q (w 0xf24232823908ae 0x179446288c28827 0x203c41883fb0ff6 0xf2420982b30ce2) (w 0x104e11c80cb01a6 0x14842918b4d0f41 0x10d4209877488af 0x6c2f5879d033e)))) (q (q (q (w 0x49a00dc0b700d6 0x19e415c406b80a6 0x67e11c816d051e 0x106a00dc01b0f0d) (w 0xd6c389441382da 0x5cc5d382c88837 0x1772164cd67089e 0x9264b385d90492)) (q (w 0x8c220dc41b0ba9 0x3102118c6af0472 0xddc3e944358472 0x12d626589a888cb) (w 0xf242ce8ba70f3d 0x193466f89788ab3 0xf9c51886b705d2 0xddc3d045e780ce))) (q (q (w 0x1564312c3c90f46 0x344c67186dc8ab3 0xbc448f894e8c5b 0x108c2c08343185a) (w 0xf2431683e10852 0x13dc30445818472 0xe941fd8985185a 0x21bc40788310d6a)) (q (w 0x6041e486ad0d66 0xdcc32346098582 0x18f2316c2eb071e 0x18c640286a1052a) (w 0x156419e85810f39 0x18fc64481ac867b 0x72c1fd8603063a 0x1aec38283a513c6))))))) (q (q (q (q (q (q (w 0x18244d586310c8a 0x8e406580d30792 0x1e3c1d2c2c10302 0x12a42ac84b51ace) (w 0x1d5c3488a2a896b 0xd2c14a83b70d42 0x2f546288c610716 0x16c422781730582)) (q (w 0x2e9c06282c90fb6 0xb241d2879e8593 0x156425484b5174e 0xb263ba8625067a) (w 0x17c0bf82c30039 0x20c430d86030126 0x8942f286550852 0xa6c14b8afd046e))) (q (q (w 0xdbc6208109020e 0x2d342908ac502ce 0x1f541e4859d0fb6 0x7410a87e0803b) (w 0x1f5400287d50792 0x8c2002c2c90bd6 0x2e644f0401d8792 0x17340bc80250052)) (q (w 0x2d1c2528b5f0b9e 0x8e403385e7057a 0x17ac3e8848b0996 0x298c2b340258b3a) (w 0x1c0c437883106e6 0x1ada02fc3c90e0a 0x2bc1f3805114ae 0x5c404c82bd02f2)))) (q (q (q (w 0x2d1c251872b0562 0x2f841c584f30ea2 0xf2402f8be70a8e 0x122c26582390b72) (w 0xf242ce801d0fa2 0x21bc15281c480bf 0xfec36186bb0c9a 0x12f425f82e9034a)) (q (w 0x943b3805f0a42 0x8e42c384cb0916 0x16742f5801d0fa2 0xf2400e84650792) (w 0x27ec560401d8bd6 0xc745f3402589ee 0x24f438481cb07f6 0x1d0c39e873f0c9a))) (q (q (w 0x8e4012865914c6 0x2b044038c8e804b 0x178a02fc4f7072e 0x6046a0860307fe) (w 0x24c35084428127 0x17c32c85ad0472 0x18244d580250a52 0x32c06985b90792)) (q (w 0x160431682c10302 0xdcc29389f6804b 0x7c4395405f871e 0x151c1cb84f30a0e) (w 0x1c0a049c23917ce 0x17c2dc80931086 0x15c66140938472 0x203c3268afb0392))))) (q (q (q (q (w 0xba40d283fb0d86 0x24c29084bd097e 0x160406585b90792 0x17e245823900be) (w 0xba418e8bfd12f1 0x24f438483fb17ce 0x1d0c39e873f0c9a 0xfea049c23914c6)) (q (w 0x148425e82e90b5e 0x122c02f85ad0126 0xddc3e985870996 0x942c087d10792) (w 0xb242f58005003a 0x7615e8b5e800b 0x185a012c22d1a81 0x59c58f81070212))) (q (q (w 0xb242f5877d0736 0x2c7a02fc0050f06 0x34c06581671706 0x1e0c3be839b00be) (w 0x1616485eb000a 0x17e4a1887b12ad 0xd04049c99d14a9 0x8e402f40118022)) (q (w 0x266227824880bf 0x2dc00d80050f0d 0x2de07382dc800b 0x2c2a083c6fd1311) (w 0x162c0ac41098b12 0x5fe2698bf882b3 0x10ca0f8c5ed18b1 0x7dc37f42158bda)))) (q (q (q (w 0x6ae15181aa83ef 0x2e2a118c4dd16a5 0xe3c5b04215842a 0xa962bc85368547) (w 0x22e2158c5ed0cbd 0x2a5c13c42c98556 0xb7615580f708aa 0x176410388a50a35)) (q (w 0x168c24d8b6f05c6 0x17542ba83ef06be 0x17ac2cf8571088e 0x6ae14181aa840f) (w 0x3062158c4ed0561 0x17ac5cf431d8b0e 0xd061428a4a867b 0x8c21b7c4e90add))) (q (q (w 0x348a118cb450ae6 0x1d7a1b9c3c918d6 0xe963cb8341197a 0xaac2f488f91165) (w 0x8e429188de87ff 0x1e7c1e483ff0f46 0xe943d0816d0c72 0x269c058874887ff)) (q (w 0xdbc058c7a30a46 0x1d7c49580e90fbe 0x1e843cb825b07fe 0xaac06c436f874a) (w 0x32f44958b0b147a 0x1e5c1b7879d0bd6 0xa142d140d984b6 0x36606c800486df)))))) (q (q (q (q (q (w 0xdbe2f484e906dd 0x12f206cc0d90ee9 0x6fc1b943a586f2 0x1e8440883c916b6) (w 0x8c418e879f1376 0x6fe18b83c907be 0x1e8c02fc39b00bd 0x96c49581bf0f3a)) (q (w 0x1f7c58541bf997a 0x96c49581bf0ebe 0x1406c8775197a 0x17742d98c2281b3) (w 0x3620dfc9670bb2 0xa1c3af40d982d6 0x5a4031812886e7 0x10ce14385a287ff))) (q (q (w 0x110e2d8843b0aad 0x1dba06cc0d90f49 0x1dc19c446582c2 0x41e08382b480ef) (w 0x2ca25ac5ad1169 0x2d443cf87a118ba 0xc6a059c16d019e 0x2454373842107c2)) (q (w 0x3141e4879f051e 0x1e8a059c0b302da 0xcea0cfc775033e 0x14440d08021005a) (w 0xea450d85d704fa 0x166c1a585710aee 0x17a42748ad918ce 0x1d7c0cf82ab018a)))) (q (q (q (w 0x36418b801b0f3a 0xda45d280b28037 0x2b640c38c670696 0x67c15583df0bd2) (w 0x6c002879d0ebe 0x2c43d0401b81b2 0xdbc1a08285018a 0x6c06c80050f3a)) (q (w 0x1e7c4dd81de8163 0xa1411885e90792 0x170c45840b387be 0x108c214817912da) (w 0x1e8c362839b0e16 0xf243cb879f1376 0x10d20cfc0b3050a 0x67c3ba87a308ae))) (q (q (w 0x2c4002879d0166 0x72a00dc7a50036 0x319c5fa40938126 0x17ac2278b8f0556) (w 0x1400d80d9018a 0x72c42f86428163 0x1dd43d180670472 0x5e45f2892b0f2e)) (q (w 0x15c42be85a504f2 0x2e3c5f982ab13b2 0x31412d85eb089e 0x2c4002801b01b2) (w 0x6e29488de800b 0x2e92002c0050f49 0x5ac00240b18bd2 0x2ce28d8ae6800b))))) (q (q (q (q (w 0x36611a822d0cad 0x7ba002c0030009 0x20920b5c2ab14f2 0x7da0cfc2170206) (w 0x166c3da41df852e 0x34bc12681f6842f 0x1a5436e82670d36 0x18ac11288d1100a)) (q (w 0x4a44f086230c4e 0x7de0c0806702da 0x60446888051789 0xa3e144831c8463) (w 0x99a18dc90f1531 0x3fe12780ff15a2 0x60431187370c41 0xa5c56e831a863b))) (q (q (w 0x16c30181070302 0x3fc18e81291aa2 0x195218ec16d0302 0x6e14b829b0036) (w 0x1a9a1a0c8090245 0x6266b582690312 0x323200dc0250035 0xcf43dd436f91a2)) (q (w 0x17ac2cd44d38f86 0x141e3f387d509ef 0x85e3d685eb042d 0x146e3ee84f70fa1) (w 0x14de3c284f70ef9 0x1e720d6c0350359 0x1e641448207063a 0x1dd43cf87870ebe)))) (q (q (q (w 0x2c0a2acc0050f4a 0x2d7c10285cd0052 0xb5449a859b0942 0x1f0411c88de8acf) (w 0x122c00280b10ace 0x14840b684cb0b0e 0x210c3104581969a 0x1ecc0b680670252)) (q (w 0x237a2cecb4d0a42 0x16742d7c23902da 0x2d3429085810162 0x122c2b384d28b03) (w 0x2afa269c4cb0b0e 0x25e4252859d85d2 0x189c0d281790d2a 0x122c094891d13c2))) (q (q (w 0x8e40b080670996 0x134c10b80b10a0e 0x132c2c380050b02 0x2fb2283c7a50ab2) (w 0x11441a5458182da 0xe6c2c045b3887e 0x1ddc05885210f06 0x132c29b8567015a)) (q (w 0x141c3c287790b0e 0x141e2ac848b000a 0x152438686d912ad 0x2d3411c839b0a42) (w 0x1d8405887670eda 0x161c265856709ee 0x141c3b7875b0ec6 0x141e00285590916)))))))) (q (q (q (q (q (q (q (w 0x231a06ac0d508d9 0x2b5a29bc0e307ae 0x1526033839b02c6 0x48a2acc2311365) (w 0xa41fb45678fea 0x170e629846c8b03 0x9615a80250571 0x24d2283cd530a0d)) (q (w 0x129a2ebc48b099a 0x178a2f3c51305b6 0x141c3af46099646 0x185e44683fa8a0f) (w 0x182640788310c11 0x5b408181230c42 0x136427b461b8f3a 0x141c30d87a50b0e))) (q (q (w 0x122c0cb89a28a0f 0x189630180248c37 0x992283c8490a0d 0x141c3af462d849a) (w 0x18c61dd833a8a0f 0x25e231cc58709ed 0x7cc15d406980d2 0x7231ec29b04d2)) (q (w 0xe041888323000e 0x132c4bc84bf05d2 0xc5c2c387d10916 0x97622a825c803b) (w 0x1a72188c4550e29 0x21243d24647847a 0x197e0c086da8cb3 0x72a240c1750901)))) (q (q (q (w 0xb6c1a54663846e 0x47c02986248cfb 0x49a08fc0c7019a 0x188408f80250502) (w 0xa0606380cd0ce2 0x33408281190c49 0xbc44054689818e 0x6046b142f180aa)) (q (w 0x1ae082806a8d37 0xfc2178c10505e1 0x40c40783fd078e 0x18e43ce469d818a) (w 0x1a8c1fb463989b2 0x180c3cb80310a6e 0x5b423680250736 0x19c436886390f46))) (q (q (w 0x31c06680c50d3a 0x115405886590a0e 0x18e600287990cb2 0x1a762f58ba70e49) (w 0x1f42351ccff0395 0x1abe26581cb0302 0x72c0d281810039 0x146a00ec77d1246)) (q (w 0x7410b84d31996 0x25144aa801d8d5e 0xfe408d86890cea 0x161c2c68507000a) (w 0x46e3be82390cb2 0x190c347811f0039 0x8e408d86090ce2 0xfe434e87d50efa))))) (q (q (q (q (w 0x163428380c5000a 0xa3c31c86590b0e 0x231a00ec6390cb2 0x3141fe811b878e) (w 0x19ec344411f901e 0x4641cd846d0dba 0xfc418486a4842f 0x134e26b83390676)) (q (w 0x15fc1eb88ad0019 0x134c1f883f70046 0x1e5a269c58709ae 0xa0408f821713e2) (w 0x1e8c3ba828902da 0x18e432c85870a0e 0x18e432c828f003a 0x1a7200ec0050f32))) (q (q (w 0x743c3411f8162 0x18243108126803b 0x19ec32686a2842f 0x5b411c8a6b0503) (w 0x35a147c0670736 0x1d7a06bc9c30c3a 0xe4432e401d803a 0x4600c80108a0f)) (q (w 0x4d200cc0eb0039 0x1c741eb81730b56 0x6600e828b0032 0x7400c80eb1811) (w 0xf1c50787a48033 0x3ec00e80eb0e3a 0x29ea00cc79d0032 0xed41a5451b852a)))) (q (q (q (w 0x1214628866f0b57 0x17b4304c4471156 0x293231cc1730c3b 0x190e11886a1018a) (w 0x12de35084b704d1 0x15ec32cc2e31821 0x132c242855717ae 0x17ac19e80ef0262)) (q (w 0x47c10384f7088e 0x1402344c0b10b0e 0x1a243ce468f850e 0x6600e83f90032) (w 0x6434ec0050f31 0x1a8e43f8d1e8033 0x1a9621f83d507dd 0x285a08dc0c50235))) (q (q (w 0xfba357c3c70ad2 0x1b162ea8b6f1236 0x9c2363c4e90b35 0x1b12138ca3b0d2e) (w 0xc92362c5710aea 0xaf44c245ff8bfe 0x1b362bd84f307ea 0x15ec2b58c351625)) (q (w 0x201422386431a3e 0x1b342ec46db8302 0x31436d829516c6 0x1b3640284470462) (w 0x9a236dc57b07dd 0x234436646f79726 0x1bf60338ca08d9b 0xb1424b46ff8f6a)))))) (q (q (q (q (q (w 0x143c1a541838306 0x1962337c66f105a 0x11ea32cc44716de 0xdf425e43a7874e) (w 0xec61d8847a8e1b 0x3042388c57b0cb1 0x176448d87158af6 0x9cc07c873796c6)) (q (w 0x81c31c82888e7f 0x184462582688ef3 0x2da432c86e90af6 0x1e3e0c084f30a1e) (w 0xfbc33382bd1969 0xa542bd81890fbf 0x1d1a0c4cb631626 0x9c1c380630152))) (q (q (w 0x246c23d89ed0046 0xeb42798555057a 0x111c337882d162a 0xf1c0cf47ed8eee) (w 0x2d8a0cfc50f0cb2 0x1fb4062819f028e 0x1224304877705de 0x34b467881c6833f)) (q (w 0x2a4308874b04c6 0x9c14a83870dd2 0x11ec5b4800f0046 0x13cc2aa891b0bb2) (w 0x20b458a857b075a 0x1b142cd871d0cde 0x1b343228181088e 0x15ec35c88e2801f)))) (q (q (q (w 0x196423d84850dd2 0x13cc287855316d2 0x9a20e3c181088e 0x2c4c14a857b0fbe) (w 0x3c06281c716c6 0x1b142cd819f0302 0x32820cfc117088e 0x1e0403386cd0c46)) (q (w 0x67e058819f0f62 0x2c541e382bd1021 0x111c39f41c78e3a 0x30441e387ea8aab) (w 0x203c34a8323057a 0x31409486210c4e 0x1da40b08067038e 0x166c4b082ef0c72))) (q (q (w 0x1dfc3d784470d8a 0x106c5eb8710838f 0x15c427b4609888e 0x111c26e8b170cdf) (w 0x111c5dc871c8d73 0x176424d87148e7f 0x1764337844716c6 0x31ec0b5449b888e)) (q (w 0xb2e1a982ca82d7 0xd4e1ca838d0685 0xae2337cc5f0f19 0x1943314715844a) (w 0x1f7e2798b688cc7 0x8c42ea80c51899 0x6b60d681c48463 0x716377856506ed))))) (q (q (q (q (w 0x2b221bbc6db0bb1 0x2014321865f0af6 0x2a3c38781568c87 0x115462487ee8cbf) (w 0x52e02d814a8db7 0x1c5c418880f0b85 0x29f22e1c7210db2 0x16e42e18469059a)) (q (w 0x1b6438b8831000a 0xb362cb81670e42 0x11b4565836b1281 0x59c4288ca286d7) (w 0x5c436d42cd859a 0xf466645c381d6 0xfda377c3fb07fa 0x2d5c191470f81d6))) (q (q (w 0x1fb63f582ef078e 0xb5404584e70675 0x139c16a83348ff7 0x20262738934900f) (w 0x20461ad83570941 0xb343ce43c18782 0x2096177897e9047 0x1db228dc51b0569)) (q (w 0x149438b482d838a 0x11419848418b22 0x111c28d48438676 0x19ec30e815f0bda) (w 0x163c38b88310e46 0x23143d1451b9046 0x146c2c787171062 0xbbc6398d0a90a3)))) (q (q (q (w 0x21b60ba8d3690cb 0x64428c8510f41 0x296c13e4019859a 0x176a43ac5db059b) (w 0x160c155887506be 0x111c38e8b150af6 0x3dc411851b0032 0x7b40b5451b8032)) (q (w 0x160c5c285da82d7 0x127c13e457d8afa 0x9e243fc5db10f7 0x129a2becaa30afa) (w 0xaac43f488d85be 0x2c542bd858310ff 0x22c622380f11096 0xa342be82ab0031))) (q (q (w 0x6445884470b1a 0x22322bec51b1046 0x3dc2be488d8336 0x86c0ed457d8032) (w 0x27040f788ad1036 0x15dc12a8253001a 0x3dc43f8bda9037 0x1ce430d82a51036)) (q (w 0x122c0ca85e7088e 0x208c2be8019099e 0x1f9a00cc8510a36 0x643d242a5838a) (w 0x1e040e287828a37 0x179e39d85e28afb 0x8c62ea82310b4a 0x35a40dcced0dbd))))))) (q (q (q (q (q (q (w 0x9a451d824f0352 0x1fc430886f11a3e 0xfec2bd86c30d7e 0x115407586af07ea) (w 0x60c5b482bd09e6 0x604177881b092e 0x1e143f187950912 0x6400287b50fba)) (q (w 0x115411840d7822e 0x17a40c1c2bd09e6 0x206c3d1849716d2 0x1e7c2448181038a) (w 0x1e843c387750f2e 0x60c5b440d781ae 0x60e0c0881b12d2 0x1dca118c1c50f45))) (q (q (w 0x1d743c687891332 0x23ac43243f58f22 0x15402e86d1101e 0x1b0e177894b08da) (w 0x1da23aec28f0825 0x77c5b441838306 0x19c436f82b51532 0x9c40d3818119da)) (q (w 0x5b4177894b072a 0x26640c141df80ce 0x191446886428307 0x180c31f8d410d36) (w 0x11540df81050416 0x19c06380cd042e 0x1f643b581f702da 0x16e429f87750306)))) (q (q (q (w 0x1f84147831c8307 0x8c43ec876b03ef 0x72a0c1c1830afa 0x265a10bcd0f0d2e) (w 0x1d9c138c2ef00ce 0x35c0c187d30efa 0x1dbc2f4882c8307 0xc762f487a4851f)) (q (w 0x77c3ed463f8032 0xa3c31f857d0eba 0x35c00c85b905de 0x17a40fb41df8306) (w 0x1f8c3ec87810ed6 0x60c06b801903be 0x350456241838f3a 0x31c066860303bf))) (q (q (w 0x11540df85590416 0x82c0ef41f782da 0x31c3018455037e 0x350408341df8f5a) (w 0xc6c07f82250c06 0x6040fb805b03be 0x3fe3d6876102da 0x41402982f71015)) (q (w 0x1eb43b0816d01fe 0x1ecc29185ae81ff 0x1ddc3d880ff020b 0x1eb406b87610f5e) (w 0x17a408240ff8306 0x1eb43bb876101fe 0x640c187b50f62 0x35e06b83f501ae))))) (q (q (q (q (w 0x1e3c0d481a70311 0x3c37680c51476 0x1dbc3ad87690d9a 0x111c00c85ed0c72) (w 0x19641a28460801f 0x110c2ab847b0af6 0x2f9a07fc4470c12 0x1c0c0e58969063e)) (q (w 0x1bb4475864d100a 0x148c11c8d0f0dea 0x1f743c287e70302 0x641fc80ff0bd6) (w 0x416362859a81ff 0x3e06b800f01fd 0x643c2819f0efd 0x1aec3f640ff8bda))) (q (q (w 0x111c0e386cd0d22 0x1bfa0c1c0670bda 0x60c3ee86cd0c46 0x35c00c85ed01fe) (w 0x6415240ff801e 0x85a082c447020a 0x1f9c11c818100ce 0x4142f587dd0f0a)) (q (w 0x6400780ff09e2 0x1de4278400f81ae 0x3fe2f586c509ee 0x111c00c800f0fc6) (w 0x67c3b0400f81ae 0x1b1427b84f10c72 0x3c3da87af0bd6 0x3e06b84470032)))) (q (q (q (w 0x111c00780ff0f29 0xc7462f801901ae 0x17441f8400f8032 0xa141948575114e) (w 0x3c11840d781e2 0x11b2007c7970f42 0x8dc1ce80650c1a 0x2e9400740ff82de)) (q (w 0x2952082c51b0bd2 0x19241cd82390922 0xc420c1c7090d2a 0x41462f801d01d6) (w 0x23b428c4189801e 0x287c5d08a7e833f 0x3c413f8b9b0b06 0x160c52e8c12838f))) (q (q (w 0xaa42e8884b07ee 0x21d20e3c0f1038e 0x15ec2c187ef06be 0x3dc1558a8307ee) (w 0x3c00e81df88aa 0x1d5c36485c283ef 0x1f6c3c9818101fe 0x2efc2bd81df00be)) (q (w 0xc845038caa81ff 0x1914348870512fa 0x1a8444c42178736 0xa140e380d68463) (w 0x5c443e874681af 0x71c36486da838f 0x1e0c0758bbf0af6 0x7dc06b80ff0ee6)))))) (q (q (q (q (q (w 0x146c0c481050f3a 0x1a2400e40d78f2e 0x17ac103811f0aaa 0x146c06b800f07f2) (w 0xc1426d84c2801f 0x31d42b688dc81af 0x352207fc1810582 0x14c451f40818102)) (q (w 0x1cd433d8bce820b 0x62657f829d023f 0xf920e3c83315fd 0x135c25e41f79272) (w 0x12fc49984bc851f 0x2f942c4879a854b 0x1f32154c3b90836 0xd1c38942f78c8e))) (q (q (w 0x23c417b43118b62 0x16c42ec8295028a 0x11ec1dc800502be 0x2dc217bc43b08fe) (w 0x5142ec431b8876 0x2c6438f431d91e2 0x11fc0a2858f0bba 0x1d5c3aa85230716)) (q (w 0x326423d83b90776 0xeec17b874f11e2 0xbde002843b08f6 0x1e2c03180d11571) (w 0xc7e3a787650f56 0x10ec2d8831d08fd 0xc84002831e8643 0xbdc23f815f117e)))) (q (q (q (w 0x11ec1df85b10636 0x5d41e1431b8876 0xd1c1a482f70636 0xbde21d847f08f6) (w 0x107c2a985750b35 0xd240ba81450786 0x175423d847f068e 0x16c419087cf0bb2)) (q (w 0x51617b80050876 0x514154831d0f9d 0x10ec23d847f0b62 0x107a0a2c2f7000a) (w 0x16c41ea871d0286 0x10ec23f87990876 0xbfc2034145828a 0xbde4028abc8553))) (q (q (w 0x178217fc2c11579 0x201417f431b9a86 0xaa622d82a8863b 0x181a18fc0a50019) (w 0x20142ee83e709e6 0xde41a5432190de 0x8ec58d871e877f 0x2e421fac5950a46)) (q (w 0x11640a2441b88b6 0x110e2b88a668877 0x24c2248c007021d 0x14660b6822f053e) (w 0x294a2a9c4250685 0xfac1f28033002a 0x12ca2aac1230252 0x2b1c0938035006e))))) (q (q (q (q (w 0x15663398bce8aaf 0x12922bec69d0f35 0x19449845af8996 0xa7415945b1846e) (w 0x174611c8d208b87 0x622157c169055d 0x1eea306c5a709ea 0x348a31cc0050032)) (q (w 0x2e9231fc0ff0ad2 0xe6c2fe46438bde 0x132c03445fd85de 0x191e284822680d3) (w 0x249a344c44907dd 0x1a5e2c787191026 0x353a34dcba105c5 0xf341f2469d8196))) (q (q (w 0x1b26062813c8d8b 0x119a366ccd30ce1 0x34431f46db95f2 0xafc27d87fc8deb) (w 0x12c44fa84ae89f7 0x165c54d87188dff 0x1d5e2f989a08e8f 0x1a23adc44907ed)) (q (w 0x18ac37e40698b0e 0x12140a387368dfb 0x1cde22387250c12 0x11fa3aec4f3198d) (w 0xaea3b9c4590872 0x30da15dc23d02d2 0x162c06b477782d2 0x1de62248a6881af)))) (q (q (q (w 0x124a3bfc0350249 0x10bc27d43198632 0x324067860289f7 0x12f410f853a8f03) (w 0x138c4a947838986 0x1e2e22d8bac8f13 0x228a3c6c4591759 0x584451478f82ca)) (q (w 0x49c29781288f23 0x1e4e62289528a5f 0xd6c0ce80210669 0xcd64a984a1040a) (w 0x17ea3cac0f104f1 0xc040a747af818e 0x12741f947cf89ae 0x1f7613f849d9742))) (q (q (w 0x2344409826f1a3d 0x1c9639f872484df 0x21bc402886b07c5 0x1a6e34d8a1e8e7f) (w 0x1602082c30b0209 0xb545c04581805a 0x28d42c047ed970e 0x170a3f8c0ef0042)) (q (w 0xa41f9480b8472 0x14ea40dc3d3005a 0xdfc33e482383d2 0xf4c055840d082a) (w 0xe14203482d8b16 0x102225ec58b097a 0x274a425c381070a 0xc2c4c940498092))))))))) (q (q (q (q (q (q (q (q (w 0x111449f48518b16 0xf161eb83c490cb 0x55a435c44917a1 0xb3a136c15304da) (w 0x13742d142cf869a 0x11645ff434d8bde 0xeb42f7847a90eb 0x16be24585ae90fb)) (q (w 0x1d6a43fc44107e1 0x13a4652475b81d6 0x7d40f982689133 0xfcc23c8d3e83e7) (w 0x8c48948a396de 0x1d6c59a813d07e2 0x304a3adc1730892 0x3419780bf093a))) (q (q (w 0x11e409b8b35027a 0xfda453c3f1143e 0x304c59a8a5d08f2 0x160c1eb800d11ee) (w 0x30e445148a7914e 0x2e8a3f8c8a70fe2 0x197469848a382ca 0x11bc5398395071a)) (q (w 0x204c33c86dd1526 0x10ac31186290c56 0x16fc64985028cbb 0xe344e58ae50b52) (w 0x1be421583950736 0x11ba281c81310de 0x2a4c56e8503154e 0xd4a281c42b1026)))) (q (q (q (w 0x140c369846f14e6 0x9ac08086030c0a 0x19745468a6f1566 0x10321a9c42b02da) (w 0x138c5fb45038216 0xd141be87ce8b53 0x9aa147c28f0f06 0xfc2135c46d0fea)) (q (w 0x16fe1ef8421115e 0x1022302c2db1755 0x314423d812d06f2 0xb543c4465d88b6) (w 0x1be62ba8573112a 0x2761a3844d0139 0x1e3a3c4c1771425 0x12c006478f846e))) (q (q (w 0x8e40b088de8097 0x20a449f834a8feb 0x16aa453c43b0d82 0x33ac39b48b1875a) (w 0x5d424247378bd6 0x121422c8c9e917f 0x106c01c48c388fe 0xe60ba88c3087a)) (q (w 0x323a458c4591161 0xc6442346938d26 0x1ca439788eb0dc6 0x13cc39543198912) (w 0xade15b87f8908f 0x2ec20584190b09 0x2fc2c240b98172 0xfc41f98417105a))))) (q (q (q (q (w 0x122c2c583d30172 0x2fe2c581048173 0x1992082c56708dd 0x11aa205c05d00aa) (w 0xf4c203441790b2 0x14bc69a44198b12 0x105a035c06700d6 0x20c44ff441782ce)) (q (w 0xcc2297c52311d6 0x159e5de82d514b2 0x122c266821f0985 0x14e429d858b060a) (w 0x14e615f89be843f 0x2dfa05fc4c9017d 0xc0c403482d861e 0xba44a5480780f2))) (q (q (w 0xbdc3824859881a 0x235e57682e285ef 0x2e5a46ec0f5104d 0xd2a471cbb11af6) (w 0xae247ac45908b6 0x238c44542b983ea 0x151a471c3d316de 0x27217bc52305ee)) (q (w 0x2760b9800901ce 0x23e6013836105c1 0xb0427a86071a45 0x22d2486c80510de) (w 0x34d42a38213071e 0x54a487c2391246 0xf6c4cf840d017a 0x23144b989fc817b)))) (q (q (q (w 0x130c19685ae82a7 0x122c27181d103aa 0x20c4441432d8b0e 0x1eba330c6610987) (w 0x15a468647af819a 0x23ac407840107f6 0x3f4080866487f7 0x10dc19f84308803)) (q (w 0xf761ee8936867f 0x32218c9a30019 0x260a218c4310336 0x58455c443787b2) (w 0x114622885da9107 0x1d963b180050ec9 0x1282489c1650ea1 0x145c2d749198cfa))) (q (q (w 0x132c245867d1232 0xd141a3845c8a2f 0x2b4c63886469237 0x8740da46478a12) (w 0x186e267861a843b 0x2da48fc5890651 0x11141d840b782e2 0x111622784808763)) (q (w 0x1e32240c5eb0935 0x17ac392449b87b2 0x140e1ed85028e4b 0x3225ec30b0979) (w 0x122c034478d821a 0x1a6e078869a80d3 0x1cfa3e7c3450f9d 0x3dc32f473f8582)))))) (q (q (q (q (q (w 0xa3e2c3828e8cbf 0x2bc05382190141 0x29e04583388143 0x80c136820102ad) (w 0xd9465c826c8433 0x147c0f4853c84db 0x240e481898c86cb 0xdd21d6c3ad0711)) (q (w 0x2f3a1bac5890506 0x24c63fc8927913e 0xff2499c5ef1425 0x54439e8119127a) (w 0x23a08cc523103a 0x21e2005c0090016 0x23e2c5848b099a 0x2cd409e80210019))) (q (q (w 0x24de2f68b6290f3 0x233a44dc0e31135 0x34543cf493989ba 0x643df493b8f4e) (w 0x113c461493f800a 0x116c23e494182ea 0xa5446a43af875e 0xc941678322929f)) (q (w 0xc8e142859e859f 0x26346b4838506c9 0x2e9440f85a903b2 0x166c2ba88950772) (w 0x13a4467432589d6 0xf2442e8c8286cb 0x21761e48d228b53 0x1b224a9c6931515)))) (q (q (q (w 0x8e45d446c982e6 0xf24417882492af 0x1adc2b589ea905f 0x3440c086f501fe) (w 0x1ade29187f481ff 0x2d7237ac44916ed 0x1c9a3fac3d50872 0x1e0c4e98345000e)) (q (w 0x108452847278916 0x85c2438c3292bb 0x604359886f0d6a 0xb5419a42178582) (w 0x2ce219ac48b0bae 0x292c372869b0b06 0x16060a685808baf 0x301a34dc29512b9))) (q (q (w 0xb343f746b3821a 0xfc4454857b0b06 0xb3607b84550556 0x18524aec4891569) (w 0x1a1c47086510e66 0x12b452982fd1a46 0x25fc1cb838f0076 0x248c2a38125155e)) (q (w 0x191434887050a96 0x243427a82390c46 0x243a17ec0670582 0xb0427a84fb0b82) (w 0x1cc440287051336 0x1b9c4708ae50d6a 0x3384261870289f7 0xa6464e85c08987))))) (q (q (q (q (w 0xa644d883e28a97 0x124c37384fb11c2 0x84c2638a53090e 0x694174803f0a42) (w 0x248c696897f19c2 0x19143488705155e 0x131e033823909ea 0x12a27dc4d716a9)) (q (w 0x12e09d86eb199e 0x13fe27f842f1a39 0x5e44bc859d0b5d 0x25540e48cfb034a) (w 0x35a20e4c067128a 0xd741b18c0303b2 0x72433a8ba88b3b 0x17060b3896a8393))) (q (q (w 0x1c5433546158b4e 0x1ae4a2806a8ca3 0x15fc5c080211269 0x169c0b6896a8043) (w 0x35846ac8ae28cd7 0x204c40788310e2a 0x1b7436986d10cf6 0x2b343a146758b4e)) (q (w 0x3582348cae3116a 0x8be14f822f0bee 0x1c542fbc89f0ff1 0xe34175894a8dcf) (w 0x27ba44fc69105d7 0xcd2487c299053e 0x214c4004335899a 0xdb22dac48b0b6a)))) (q (q (q (w 0x1bec651846d03ea 0xad42f28aa111da 0x1c8433d88310db2 0x59c45087230e2e) (w 0x35629180d486db 0x1e2e24d878b0695 0x20b232cc3d30cb1 0x35643774801821a)) (q (w 0x214e21583e48ddf 0x1e9a41cc0f51071 0x9840e148ed8afa 0x2c3c0228c028387) (w 0x32484c3b91212 0x24d65888c870d66 0xcc24aacb350019 0xd8c28f495f8606))) (q (q (w 0x120c20a848486c7 0x25860f4851e8907 0x1f2a4b5c45916e9 0x18e43e3493f927e) (w 0x1e9c21586da8c73 0x233c3ce8bdf073a 0x4cc05787490a76 0xd741ab82890262)) (q (w 0x128415e82e1068a 0x7a40fe8205054a 0x13140148203033a 0x161c0628bef0f2e) (w 0xa63cc84cb0916 0x13cc1b985a70311 0x1ce43d381910946 0xa0c3c384cb0916))))))) (q (q (q (q (q (q (w 0xb6c28e40af8dca 0x132c24585af0946 0x31433082688267 0x5e421c83d507e2) (w 0x161c26584bf0a42 0x2e9c2f981cd0916 0x1b941418787053a 0x218c13441898f4e)) (q (w 0x181427980c515fe 0x169c0c4834b1232 0x2e9c3d385f3053a 0xe040bc82830f0e) (w 0x1b940e684bf12f2 0x62624585870996 0x1e6c65f85370019 0x132c2458189003a))) (q (q (w 0x186c3728283050e 0x3405d85848313 0x1e6c65f83d31116 0x4cc2e485cd003a) (w 0x161c30d81890946 0xa1c5d384cb0916 0x2ee05786e50506 0x87c1ed80a3080d)) (q (w 0xb84006832d060a 0x122c65f86e50b0e 0x43c42540a38996 0x55406084370696) (w 0x28c004802b004e 0x17343ce8cbf015a 0x14742f5857d0b9e 0x161c2d784a306be)))) (q (q (q (w 0xa1c5d384cb0916 0x1b9414180bb015e 0x99c5488668804f 0x1e1c2e485850496) (w 0x1d240318ad68057 0xac25088f90152 0x1e5c1e083db0736 0x32fc06b816d001a)) (q (w 0x2e9c2f5857d0f3a 0xa1c47487a306e6 0x5e414180bb0f32 0xe040e981d5032e) (w 0x12fc4bc89e70442 0x132c3728027039a 0x1562015c48b0b0e 0x1e9c14e826911a2))) (q (q (w 0x23a401381790056 0xdcc14380bb0f32 0x9e37282830f0e 0x1614125866104c5) (w 0x24640bc85b507aa 0x153429887990946 0xa740568cf30a42 0x17a42f787a70f3a)) (q (w 0xa0c1b98787004e 0x2e9c265848b0b0e 0x45c14440278dca 0x1e1c683879c8057) (w 0x86425140638f4e 0x5cc22480eb04da 0x6d403b87268147 0xa9403489e71222))))) (q (q (q (q (w 0x17bc265848b0b0e 0x11846604069974e 0x1cac28e8345068e 0x5cc051806903d2) (w 0x122c03185ef0512 0x9c3728ba70996 0x1a63c887a680c7 0x9c3ba87a30472)) (q (w 0x1b94031825b1256 0x96c0e4892a80ef 0xfc41ea89188147 0x128c210879904ea) (w 0x153429881511856 0x169c056816d0a42 0x24ac03b85ef0f3a 0x132c245806304b6))) (q (q (w 0x18e3d38ba70dca 0x1de18780491059 0xd2c33e83c50a2d 0x1dc25e800d0172) (w 0x122c265802707a6 0x206c4d140778b0e 0x1de265848b00ee 0x2a62e1885515fd)) (q (w 0x2be033816115bd 0x24ac12d88470151 0x17bc3d18239015e 0x1e740f481a50b4e) (w 0x161c05682a5097e 0x1b945d384cb0916 0x2fbc3cb87a70eea 0x9b2054c02700c6)))) (q (q (q (w 0x7a43958173022a 0x1c9c2f9830b13ce 0x2e9c265848b0b0e 0x1dc01480a917de) (w 0x1b94013828900c6 0x1dd429f86e50146 0x9c0318bef0f2e 0xa601387750472)) (q (w 0x24aa051c3530ee9 0x17bc3ce80a31a0e 0x1dc3cc80290f46 0x1e9c0318bef0f2e) (w 0xa601386e5174e 0x115c01384350ee9 0x17ac3ce85e90f46 0xd2a013c029174e))) (q (q (w 0xa5c406402986d2 0x1c546a082b480c7 0x28e683878680ef 0x2642054c3dd0695) (w 0x17ac21d40ad8b4e 0x2e614e8930815f 0x15f205dc87708d1 0x9c1fc801d03be)) (q (w 0x348c1e686028267 0x17433d886f004a 0x251c36e86d300aa 0xb040b6839b08da) (w 0x1e7c3af878711d2 0x1fcc1b94151804e 0x1e743d385010506 0x29cc283846c82ab)))))) (q (q (q (q (q (w 0x19e436e80250732 0x3ec09186290c56 0xa3c0b6857f1102 0xc141b988e90f0e) (w 0x15f42808b8d06ea 0x1364013858702aa 0x961ef879d0f46 0x1404347828302a1)) (q (w 0x1e743d180250f2e 0x54626c8756804b 0x238c1f78b6f11ad 0xf4c013831702ab) (w 0x69631589ac8313 0x4cc3cd84550311 0x161c26c85cb02a2 0x1d22099c0250f32))) (q (q (w 0xe2c1d083390112 0x62629085e482a3 0x267c00681b30982 0x11ac210888b16de) (w 0x188431588310dba 0x546182815107a6 0x14142608823175d 0x2b1400682950366)) (q (w 0xd2c21f888b133e 0x2e2419c82d706f6 0x31540a8812100a2 0xf4c5de8aad01f6) (w 0x743cd8acf060a 0x1d7c0b687a3004e 0x1e742c384d90b96 0x1e6428082830f0e)))) (q (q (q (w 0x17cc0998797004a 0xf9a012c4d91342 0x1e9a099c8e91376 0xdcc2f587870c1a) (w 0x136428089a10506 0x943d180270f3e 0x54647e8a64804b 0x1e7c4dd86070265)) (q (w 0x72637e87748267 0x124c15e80f707ed 0x1e7c27a81c90dd2 0x7243bc879a8393) (w 0x1ac38341c98892 0xe6c0c18c8f0c4e 0x19c27a807302da 0x7243ce406b84b6))) (q (q (w 0x1dd43cf802b00d6 0x281c2a3402b87be 0x2514384892312fe 0x1cd439787310c9a) (w 0x5d432f8295125e 0xfdc15e8a090e92 0x13d43ba80f70892 0x1e740e6c3170f3e)) (q (w 0x1e7c2c3823900d6 0xa241ef8775004e 0x940158563090e 0xae01387a3022e) (w 0xac3cb8be9173d 0xf54617406b88c6 0x3dc22483f109a6 0x1e5c035879d0512))))) (q (q (q (q (w 0xae08b80250056 0x9c01282cd0511 0x1ae01587a7022e 0x1964674827318dd) (w 0x1cc3ce85eb0e4a 0x1ac00782890f36 0x45c01380250eea 0x67a015c02b0f4e)) (q (w 0x19cc40286711062 0xcf43ce89430302 0x2db43d38239001e 0x1e7c01287750f46) (w 0x2f043d3406b804e 0x9c3cf877516da 0x1d7c495806b0f36 0xae01287a30056))) (q (q (w 0x3184210873f111d 0xe6c0b38231052a 0x2db43d382390302 0x1e644dd879f0f46) (w 0x7f614a8c7c80d7 0x327c05080970695 0x332c03287490836 0x2bc0fe86a10c8a)) (q (w 0x4bc006806b0f3a 0x434085812d0256 0x1e9c2cc88870472 0x943ba87a316da) (w 0x12a43cf81171256 0xac3cc84d71376 0xedc242406b804e 0x106c1a5844b012f)))) (q (q (q (w 0xa543ae40a182ee 0x191440286a1130a 0x2843a480650396 0x1a62050c181015e) (w 0x1940b788d90502 0x4d402880928257 0x314095874902e2 0x2843ce82170c7e)) (q (w 0x135c44389bb00d6 0x1e642c384a90b32 0x1e9c11c81810056 0x943ba87a316da) (w 0x9c3cf81171256 0x59c00d8ac480d7 0x34c04980570c06 0x26ec10b863f0196))) (q (q (w 0x1e7c0c087990f2e 0x1ba200dc7750472 0xcdc15e849719c6 0x215c1828087090e) (w 0x8e40c085870036 0x1e9c4d085eb0f3a 0x45c495877516da 0x23200dc0270f3e)) (q (w 0x15fc203840d025e 0x15e2c38857060a 0x1e5c4dd80650125 0x1e7400d874900ae) (w 0x1e9c03589a10bd6 0x24ac0c08b6d0472 0x1e8c0128775022e 0xac3cc80270f3e)))))))) (q (q (q (q (q (q (w 0x3140bc8aaa8037 0x18ac32683ff19f6 0x288c3d386990bd6 0x1d7c07f878706a2) (w 0x108419040578472 0x1ae09489b90c46 0x15c3a480390f35 0x3fc3c380730f3a)) (q (w 0x1dd43cb89bb0ebe 0x2c08e40398f3e 0x11340ab82a71042 0x2e0ba83b70136) (w 0x2144204857f0091 0xd2a043c30b08b6 0xe2c349400b8016 0x1164174847d12fe))) (q (q (w 0x21c005843d132a 0x13d417e80c502ea 0xe42f585990f4e 0x1cc3ce80570e92) (w 0x1e5c4dd80ff0f0e 0x1e8c01287750b0e 0xac3cc80270f3e 0x2e3cd801b0ebe)) (q (w 0x1041b080bd0019 0xd2c19c84fb014a 0x21c23b847108ea 0x103420384d71932) (w 0x2e7c2bf8587060a 0x1cc144403990ae 0x1d7c00580390f3a 0x943ba879b0036)))) (q (q (q (w 0x2db4495400b804e 0x96c144401b822e 0x7ec55780908073 0x5f439a81690c9a) (w 0x186414f84fd045e 0x149c294864f116a 0x8e42d384c30a96 0x1e9c213842f09ea)) (q (w 0x23041984057800a 0x203c44283e3057a 0x2a741c587290e5e 0x30c3cb84d7107a) (w 0x9c3cf84f50792 0x15c00287a70472 0x143d3801b0ebe 0x1e7c01587990016))) (q (q (w 0x943ba87a3004e 0x704062869a8017 0x204c48686e102ea 0xb0427a84c7100a) (w 0x1dd43cf80ff0f0e 0xe6c3ce838f072e 0x15f200dc39f0e92 0x1e7400d87a70212)) (q (w 0xf7c01385870736 0x424039879c8037 0xae1ef857d000a 0xac3d384f512a5) (w 0x1e7c07f87870036 0x1e5a00dc775004e 0x9400d802b9496 0xaa00dc00b0f46))))) (q (q (q (q (w 0x1e9c1e4842b0186 0xae013879f000a 0x1e9c02bcb6d0f0d 0x21e013879f000a) (w 0x2cd400682551675 0x28243a48173164a 0x21c52587971376 0x143d384f5018a)) (q (w 0xac3ce80270f3e 0x1e8c01287750016 0x26c2015c01b0ebe 0x3564399854b1ac2) (w 0x1cec470823911b6 0x169c06186bb0e0a 0x292c3cb890d10ba 0x143d384f50792))) (q (q (w 0x1dd401580270f3e 0xae00587a3004a 0x1ec4c781650e91 0x2cd4528800d052a) (w 0x5cc0748c87027a 0x1ee3cf84f50842 0x169c03d8b1d1539 0x13d43ba8b6d0f0e)) (q (w 0x21e3cf81090f4e 0x1b8c15989db1ad9 0x2a7439a872f0cf6 0x1dd411c85a700f6) (w 0x31408487a70f3e 0x4243d38057010e 0x1d7c3ba87a30f3e 0x1e6c52589bb0036)))) (q (q (q (w 0x9c012800b0056 0x1ee0868b3e80af 0x5c4281840d027a 0x275c028874905d2) (w 0x25641cd8a5511b2 0x1ec09d40878736 0x1d240b8807b827a 0x256452a88d900a2)) (q (w 0x1e741cd808707b6 0x292c3cb89bb00ae 0x6c3af802b0f36 0x1e8c01287750b0e) (w 0x6e00580270f3e 0x161c2cf8bc10be5 0xae00d87990016 0x15e1f986cf15b5))) (q (q (w 0x27e2043c0eb0f31 0x175c60987950b02 0x15c2c18b6d0f0e 0x1e6c00787a7010e) (w 0x1dd4013879f0056 0x1e6452587a3004a 0x251a015c00b0036 0x1e1a02bc06702c6)) (q (w 0x31407b86bb06de 0xaf416283f7109e 0x1084212842d00ae 0x13d42d382a3102e) (w 0x1e643cf800f0f4e 0x1e5c3ba80670736 0x13d41cd8816801f 0x10840aa40578b4e)))))) (q (q (q (q (q (w 0xf4c3cb879f00ae 0xac3af800f0f36 0x1e8c0058a4b0f3a 0x6c3cc8027004a) (w 0x189c62a8128810f 0x21c3d3816d0306 0x1e7c007879b07a6 0x1dd403387a3004e)) (q (w 0x1e5c015875f004a 0x2c00d87991496 0x121c0e6400f8f3a 0x169c52587970392) (w 0x161c5b687870472 0x1e9c01287750f46 0x6c3cc800f040e 0xae013879f0016))) (q (q (w 0xac3af88af0fe1 0x16843d38b6d0f0e 0x1e6400782070b3e 0x1e8c3ba800b0036) (w 0x9401385870f3e 0x3e14f86568017 0x6e0c088d1096d 0x9600d842104dd)) (q (w 0x1b9c40c8425113d 0xae28c85a7102a 0x199c35a842b1a99 0x222a043c66911c2) (w 0x3ec135408d88aa 0x1e1a048c06710b2 0xa5c351409380e6 0x1cc4532409b849a)))) (q (q (q (w 0x2960b087668143 0x2f63ce86430015 0x1d7a061c161020d 0x1ce3cd891f00e6) (w 0x60414e808704c5 0x15b41e480730f0e 0x217c35640878f3e 0x169c04380cb87c6)) (q (w 0x2f4215800b09a2 0x9c3cf87990582 0xa740b6802a810f 0x9c3cf818100ce) (w 0x942f3402b817a 0x2f2012c5a7053a 0x1cc3c340d39a0e 0x1a4433a836a81ff))) (q (q (w 0x1b9c1178819084a 0x4760b685a70cd6 0x474095c92b188d 0x2c26880d301fe) (w 0x34e013879f017a 0x227a08ec12b0015 0x5b411786e71032 0x3fc1e7811d00ce)) (q (w 0x1e7c05e800b09a2 0x3fe0698565004e 0xa24149402b8056 0x134408b802b0f36) (w 0x3fc12d81bb0016 0x1cd466c86ae8057 0x199c30880eb0d6a 0xac3af829d1a3e))))) (q (q (q (q (w 0x34c2b680ff0302 0xae013879f010e 0x21e01585010ee9 0x1dd404382830145) (w 0xa22015c0bd0056 0x5fc0e8877500e6 0x2bc4168812f0696 0x2f401383b309f6)) (q (w 0x161c00584d10b42 0x1ce3cd8797159e 0x105468389c90f0d 0x2f41ef8aad00e6) (w 0x1ce01587970f36 0xd1c0a7838b082d 0x21e3cc842b060a 0x21c1d987cf08bd))) (q (q (w 0x2f423184d1004e 0x2c01587970f36 0x744578407380e6 0xf6402480d70766) (w 0x102420385a10afe 0x161c3cd830500e6 0xac3cb800b09a2 0xd2c16887988093)) (q (w 0xce417483010d7a 0xf2406540738676 0x872043c5a70856 0x5fc1c481d10086) (w 0x1684168834b0a62 0xcc415e80870f32 0x1241d980730b0e 0x134405e802b0f2e)))) (w 0xa38016 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,16979255381),(5,16712073447),(7,1842040971165384750),(8,34155733401252737667211269),(11,92914571714612),(12,139102516093015),(13,126038634221539773659914281),(14,1139537711398584407),(16,4706086068968265568331064403099785),(18,959335446885081129),(19,16711999717),(20,14631403599),(21,136904700829769),(28,101716101103669),(36,136904700829782),(37,7416487435122894905480),(43,4612194980717128286281),(47,62128917127209),(49,1387155418434150425),(52,16911826969),(53,42540427780243015090040092231427325960),(54,21762140573662811898560516),(57,574474001738216467757936910423),(59,1819630174875230240),(61,7932928701997742440584),(64,7859218300090709098629),(66,2535531483601038758157806876155925),(67,563003285574426692),(70,139102651064468),(71,1040457422434017446),(72,4990005140187388196255666880643097),(73,8412152194057900466201),(75,9445746396615486472337),(76,1153060608197533870),(77,454896001514602537),(78,123708816695429),(79,563012082741321769),(80,1909594969065955388),(81,9187519002281701326973),(82,123155503644705),(83,8560226109437932544153),(84,74357276762474696936931475),(85,1040453574142902404),(86,563009330606374944),(87,1139547610023682263),(88,139104932995303),(89,76473413554722350896103596),(91,990895282383364229),(92,8389042201),(93,60479649841184),(94,16711999584),(95,1085494519158989007),(96,12081062043),(97,32988905807892),(106,4169428084751660875808),(108,224857711657009),(112,12147925126),(130,29319845686869884097708052),(131,32988905865236),(132,1139547610023649464),(136,14362542231),(137,62129320009766),(138,15101305038),(140,2474733777227801225469692737691669),(141,139102515781653),(143,25568968729),(153,881516075078474115711304040533),(160,8117549280517546090629),(162,1153060607929073883),(165,10330415394599735599109),(167,70126110207823587592184006),(168,68727060865084),(169,62129320009798),(172,1071983720276877513),(181,9445872508950931792053),(191,1085494517682479270),(195,76473745654667421163258044),(196,3129583),(198,37782141979277040374218805),(199,5111761501465225093724939937620132),(207,1720570778309402660),(210,1950141653927010324),(213,9187509996730573037737),(214,732949363068038787095003955209),(220,126455716831366),(222,8117490733720645304465),(223,1153060609002799278),(225,732878941331265312973060743176),(226,62129319895113),(227,1724947384947802165),(231,101716705206406),(239,1139542662422634677),(242,83021517217877),(243,216057927548972),(248,9335137996365679403184),(249,1387137825576951828),(251,102770058275970783923052564),(255,9445872477612233072813),(259,1139547610023633080),(266,626470506219336877185846263984),(271,8855513641600037798089),(275,1085497268072390820),(276,1783487578738401321),(277,21475221521),(279,4612235513110284541984),(290,34156213124709237045723168),(292,1153060608197492910),(296,31133566511758590756855830),(302,1153060609606721710),(303,126035018141776923609833493),(311,126035128835757662777286697),(312,463918595274252313),(329,136904768676024),(336,4575067281746565644332),(340,9076811512392852299977),(343,1441184868859060241),(344,5132046385135418968484508832571561),(347,68723503661088),(348,175925954453536),(349,1441214007192264721),(356,139100570427539),(357,11953981098307493601284),(359,812186592452325402544458235908),(366,139102516609205),(373,3579060206902842753032),(374,13208377720165357969481),(376,391853301903335431),(379,4169450606049742061616),(381,4169464109700120789036),(383,13134568225872584286281),(390,1013428127551135879),(392,9445872508401713119451),(396,115154243088435036375621705),(397,1720571877619720230),(398,15385071002865149583433),(399,8560226109437932355718),(401,1153058410314768537),(402,348491019459824957854999117344896802300073),(403,14093776392558840594476),(404,1121531562716209305),(410,5111761501162993580274487555162280),(415,1567320846489067604),(416,3210048738393241862164),(417,224306412503116),(422,1121528813736173752),(423,34156213174254881670037540),(426,107606942186589563183054925),(433,1135037413527888044),(434,1121528813467656393),(438,25301033057),(439,15385071001762416369684),(440,1112516666678870180),(441,136901614182424),(443,9445872497405590012092),(449,959367887847833774),(457,1153060608667197628),(465,1153060609606852813),(466,74357719601440902302277839),(467,9445746397716005118153),(470,72846562295392469364818062),(471,8302025743298712567953),(472,9445746397715535339721),(473,132505782591689),(478,968391031363379333),(479,119860794851527),(482,117111143178387),(506,4464621029225822232593),(509,15238334719805224435752),(511,1261048029516038161),(512,218254736023556),(517,1787969185918369801),(519,8302003219252859027591),(521,34155733401264832295149588),(524,1121518367436087494),(525,9445746393866841620625),(526,29319845686869884097691656),(536,70126147164364877029589126),(537,1153058409375146137),(539,9335160511064878801074),(541,1153060607929049303),(545,138003139313814),(546,1139543211977195665),(552,9335178530960543686844),(555,1121522208880844897),(562,136349643374625),(576,9335174023513430991036),(577,1153045214363517088),(584,83573018345605),(588,71636566447461446955114564),(589,1108009218089869447),(590,8597142120531425009812),(597,1387137825308483604),(602,4538250364688819142700),(604,1720561980806963268),(605,1121531562715979828),(608,1071984270166769830),(610,70126147164364328548991125),(635,1139547611433074913),(639,37783433323421443952320585),(653,139104865656919),(658,27716886631),(663,227056735281222),(667,16980287635),(668,12544222866021097775177),(672,4612194978517433884692),(673,563012082740887584),(676,4169401049957139685396),(681,15053106167432971141196),(682,6896712539471997906047565113270292),(683,886449696736189497494751879175),(684,27917778969),(691,626467786025530756280627101897),(695,9335174032860353724600),(702,16980295892),(718,5192893615759762749712890219405481),(724,31133049971391631775154196),(725,1085491219885859022),(728,2693494873281641316369),(729,139103053717710),(731,15385147558008749203476),(735,959382179619250228),(736,8188076124),(738,309517654471344368206515503124),(739,37783101282035264676986933),(744,563012082740985897),(763,2629757),(764,1445673074249859080),(765,216055242866692),(766,34155954870289455863037974),(767,24181209932196912868540424),(768,213858904293420),(769,222652312633348),(770,1031448024021835924),(772,633901773527669425848631042248),(773,125908847075461),(775,563000536660877337),(776,3547445),(777,4612122917624860950560),(778,8389402716),(779,549499633517871174),(782,1139543211977121952),(783,9445818456959310438553),(786,96718234772039365979848708),(789,3547417),(790,1387141674538803220),(791,3350811),(792,8560302670631463428232),(793,3547423),(796,1139533865389334624),(798,11807303344999421444116),(800,3350823),(803,76473450461726246140805320),(804,3481897),(805,34155954870289456265691158),(806,3547433),(808,792366253086224125478687735833),(809,217707194990636),(810,222105241501740),(814,77379554481079565893968025),(817,1333105624627838993),(818,218254266122244),(822,3023129),(823,9445872499604612448308),(829,3547457),(830,1031444175731146949),(831,62129319977001),(832,6247616059698279057990599152410644),(833,3318085),(834,3318087),(836,123709354033348),(837,3318109),(838,131948308340777),(842,3481929),(843,68727597793340),(846,1787975784867209222),(847,4169401049959086194720),(850,139102919499972),(851,762589200042650530362150666244),(852,762589200042650530363560067078),(853,131956831166505),(856,12101573072442572193860),(857,7933005276386017091719),(858,3481957),(859,62129319518233),(860,77380587629366377950486741),(862,68725315903558),(864,9445818456958974943392),(865,2089330854743483207652135108083737),(866,1531274456545263635),(867,1153058410315260105),(868,1013411081496887317),(869,8892362091552025682056),(870,176480005791847),(876,3514721),(881,3449189),(885,905324690909896837),(887,7748727257364504706175880173027400),(888,3481959),(889,6789122479187261702276),(890,123709353959557),(891,1607818055877165076),(892,623997044545875231447554105545),(893,3129403),(894,1950106472306515993),(895,886463599641378489965073776712),(896,4612194980714644938793),(900,3481969),(901,1139511872942538905),(902,74357498236005668240351430),(903,120960574849177),(904,76473819383094721889534152),(905,77380587633869427754893516),(909,1697919189174059056),(910,1139534415078768788),(914,9335174029560744943764),(918,8120664096),(923,626472924366137529570195841224),(927,15385039471619370197028),(931,68727597793372),(933,900803498021822473),(937,77380144857960215047700649),(941,1013427026496004244),(946,1139528367697231896),(953,9445746396066402181280),(955,1261030437329993745),(956,123709488275637),(959,10330352335408188260359),(960,1824004580007124998),(961,74357793388417197140459718),(964,9445818456959310045329),(965,9076811512392852275335),(966,968358042658816132),(967,8388943889),(968,8389001241),(969,76171182117838041390915780),(983,1769943792292634630),(999,75264155693709997171663049),(1006,576944441355415021356473294996),(1007,1603411766384828452),(1013,1540287703248683081),(1014,574473397090807682966138028164),(1015,1139548160517644476),(1018,1031448024424554697),(1019,846777897163497605),(1020,3129469),(1021,8449568166842304110745),(1022,114860497212369227316109380),(1023,3129427),(1024,1040449725516685447),(1025,110511187443849),(1026,3416421),(1027,69218862422775455957721223),(1028,8449626716386238996644),(1029,1441220607819030569),(1031,3383639),(1032,1044961022799651021),(1033,3416445),(1034,563003285909766176),(1036,4612235513113774497824),(1037,118211795525765),(1038,210014909112423),(1039,8892344063958369771656),(1042,99135717629532080812924953),(1043,117107988676740),(1044,139103322218702),(1045,138003474981012),(1047,255041945365640247503338283028),(1048,3383679),(1049,3137917),(1050,68727664771132),(1051,8389361724),(1052,117112082866309),(1053,3407997),(1055,4612194984565821636688),(1056,8121098343),(1057,1044949476249731207),(1058,1153060609405583580),(1060,8120885273),(1062,508963386768490513),(1064,1040455223410835663),(1065,12544348973407935283220),(1066,3121473),(1069,210562986934304),(1072,8187772960),(1074,9445818456958840709280),(1075,1153058407294894249),(1076,1153022667730255912),(1077,1031448024021803156),(1078,1013431976714641553),(1079,3416405),(1080,3579082728200118861844),(1081,8707894651363880632489),(1082,1108009218089869462),(1084,6789145001034830217362),(1085,71637304308265030409142420),(1086,9187564039927511089359),(1087,120410819149972),(1089,66522131365896),(1090,3449173),(1092,1720563081526566934),(1093,120960709206164),(1094,8707894651364685815941),(1096,29319845709414273399390228),(1097,118211795779732),(1098,1013427028241260745),(1099,1720550987703746607),(1100,1139547611097391305),(1101,14765695123),(1102,1153058407294869673),(1104,8120565792),(1105,21475172369),(1106,1153058409979388088),(1107,9445872508951267565728),(1108,117111747322004),(1109,9445818456959310438560),(1110,9076843046387410083975),(1112,1085491220221452497),(1113,9445872508951536042172),(1114,3320765255823988736044),(1115,140754200223928),(1116,103366442524819),(1117,117110136283270),(1118,66528037044241),(1119,1153045214430625937),(1121,9445746396616157560977),(1122,25636511847),(1123,139102516822164),(1124,121510666346702),(1125,14832804046),(1126,101715093651496),(1127,1121528813937500375),(1128,3416373),(1129,9445872508950931939516),(1130,1153060609002676412),(1134,14295408774),(1135,7382368288),(1137,1121518367771648213),(1138,1153060607592603709),(1139,9445818456959444811983),(1141,3383655),(1142,14363033724),(1143,3129395),(1144,1139534415481462938),(1145,10268876934),(1146,123710025162956),(1147,828761849185280148),(1149,62129789599792),(1151,1139548160853287093),(1152,131407076188334),(1153,633901471333153050184327495877),(1154,981901830849675412),(1155,27649343520),(1156,42540184500305487750577539494706733216),(1157,1387176308752285716),(1159,4612185974616915279933),(1161,123154966773793),(1162,3579082729299630096406),(1163,37783433282875301464145940),(1165,123160269340877),(1166,22064667280066536146149396),(1167,1121523864993964185),(1168,117108257235078),(1170,208915598639164),(1171,25703186457),(1172,136901614051380),(1173,136901613223960),(1174,68725651243040),(1176,8389099545),(1177,9187564039927376380049),(1178,7933005276387426435225),(1179,9335137998564702724284),(1180,1121528813736173783),(1181,1135032458007076934),(1182,3449175),(1183,1139537163924217958),(1184,1153060607929016465),(1186,3449161),(1188,29319845686892427106058248),(1189,3579028678406714949640),(1190,70126184003803232857030790),(1191,1153060609002676285),(1192,68725315903513),(1194,6789122479188067106948),(1195,175929444081689),(1197,1855551774141546556),(1198,544994935452770372),(1199,8560226112736668975239),(1200,1135037413527748783),(1201,9335097462319832735945),(1202,9335097462319832735908),(1203,16980091054),(1204,13134545706772720951337),(1205,77380144799410672321093833),(1208,228704928890912),(1210,3514711),(1211,11363577184513824161817),(1216,208915598770268),(1219,131956697178221),(1220,270245118056071188),(1221,12987016787981905764384),(1222,633901471333153050184327495884),(1226,1108009218089869510),(1227,47833453633544),(1229,3514697),(1233,8560320698775009263749),(1239,136901614182452),(1240,37782363340203724858834988),(1242,1531274456545517588),(1244,27808430103891370167140360),(1245,125357748035653),(1250,99136086609449551411879961),(1254,1711436584052219964),(1256,74357830281905344559308966),(1262,851279296895164548),(1263,563006584109310025),(1266,2695449),(1268,1121531562514907305),(1273,14362534021),(1281,136904834842696),(1282,1121520013615693848),(1286,34155733486834876428845064),(1288,47834460495897),(1290,1024121),(1292,9335137992517052792977),(1294,1080990368634101844),(1296,1022420481855627428),(1297,12101573059248096747537),(1298,1022418282630906004),(1300,77380144857962415681773744),(1302,33249260523574189116170278),(1303,8560329696077853819015),(1305,131951059410985),(1307,13134644792563942072388),(1308,1612345298226036774),(1310,1153058409174081720),(1312,1130533264211607716),(1313,141304223629408),(1314,1112492474402766900),(1315,140754200363223),(1316,1121528813467541688),(1319,1612345298024800335),(1324,981902929958609095),(1328,10268876852),(1329,25636487259),(1330,1711436585461653564),(1334,53332421550112),(1335,1261054627055607827),(1336,544961945942654984),(1339,436899747094331412),(1342,4575211414528975290444),(1344,120960574963893),(1345,139102516822197),(1347,1139527817807634633),(1348,31133418915284153847250952),(1354,2064505),(1358,1711436585461653596),(1359,210014908588079),(1362,193520556802073),(1368,1612345298024325127),(1371,544953148775776276),(1372,544953148775759880),(1373,544953148775776264),(1377,250091091644622525645818544165),(1378,6510051381),(1379,1612345298225651719),(1383,1040449725718405270),(1386,25636487227),(1388,1139547611097309365),(1389,8412674679794329354372),(1390,222105241526313),(1391,216195324652552200),(1397,15680241429890661425200),(1399,8560329699926614810760),(1401,1026937826452086931),(1403,138544975421525),(1408,66526963794000),(1410,123709085523984),(1412,563012083076882480),(1413,1139547611433017528),(1415,1035950524204638342),(1417,9335178533710866424028),(1419,9445872513900143747292),(1424,1603411766250586180),(1426,6789217058628868120709),(1427,828750302635237509),(1428,1139547611097391288),(1429,1121531562515046584),(1430,9187514494832574906515),(1431,4169428084752466444320),(1432,250093207781356229803358027796),(1433,7932928701997742358663),(1434,828750302635262087),(1444,9482761497897642754249),(1445,1108003720128938134),(1447,207266130042959),(1448,1842020078028251140),(1451,120960574963781),(1452,120960709206212),(1454,1031445275242807497),(1457,9445872506202488479932),(1458,77380144848956865694474416),(1459,762659319474213650280250245124),(1461,8389599342),(1462,563012082606710825),(1463,120960574963845),(1466,9445818456959444811977),(1467,120960574890117),(1469,8120565777),(1470,8120508433),(1472,70126147096801536703266948),(1475,1031441426750709908),(1479,1139548161390158005),(1482,1108003719927685270),(1488,117112082899092),(1492,21475229721),(1495,1080994217999245484),(1496,1121518367436087431),(1497,9335137996365948010660),(1498,34156213174253781957345348),(1501,9335137999112780685444),(1502,1139528917520589001),(1503,139102516822169),(1504,139102651064473),(1505,8892375592454497796232),(1507,1153060607593439420),(1508,9445872500153832145056),(1509,8449622213886123122823),(1510,68727597834343),(1511,21475328025),(1512,1031445275242733716),(1513,8449599694788474871961),(1514,1153045214430625945),(1516,1031441426146295955),(1520,1657386792661884945),(1521,1135039063399170237),(1523,1657386792661942313),(1524,141303352131709),(1525,1040449724912705683),(1526,60479649742880),(1528,120960709206169),(1529,1139543212245655733),(1533,1031445275377049801),(1536,131407076245681),(1537,8892375602350102446216),(1538,1031441426146336915),(1540,1013411081497002132),(1541,9335137994716412084412),(1542,1153060607593504956),(1543,8560320698774204096645),(1547,3088506),(1549,9187523500931043066009),(1550,1441220606745288729),(1552,1121528813937500344),(1554,7261914757906635710466344683380773),(1556,108209708004949294739423238),(1559,123709689569481),(1564,950360688592978068),(1565,1031442526463664276),(1566,1153058408234393753),(1567,210015110439015),(1576,1153045214430617760),(1579,954875284611965093),(1581,1139534415213011092),(1585,4464494909193460293657),(1586,11363649242107861958661),(1587,140754468692149),(1591,1153060606586691772),(1601,12618036865013211799574),(1602,7464233777429512374122667938791500),(1603,7932928713543084351635),(1605,210014304886863),(1610,122060220211335),(1612,1040455223679312073),(1613,188022327492633),(1615,123709689569425),(1617,193520556679200),(1618,1139547611097530583),(1619,136904768421990),(1620,2140029502325107515398),(1625,11363649242107862130708),(1634,990909029500002437),(1636,3088509),(1640,13577312601639481843760),(1641,227057540669543),(1642,10330559516384411435016),(1643,1121522215726686392),(1645,31133566511758590756855849),(1646,12101528030949210136644),(1650,8120565785),(1651,11879260185),(1652,1139534415213011140),(1653,1139534415213011077),(1654,227056064061513),(1655,62129319977008),(1658,107598198429891477224464425),(1660,1112492474403037348),(1664,139104798548121),(1667,8389402677),(1668,162179173105668),(1672,563010433473765449),(1674,563012082741321798),(1675,15384967400829514850329),(1682,210014909030479),(1683,126034243319974085320417305),(1684,175930249486361),(1690,12101424440460393652249),(1692,175929444237353),(1693,1153060608667254845),(1694,175929444237357),(1696,222105442885678),(1697,1612356293946564646),(1698,14094924823110485860390),(1701,13577312588992682000429),(1707,9335137992514435580052),(1710,1603338098971279396),(1715,8855247886883912065045),(1717,1387164214124453908),(1718,13134644792563807584292),(1721,108209708004950944006864902)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692155 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e64454801f104d 0x11418086bd0696 0x134403980a305d2 0xac3cb83b30092) (w 0x20c437740a38016 0xe2c23386d1101e 0x21c17482c7029e 0x1e6421583c90d7a)) (q (w 0x1302043c7970f3e 0x1e40d983390aa2 0x3dc07583090512 0x20e444d83f1001a) (w 0x1b1c26885a10882 0xf543cb800b0b0e 0x10441a380870197 0x9c26884a90146))) (q (q (w 0x12405e800b0056 0x32e01580ca8147 0x73c0da89610ab9 0x5fc039804303a2) (w 0x32c22e83b30a62 0x9c2c385a11236 0x16e405e846309a2 0xfe4005802b0f2e)) (q (w 0x1172021c0a30092 0x2f423180270f9e 0x2c01587970766 0x10c051804907f2) (w 0x10441a3808680e7 0xac024804300e6 0x2c26880270952 0x2c43d34027817a)))) (q (q (q (w 0x2dba005c00b004e 0x17dc60e40279196 0x10e68387708057 0x2b6a024c44f117d) (w 0x3d40064027804e 0xbea039c08d0a6e 0x10ac30a40878536 0x2600484908147)) (q (w 0x2c622386090909 0x2aa05ec78d0155 0x21fa055c0bd0216 0x22b451740bd87aa) (w 0x3a459289548197 0x5c43c38285190e 0x160c1f6887a81a7 0x25e0ba809681af))) (q (q (w 0x2fa2074c1751185 0xa5c4c440ff88c6 0x4ae4148484823b 0x2992054c2570151) (w 0x1e82097cc3f1066 0x1e8c0058927103a 0x29a0aac7a70b4e 0x1d7c0bec08b0096)) (q (w 0xdcc433847508ee 0x5563cb84ef02aa 0x11d419c82e91275 0x22740d58079194e) (w 0x343cb828309de 0xa0c14a87f71172 0x1e9c0aa829d0f0e 0x2a1c38941558f46))))) (q (q (q (q (w 0x1e64223817f96ba 0x15d42c4879b000a 0x1e5c277859b0ae2 0x22aa0aac1550bd6) (w 0x111c1f885d9028e 0x300c28782e68307 0x1c03c8b13162e 0xdfc484831508e6)) (q (w 0x15cc2ba81830562 0x2c652859b0ae2 0x60e2f78a4909d6 0x127c0ed82230159) (w 0x1e1c0c187a709e6 0x1342758c03113a 0x5542f78079103e 0x15840e984a2809b))) (q (q (w 0xee452482e7009a 0x1c2f7859b0ae6 0x55427580791806 0x158410d8900809b) (w 0x134169835f1206 0x2c03c8c03103e 0x60c1dc85ef09d6 0x71c2ef404d82aa)) (q (w 0x1e9c44e87870b4e 0x13cc0aa85ef0306 0x7643a98b650a42 0x2c0268b0f103e) (w 0x13ac2f788cf1492 0x764514404d82aa 0xdfc1c2814f103e 0xd2a056c3b9068a)))) (q (q (q (w 0x57c24284830b3a 0x292405683b9009a 0x1360aa84eb0bde 0x86c0f4851f16c9) (w 0x53c4c68901015b 0x764601414f8772 0x6d61dc855f1206 0x1b2c0da80ad0a79)) (q (w 0x2c3c1bf889500f2 0x166c52383250aea 0x2c5248183009a 0x1e5c0aa85ef09d6) (w 0xe2c15e8bb4809b 0x29e04580a7066e 0x13d468a82e90ebe 0x1e7c29184ef0912))) (q (q (w 0x2b63cb800b0f42 0x2b437c83731655 0x2b629f87970b72 0x5141d883a70695) (w 0x2b43d385eb088e 0x1d92026c797009a 0x17ac219859b0b12 0x345417480a6815b)) (q (w 0x29e291848909ea 0xeec3a481651099 0x5cc14384ef02fa 0x1e7a0a2c7a7053a) (w 0x5143c381ab014e 0x29e3cb87a709de 0x29c0a2c00b0f41 0x13bc02680ad0ebe)))))) (q (q (q (q (q (w 0x2f3a026ca050f2e 0x2b614e80a78d9a 0x5563d182bb0e91 0xb543fa8c2f0675) (w 0x204c4d88a9c82fb 0xf2408c85408307 0xd3a08cc5a70856 0x61611a84f9030a)) (q (w 0xca44a680070fd9 0x2c1f985751006 0x6ae60282d509c6 0x25a0dac5891329) (w 0x11545bb4097889a 0x71e22c834a8383 0x165a0e4c43f0621 0xbbc1fd41cd86da))) (q (q (w 0x7461b482f8839f 0x1e1a07bc0f70f0d 0x116c43e41d38ef2 0x7ee12a878683b3) (w 0x14e20fecced120d 0x5942a1420390de 0x86612d8258842f 0x1e1a10dc2770f0d)) (q (w 0x9e43c3421d84f6 0x3c607887868443 0x1e1a118c27d0f0d 0x3cc3c3424b84fe) (w 0x37606e878681e7 0x1e1a072c0e50f0d 0x9cc3c340ed81da 0x3e607c878684ab)))) (q (q (q (w 0x1e1a0c9c1930f0d 0x6543c3425384a6 0x66e0cd8786832b 0x67212bc25b0515) (w 0x96c0d1419d84b6 0x96615587868347 0x1e1a060c25b0181 0x23dc3c341ff83fe)) (q (w 0x9ae510878684c7 0x1e1a136ca250f0d 0x2b643c342739506 0x9de579878684eb) (w 0x1e1a13cc3830f0d 0x3843c3427b97a6 0x9f65c7878681c3 0x2e0213fcc3d0f0d))) (q (q (w 0xef43c3428184b6 0xa165f987868507 0x1e1a144cc670f0d 0x2c943c3428b9836) (w 0xa8e45d8786851f 0x1e1a152ccf90f0d 0x355c3c342a791fe 0xac612d8d668557)) (q (w 0x1e1a162c70b0f0d 0xb743c342c79172 0xb261648786859b 0x1e1a16bcc0f0f0d) (w 0x5ac3c342db911a 0x7612d801c82d7 0x1e1a0efc1df0f0d 0x1f743c342dd923e))))) (q (q (q (q (w 0xbee12d89dc85cf 0x1e1a17ec3c50f0d 0x96c19a43018862 0x8612d80208613) (w 0x1e1a188cc390f0d 0x96c0994321926a 0x96e19187868267 0x1e1a06bc0d70f0d)) (q (w 0x15b44bb43239502 0x54009832587ce 0x1f0c00587be8653 0x67c1aa8ac2865b) (w 0x1ffc38c880510de 0x14a429385e30ac6 0xcd638b88310bca 0xcf624485230dfd))) (q (q (w 0xd1e19680050f95 0x2e1a15bc23d056d 0x11415183010afe 0xa8e17e83310676) (w 0x129a007c299001d 0xfdc2bf80ef05f6 0x32643d040ef87de 0xf4c42887a085f7)) (q (w 0xc0417d834a8603 0x225217dc3d3112a 0x2964206430187a6 0x43e3c5810f10ea) (w 0x103a1a7c78b0019 0x331406f800d021a 0xa540aa43518602 0x28dc27987a70bb6)))) (q (q (q (w 0x20143cf87a312ba 0x164439187190cf6 0x101443685710f4a 0xaf4180840f0ebe) (w 0xd442c483d307de 0xd2a0aacbfb05f6 0x50c2a7841f075a 0xee45ba847d0672)) (q (w 0x1014020804702aa 0xc041e98307081e 0x38c5bb800d0ae2 0xf4c1a880e3021e) (w 0x11e224888b0602 0x24dc6758bbb19d1 0x143d3410f808e 0x50e10f8158800b))) (q (q (w 0x8720aac5ef04fd 0x60439f42fb8aee 0x234443781f68603 0x4ae360812a83ef) (w 0xb4c28584df0941 0xd4611c8cd085a7 0xcea029c05314e1 0x96a1a9c4df0766)) (q (w 0x12d21aac92905f6 0xe5c418881d15aa 0x1b7c1168235071e 0xb0417f82f7176a) (w 0x127217bc5230912 0x32121aac3550aea 0x59c59742ed85da 0xe8411d88fa86bb))))))) (q (q (q (q (q (q (w 0x174c28e43618a46 0xdb60fd822086d7 0x2e1a1b9ca610279 0x824017437581d6) (w 0x202017c199094e 0xc0c006825713e6 0xb54199833b09c6 0xf4c60288030ff6)) (q (w 0xb6c1b582308103 0x2f4401780810336 0xd141818921001a 0x137c199857f0b06) (w 0xb5460288030676 0xb5438783d51192 0xecc1ad851c805f 0xb5440488730322))) (q (q (w 0x20601783d50afe 0xf4c07581ab0f49 0xfd43a840818102 0x2c043be87d30faa) (w 0xeac1bc83090333 0x10841ac834b0752 0xf540178c2f0716 0x20616a870f0102)) (q (w 0x21cc19b835b077d 0xf542bf82d509ce 0x66e0178c051006 0x15fc19b8963077d) (w 0xd6c07784508413 0xf542bd834b0b66 0x3be07785da85b7 0x3ba184c5230489)))) (q (q (q (w 0x1c6a077c57b08aa 0x1f343a785910476 0x13cc3d280190ef6 0x137c16d83ab01de) (w 0xb54040820909c6 0xbc1c5880307a6 0x2060cd8c0507aa 0x10841c5816f0611)) (q (w 0x1d6411d87e30fae 0x662077c7850fce 0x133407784210716 0xea41d58379066e) (w 0x3c41ac81ab0696 0x30bc0cd808104f6 0xf541e98803005e 0xbe1ba8c0505aa))) (q (q (w 0x20c00f8021170d 0x2f0c1a5402185aa 0xa0400682d300f2 0x182c44d857f07aa) (w 0x20626f82d507de 0xa0400683a9100d 0x137c16a83d70696 0xd2c1d4895e81df)) (q (w 0x3bc4138b868333 0x20422984410332 0xd4a077c2d509be 0x20422080ef0042) (w 0x32010c4df05aa 0x2f42bf819905ae 0x137c07b88a9170e 0x8616a802105fa))))) (q (q (q (q (w 0xd2a040c1030f35 0x14d42ae40ef87aa 0x38e0718bd88333 0x66e40788311111) (w 0x30ec14180e50019 0x20c4291888881cb 0x6ae0918621101e 0x328c3a08a6314f9)) (q (w 0xff448a86d112ea 0x66e32585230336 0x1c72104c8650695 0x32a211dc61d0262) (w 0xa5c316403f807e 0x151c0fc82b284f7 0x3441ff4281846a 0x25407981568507))) (q (q (w 0xaf40bc8324812b 0x3ce06884a10946 0x16240da849b0625 0x6d615c872c82af) (w 0x83654f820d1a85 0x2f8215cc5ed16e9 0xd240ab42d38cda 0x9640c341578016)) (q (w 0xb5e27182dc830f 0xb6e271858909ed 0x16942b18b210bb5 0xc260b988a685fb) (w 0xc962f682590bb9 0x10da199c44b11a5 0xe92060c8f10182 0x31bc388434986fa)))) (q (q (q (w 0xd4e22383770bb2 0x1de0a5860300ed 0x148c47588311a89 0x7e00f88928297) (w 0x20da1acc22d007d 0x2bdc3cc435b8842 0xdd64c087a686d7 0xde643788130ff9)) (q (w 0xdfe3cc80030f35 0x6361e4829d0319 0x4a42568aeb0c4d 0x8e40338413123a) (w 0x7843ba438182da 0x6560ca877483c3 0x8721c1c5830441 0xdb20fdc0dd03f6))) (q (q (w 0xe0c20640dd81ba 0x4e60868139008a 0x1dd21b6c9e90ee9 0x7143d0407580ea) (w 0x42c59643838016 0x3ac56d43858016 0x1e7c01787968713 0x1343808774871f)) (q (w 0xe5e075875a809b 0x320eec1dd0ee9 0x6b4538439997d6 0x15146698702835b) (w 0xe7e291839b09ea 0x244a052c1670149 0x144419243a182ce 0x235447a43a5889e)))))) (q (q (q (q (q (w 0xe9e12c84450bda 0x15f2199c5ed0665 0x1dd21d5c79b0032 0x24fc1a343ad89da) (w 0xc962278324868f 0x85a10ac0470429 0x8441064217847a 0x8462d38896841b)) (q (w 0x1cda0b2c165056d 0x33c19442b7808e 0xec624485568653 0x168c143c2870ee9) (w 0xbfc2dd825e8767 0x1dd400b848904a2 0x1afc3788695184a 0x1aec4028d5d0b52))) (q (q (w 0xb0400283c91906 0x9462758774802f 0x1dd2123c2470ee9 0x13bc3ba425f89ca) (w 0xeee2708774876f 0x1dd21dec4cf0ee9 0x13543ba43bf89ce 0xf1626d87748783)) (q (w 0x1dd2121c2430ee9 0x2243ba42418482 0x22e04587748113 0x1dd203fc07f0ee9) (w 0x1c43ba407d80fa 0x1e603c877480e3 0x1dd20c9c1930ee9 0x6c43ba41af835e)))) (q (q (q (w 0x6ce0d987748363 0x1dd20c8c1910ee9 0x20c3ba4197832e 0x75e0eb87748107) (w 0x1dd20eac1d50ee9 0x76c3ba43cd935e 0x6de0dd81b683b7 0x6720d0c1bb0341)) (q (w 0x6ec146419d8376 0xf3e0dd84f0851b 0x95a01cc1bb0071 0x140cd41bb8376) (w 0x95e0ca84a48337 0x129425082050339 0xf5614385a0840b 0x22c19b43d78b12))) (q (q (w 0xa1c1288c2087b3 0xf8e2f7859e87bb 0x33521f3c3b915dd 0x180a1f6cac7006a) (w 0x7ba1f8c7810d8a 0xd1a123c2470486 0x1e9c1fc801d0032 0x7614d8d3c8033)) (q (w 0xc7a1a3c70d08f9 0x122c10f837d0196 0xc142c58159099a 0x31c12782668197) (w 0xdc01e8124843f 0x166c1e78286806f 0xf5a01ec00b0b3e 0x30ec3dd426784be))))) (q (q (q (q (w 0x268a18fc0c501a2 0x65e1de848b032e 0xdf618380411695 0xf5e1db83cd0b41) (w 0x168a16fc2df1125 0x24a412d80f106aa 0x3b40c9824a86ab 0x8162bf820481db)) (q (w 0x3294594803904a1 0x1160228b4a87eb 0x11200fc023003d 0x1d447940238082) (w 0x772020c1370276 0x32022c1e10372 0x1d403f81d703f6 0x28635a80a08373))) (q (q (w 0x15ba0ebc3b70b41 0x8141f743fb84a2 0x2742102c4e305aa 0x315a1fec3c10362) (w 0x91c2508bb303e2 0x22cc58b82910af2 0x239a148c3bb0a12 0x12642af43bb88b6)) (q (w 0x90c26084870ab6 0xf040d8853307fa 0xa5415e8c6287ff 0x101606888b30d02) (w 0x1e7c2798d3b1a4d 0x21bc40284050266 0x165439187190c22 0x672099c7970ebe)))) (q (q (q (w 0x1b041a54405805a 0x1b043b98208880f 0x64428682268413 0x14540c884a2844f) (w 0x1d403f800c8323 0x36606c83428813 0x1d7a0fac1f51a95 0x8ac329440f82da)) (q (w 0x29bc080840100da 0x34431e80630652 0x8ae0b9837280db 0x21bc40989cd10a5) (w 0xb641cc43298856 0x6cc18283c507b2 0x2f8c125408f811e 0x128c25284c506be))) (q (q (w 0x6ce24583bd032a 0xde210dc2530435 0x1e7a16cc4f3057a 0x5c40de430599ea) (w 0x6ec5938748837b 0x34e4472854686e7 0x9ac26243798472 0x1c403e800c84d7)) (q (w 0x180c6a086a680e3 0x2ae408080fd00ba 0x184433d863d156e 0x18921ccc5970e46) (w 0x1c8c33d8ab701fa 0x4a4080805d0b2e 0x165c391862b156e 0xf4c0788ba080bb)))))))) (q (q (q (q (q (q (q (w 0x56c05a813e81fb 0x93408e40b582ba 0x237c1c880d8823b 0x474083808717da) (w 0x3660a287a4810f 0x1e84291816717d9 0x1e8c1cd87a50016 0x10a42118086820f)) (q (w 0xf52043c16d01a2 0x1e5c3af811d876e 0x21c3d28589027f 0x22d2043c7a3020e) (w 0xa5414d88d50052 0x82c14a8297181a 0x3292014cac5037e 0x56e3d2810784a2))) (q (q (w 0x18cc05a4087810e 0xc9c46f8743041e 0x2fb205ac1e30a5a 0x291a0aec38d0a56) (w 0x21c3cc420f84a2 0x1b740d28b4a810f 0xe6c34f846d05d2 0x1d7c15e85890f2e)) (q (w 0x2f043af816d1782 0x7ac0f680b2834b 0xdec1a584370432 0xedc183848d0672) (w 0x1e8c0d28bbd17f6 0x1cc44d80c50046 0x21c4718b591116 0x1e940ad85890016)))) (q (q (q (w 0xef425140238842 0x21e68387a680e7 0x1bdc4b440238046 0xe6c06a40b38302) (w 0x142407940d58472 0x672079c48b0992 0x108c014415b855a 0xa621085e90852)) (q (w 0x8e06c868d0045 0x15e45d984050941 0xfd43d3419d962e 0x7ae68387a50046) (w 0x7ac0f6cbf10f31 0x14240ce41eb8842 0x2bda0cec5e909ba 0x1e9401181eb0052))) (q (q (w 0x8240a3810e8047 0xa63e887bd18b6 0xb8c062894f0165 0x2d644458b6f057a) (w 0x7a40ce889907a6 0x16c20f5c5e9037e 0x35044a0874d02d2 0x7ac3dd87a90ec6)) (q (w 0xa40c0820b1132 0x17a40df81e9033a 0x1e842f481ed041e 0xe445b40298016) (w 0x148c05288de83d7 0x7ac2f587d50472 0x2960f6800b0f42 0x162412f84f70f39))))) (q (q (q (q (w 0x7ac15b879c83d7 0xa40528799041f 0x10842dc833f0d16 0x30c3b340298046) (w 0x30c3b440a5853a 0xa7405289390433 0x5d43318754849b 0x17bc10486490f62)) (q (w 0x9a43e9866706ca 0x31412681810166 0x2c5ac888b057a 0x25ac0ab40b3853a) (w 0x19dc5d4424d8bde 0x8dc03081cb0c92 0x9341a580970e9a 0x7642f787bd0302))) (q (q (w 0x2cc3dd87631272 0x2f5412685aa8167 0x1eec15bc1d90bde 0x233c3ce42e397e2) (w 0xb8c059832784a2 0x29605287a68167 0x1db210cc29d0431 0x30c3b542e38186)) (q (w 0xa7410c82e3025e 0x116c22c867d0433 0x2d6444580c5014a 0x2963d3800b11c6) (w 0xcb43b180ad0f81 0x2963d380b3014a 0x8c210802903da 0x48468b86228053)))) (q (q (q (w 0x6042d840b381a2 0x1d843b487450243 0xc4c22180fb0166 0xd9c15e82e5000e) (w 0x12143a5815f0292 0x25c2ea829517aa 0xd2c28788d5076a 0x24e40ec80af020e)) (q (w 0xf7c2f488990f3a 0xb4c14140078016 0x526011879c8167 0x29020f6c0390211) (w 0xe8c1ab8bc902b6 0xd2c01e809d0a26 0x5cc5ea865d185e 0x2bc084858903da))) (q (q (w 0x2cc3a4403d8bd6 0x148c3af8797013b 0xf414383b70f46 0x4242f584f701d2) (w 0x10843d080070292 0xa42c4800b0046 0xa742d38860800f 0xd2c1da848502be)) (q (w 0x8e0ec85ef049a 0x17443b640af8842 0x2f3c03385f88167 0x3a605387b302c2) (w 0x344074803919ad 0x1e42074c29d0166 0x3a43b587e10472 0x34410c40e98016)))))) (q (q (q (q (q (w 0x1f820adc29d0166 0x3a40ad87d916da 0x1c3d380af0016 0x1e8a014c1490052) (w 0x2c3d0829d0ba2 0x1e9c0148421056e 0x272014c149000e 0x2760ab8797193e)) (q (w 0x2be14e89310ed9 0x2bc053c0a70ebd 0x24c43b540af853a 0x8c14e800b015e) (w 0x1bac35986f28047 0x102403d40af8116 0x5cc14380af070a 0x1e9c0a480290046))) (q (q (w 0x2cca003c421000e 0x37c00684770812 0x238c4458b6f0b3e 0x8e143858907a6) (w 0x43c2f681470411 0x1c3d2402998b6 0xa0c4f28a22800f 0x4ac458847e80f7)) (q (w 0x37e2918bec815f 0x3a61c6885b1a49 0x4ae068816d14ed 0x234443789b51965) (w 0x56e2d389168293 0x85208fc11f1249 0x17b421d81f114b2 0x47e14e811e83e3)))) (q (q (q (w 0x1b4c29682031169 0xa6c14b815d0aca 0x170453684690176 0xd1a05dc167158a) (w 0x5762c5830b08b6 0xa7449288551015 0xf9464585548407 0x854176876a842b)) (q (w 0x1c241f285690796 0x18ac43788eb1062 0x1b7436986d10dae 0xe6c448846f057e) (w 0xe6c068816d1662 0x86605d876a842b 0x8a210ac60f0429 0xbcc41886650df6))) (q (q (w 0x262c1228a0d0da2 0x334063839b00ce 0x28743df854902c6 0x1d8c3e087a90016) (w 0x18dc0c589768453 0xf941f881f50ada 0x184443781f70e12 0x1b7436986d700aa)) (q (w 0x262c20e82c10586 0x1f6202ac39b1122 0x2c3f087e500ae 0x62e1cf879e80af) (w 0x115406281a507dd 0x2c3f083d3118e 0x7d612f859a834b 0x1efc0d285f300ae))))) (q (q (q (q (w 0x162400587e1042a 0x2d5c358405788c6 0x2d2c5ca82e90b66 0x41436a80fb128a) (w 0x58c1e9839b1316 0x1e942c480070f32 0x3140468798820b 0x5b402a408d820a)) (q (w 0x1e8c003808d01a2 0x1e8c0c587a680ab 0x15c02a85f303ea 0x118c3d28589000e) (w 0x15e56a803e80ab 0x1dac3b6839b06b9 0x1c3d2800b00aa 0x23607a82de80ab))) (q (q (w 0xe6c2c481630121 0x21c43cc409187a6 0x3ec174840d078e 0x18ac4a28125138a) (w 0x19c23386dd0daa 0x8a406885890736 0x1543af87a30122 0x1563cb87a5000e)) (q (w 0x1ec04e80490e91 0x1e644dd85eb0a46 0x83c0f581450f3a 0x1e8c3d280550ebe) (w 0x1e8414e80a68093 0xc6441f40558016 0x1ee29184f5153a 0x1db202ac0550f4d)))) (q (q (q (w 0x1c3d38055023e 0x1263cb80490f4a 0x51202ac11f0f4d 0x1e8c3d280918d6e) (w 0x80c3d340498092 0x126024875e813b 0xd740a240a79782 0x1e9400380f58736)) (q (w 0x1f8405d87c0820b 0x2c00380a7020a 0x341c3f440a78f4a 0x1e9400380a701ea) (w 0x248409e40a78f3a 0x8c23884791762 0x102414385890b3e 0x1b242e24023870a))) (q (q (w 0x1f6416084f50b8e 0x1e7a07ac29d0f7e 0x2c3d180f500f6 0x1e9c1c2840904ce) (w 0x8c2c482871616 0x1243d28007014e 0x17c3ce40238f2e 0xf6227803c8093)) (q (w 0x19c4381844f06f1 0x27429185eb0a4a 0x1e940118049028a 0x8e3cb87a3000e) (w 0x1261db85f3148d 0x159c52c837b0831 0xb545fd86a50b66 0xd6202fc3d3150e))))))) (q (q (q (q (q (q (w 0x33bc0a98113052e 0x17c3cf8185158a 0x2c3d08523076e 0x17c095879880bf) (w 0x1624003813f0f3a 0x12401183170f4a 0x18c2024c7a50046 0xfa415e87490112)) (q (w 0xaec06882650ada 0x221439a86110cf6 0x1e9c14e89250e5e 0x1d7c3cc83b709ee) (w 0x16240038049008e 0x1263d180230f4a 0x1aaa02fc5b70ab1 0x1ee3d280490016))) (q (q (w 0x1c1419e8a4f17cd 0x27624485230dda 0x122053c6b70f41 0x2ca048c7a50122) (w 0x1dac16d8771053a 0x52404e40b38016 0x79c32986870d3a 0x61451681a70352)) (q (w 0x1d8c05987690136 0x1dac3b38523008e 0x2c00382390122 0x1e940118049062e) (w 0x17a048c07b07f2 0x1f5416d87a7053a 0x1e9c14e815a80bf 0x17c3ed818103da)))) (q (q (q (w 0x1f5402387c10562 0x12400380910eda 0x12603d87a50046 0x47201ec03d0f49) (w 0xb6c3ce405f8b12 0x1ee3d1867f0f4e 0x1ec048c29d0ba1 0x12402f81450f46)) (q (w 0x51203dc7a50046 0x1e9a04dc05f0cfe 0x1e7c3ce8b6d007a 0x12403d809b00be) (w 0x8e3d187a50046 0x24e408380870f39 0x12605d87c4807b 0xf426e80390525))) (q (q (w 0x1e9c14e8814807b 0x1d7c193810702da 0x1e941fa802280bf 0x156003805500f7) (w 0xf7c3d284490149 0x2765ca89048137 0x1ee02a807b0085 0x1ec3b380290135)) (q (w 0x1d8a03dc02300aa 0x101a04dc7610432 0x55c2f7809702ea 0x198c3a2809b0ece) (w 0x1d8c67a86e90c9a 0x1d843b4818100f6 0xf402f80550ed6 0x8c3d2800b000e))))) (q (q (q (q (w 0x169c14e8834807b 0x226400380550ee2 0xf63d28023007a 0x341c3f280490f6d) (w 0xa1c12885a08093 0x2f0404340558b12 0x59c180897080bf 0x1ee3d887bf0fb2)) (q (w 0x1ec3cb80bb0f31 0x1540058ca509ba 0x2c024405580be 0x1e72024c05500be) (w 0x17e024805587ba 0xf8c09681310139 0x16240ab85ef0412 0x20a203dc79d07a6))) (q (q (w 0x1d243c481770836 0x33d4374864d0cc6 0x1e5c3cc879f0302 0x329426e81450f3a) (w 0x24e418240978bd2 0x1e640a2879d0f2e 0xa74492872f0dc6 0x12403d80970f4e)) (q (w 0x2264043404980be 0x15602a805f8092 0x24e43cf826f1075 0x1e9c14e80550f3a) (w 0xf4024889900be 0x1e00387a50046 0x30fc39e893d1935 0x122c03940238792)))) (q (q (q (w 0x1941ce8a88807b 0x15d40bf404982de 0xeca02ac59b0ae2 0x1e6a02fc5f3076e) (w 0xedc02a4065800e 0x1ee0e2879a80e7 0x76a04bc1c50f2d 0x26e12f82490482)) (q (w 0x40c0d5811b0335 0x1c3cd879d02da 0xfbc2bf8792813b 0x1e9a052c2d50676) (w 0x2763d28145013a 0x33741e880150bf5 0x73c4a287eb0c76 0xcc36886d5101e))) (q (q (w 0xe6c177894b08da 0x1d7c680813e802b 0x1e943cd8145038a 0x1dc2019c007013a) (w 0x542fe405f80be 0xcc0b3805f0f6e 0x1e6c0a2809d0f3a 0x81200ac0070f4a)) (q (w 0x19fc3ce403396ee 0x1e6200ac01501b2 0x1c476405f800a 0x2c200ac7a3002a) (w 0x26a04ec353028e 0x1a241e1849f00e2 0x211462884850746 0x51c0d785710aea)))))) (q (q (q (q (q (w 0x274240809903ea 0x14dc2f5844f00e6 0x265a038c72511ba 0x3ac01c407385de) (w 0x1e9c103872500e2 0x1e6c00280150f32 0x3200ac7a5000e 0x232a038c08300f2)) (q (w 0x29419b894d0606 0x2c16a80e300e2 0xe544a44079876e 0x341c00a4083885a) (w 0x4bc3cf40998f3a 0x2761c7875e8137 0x1c3cd83830f2d 0x26c3d040a58f4a))) (q (q (w 0x2c0038079053a 0x2943d280150b72 0x2db405687d880f3 0x5400580790066) (w 0x26422487a5014a 0x1e4019879e8137 0xc5c04d829d009a 0x11243d28015014a)) (q (w 0xce3cc87a30132 0x1943d280230289 0x102026c0150066 0x1dac0b9828703ca) (w 0x277c3cb40418016 0x19402680330082 0xce3d280150132 0x12c0b28b050671)))) (q (q (q (w 0x1d7c0b982870116 0xcc05c83b7053a 0xce00a80990f4a 0x1e9401980910289) (w 0xd0200ac7a3002a 0x2e43d340338102 0x5b400380328083 0x1e9400587a105de)) (q (w 0x7f2019c0650f3a 0x33406386031a82 0x11540df820b0066 0x2c3d0801505e2) (w 0x1943ce87a502da 0x6bc0d181da8067 0x1c400681e90486 0x840e0853704ba))) (q (q (w 0xcc3cb86c70ae2 0x1e9c3d2801504a2 0xce3ce802b0f32 0x176406282950185) (w 0x15d42b884470e3a 0x543d282510b36 0xce01987990082 0xce0198a1100c9)) (q (w 0x5401985e90081 0x1cc06c40338f4a 0x106019806500ce 0x22942f4802b0f4d) (w 0x1043d280150f2e 0xae01981170072 0xac3ce8a490f2d 0x45c01980390082))))) (q (q (q (q (w 0x672015c7a5002a 0x17a422a8393055a 0xce00a85090f4a 0x185a020c2110d51) (w 0x1d7a025c52b05ea 0x54128802b0766 0x17a4043404d8f4a 0x1363d28015009a)) (q (w 0x2f1a032c02b0ebd 0xa5446385e908aa 0x341c56280eb0fca 0x543d2800b0ed6) (w 0x6043ef40738056 0xa5436f87690726 0x2b1467685e90066 0x1e6c00a87a50086))) (q (q (w 0xce03980070056 0xa5422a8bc7177d 0x1e9400a85e9158a 0x1e6401980870087) (w 0xe42d14033809a 0x1d843b884e90bd2 0x10c3d280150056 0x341c3d38033009a)) (q (w 0xf743af40338f32 0xac3ce80150073 0x17bc35c40438f4a 0x28640af82b4809b) (w 0x19cc32286630e8a 0xac3b481810036 0x111c0268353052a 0x1e9418b80150bde)))) (q (q (q (w 0x1e7c0af81208037 0x6c3c4861d0e92 0x111c0268353052a 0x1e9400a85ef0f4e) (w 0x1d2200dc79d062e 0x1e3c0b984211266 0x6c14e8065106e 0x1e7402187a5002a)) (q (w 0x943d3401b8066 0x292436385750476 0xe43af809d0f2e 0xcc3ce85ef0036) (w 0x1e6400a87a50056 0x1e6c68380048037 0x6340024025800e 0xae003879b0036))) (q (q (w 0x963ce80250035 0x187a015c02b0f2d 0x6c002829d06b6 0x17bc01580070f36) (w 0x1e940328015004a 0xcc44218314800f 0x102c2008aba802b 0x8b406680c70ca6)) (q (w 0x228402e801d052e 0x163c391867b0e5a 0x316c3d3401b800e 0x6e0b0801a803b) (w 0x30440883490695 0x12c2012c48b077a 0x1f02015c4af007e 0xce06280d118b6))))))))) (q (q (q (q (q (q (q (q (w 0xe6200dc01b0f45 0x6c3af4039841a 0x178c2d683348037 0xfe38b88310df6) (w 0x1a021ca15000d 0x7343ce404d839a 0x26ec1f5405d800e 0x34409984210c8e)) (q (w 0x1e8452180290f32 0x174231879b0f4e 0x21bc00d853f062e 0x6e00385970e32) (w 0x1962f686470521 0x6600380190035 0x164c391867b1a51 0x339200cc0070032))) (q (q (w 0x20c447581610072 0x64003858f0e2e 0xbcc1d882ce8037 0x194c34186030816) (w 0x23ac391862b0caa 0x163c390899b0e2e 0xe410688a08073 0x163c38b883111d6)) (q (w 0x5845e78297000e 0x1c2c787230cf6 0xe606380cd01a2 0xe4039c29b179d) (w 0x1c2c787230cf6 0x1e9a00cc0190036 0x643af401b8756 0x1e6c0ac879e8033)))) (q (q (q (w 0x319201cc7970f42 0x20c4391861111de 0x100400385970e2e 0x1c8c31581230072) (w 0x58429080070b2e 0x1784009890a80f3 0x18ac0918ab90802 0x1c5c41887230c22)) (q (w 0x1e40b080070b2e 0x1c8c308827b0ca6 0x67a009c0070b2e 0x19ec01c8bcf04c2) (w 0x20c438c88050e46 0x1c00985970e2e 0x1c5c41881888027 0x4e00980070b2e))) (q (q (w 0x4c1168ce5000d 0x31444540138032 0xe655281230842 0x30bc57780511105) (w 0x1f541e280331932 0x1c3d987e90f9a 0x48c0368ab88067 0xa43d480d102c2)) (q (w 0x18ac33d87b70f5a 0x1c6443787230c22 0x1e72028c0070b2e 0x1c672822303e2) (w 0xcc02887a70782 0x6402687a10f36 0x3ec01c40138026 0xfe400d4033959e))))) (q (q (q (q (w 0x4e00980070073 0x1ca028c0190f2d 0x4c2c987230cf6 0xec0e14013800e) (w 0x1e740b180328077 0x8e43e04033808e 0x113c0ba8ba91432 0x1942036c7bb0e9a)) (q (w 0x9ec036807382c2 0xcc308867b0eee 0x1c8c31587210db2 0x1da03cc0070b26) (w 0x8dc15781270076 0x31c036806102d2 0xcc026807901a2 0x193436c87a100a2))) (q (q (w 0x1c8c390867b0c56 0xee00380130b26 0x3422030c8a300d9 0x72c0d6805300b6) (w 0x5ec0f180070466 0x7e41b7879e80a7 0x1e6406880f304d2 0x21bc01980530f46)) (q (w 0x1b64028817b043e 0x1c84315864d0c22 0x164c3d087230e32 0x1e9c01d8013000e) (w 0x18c25580728027 0x1c009801a8067 0xdc1f68a388027 0x69c18d403b81a2)))) (q (q (q (w 0x52c11f40518a5a 0x14e09480591752 0xac614852b05f1 0x32a40b080528057) (w 0x196c315867b0002 0x1c8c308827b03ce 0x600385910e2e 0xdc558877f0965)) (q (w 0x2d9c2b5824f0c06 0x195430086350002 0x9ec38b88eb0c56 0x1c2c887230c22) (w 0x40f98ce48003 0x1c2c887230c22 0x1954342802a8003 0x1f42015c1e70c76))) (q (q (w 0x1f02029c7ad063e 0x2f3c14a8c0b118a 0x14c2278c5b0f7a 0x1c8c33d8001018a) (w 0x1c2c887171062 0x49401a8a3880a7 0x23ac391862b006e 0x35ac0158ac70e2e)) (q (w 0x23ac391861104f6 0x1c2c8871707f2 0xb2c24a40358912 0x350413086831aba) (w 0xd40668bcf0912 0x2014391867b00a6 0x13400385910e32 0x339201ac0190026)))))) (q (q (q (q (q (w 0x1c5c41888eb041a 0xaa01bc0070b22 0x122401d802b9ad6 0xd406880630002) (w 0x18ac00c83f9006e 0x1c5c47587230c22 0xd600380130b22 0xaa029c3bf02f9)) (q (w 0x23ac391861104f6 0x122400385910e2e 0x3bc0e88d728057 0x1c74454863b0d0e) (w 0x1f2401580c50f5e 0x1c4006803100a6 0x1eac3dc85370dea 0x18e42c8871711d6))) (q (q (w 0xdc0038849000e 0x401d802a80a7 0x14c00180d1006e 0x1c5c31588eb006a) (w 0x13400385910e46 0x182000c0190026 0x19ec3ce8797008e 0xe00385910e46)) (q (w 0x18ac33d86110065 0x1644391800301a2 0x4003801b000e 0x63d38019009a) (w 0x1e62001c42d0aa5 0x2e40004013808e 0x6614e80408003 0xd2a000c0010ebd)))) (q (q (q (w 0x113c4b383bb0666 0xaa2015c5ed0876 0x162c0a180cb07b6 0x3430280a88067) (w 0xf4c0f788011242 0xff405f8197044e 0x1e9a01ac58b0916 0x1e8c000803500ca)) (q (w 0xf0404583e6806b 0x2004490801c806f 0xaa00ec00107a6 0x1e642f682c107fe) (w 0x162c3cb879f0f4e 0x332400e8001006e 0x1e6c3d180070b22 0x1e6200ec79d0f42))) (q (q (w 0x1e9c3cf8bc1007e 0x7400385911992 0xd200ec0010f36 0x74000808f0086) (w 0x4da015c7a10f36 0x23cc4b2813503aa 0x1e0c1a5830f0806 0x5cc227847d02ba)) (q (w 0x33243d380250182 0x4245858b077a 0x14fc3cd80070b22 0x1e743d0801d0056) (w 0x1c021801a803b 0x1e8c52180ae8037 0x113c0b988c50f3a 0x164438b8831003a))))) (q (q (q (q (w 0x6c3ce800707f2 0x10c02687a70002 0x7411282b2803b 0x9600e84ab0d52) (w 0x16340008b7d06e5 0x42c0068007003a 0x16340dd8137166a 0x1740b98007003a)) (q (w 0x2dec3a4402b8002 0x2f242f68a33000e 0x325422c834b0f4e 0x16340dd813b00de) (w 0xa54086830d02e6 0x340188019004a 0x1c5c418867b0956 0x742c887230c22))) (q (q (w 0x406d80e7000e 0x602e802b018a 0x1e72003c1c70155 0x400d4019872e) (w 0x412c87ee8003 0x42fa866e8037 0x160c118401d83a6 0x407b825904e6)) (q (w 0x76000801c804b 0xae22a882b0035 0xc600083cd06d9 0xc1c271837d066d) (w 0x42c482d501ca 0xde2c48030806b 0xae00080f70055 0x231c00d80d707ed)))) (q (q (q (w 0x422a80f704b2 0x422a80f71056 0x15fc07b83f28037 0x1e9a01dc2a30f26) (w 0x3dc435401b8036 0x285400d403f8002 0x40e9879a8083 0x18bc05a800e8087)) (q (w 0x10b421280030532 0x11e2d385c110c2 0xa4a020c0410f49 0x10426e80011256) (w 0x3f41a785f2809b 0x1343af825b070a 0xf4c046801b0b72 0x402080350b12))) (q (q (w 0x3a4023404d8f36 0x1e843cb879d081e 0x10401a81170016 0x40e9801b0b4e) (w 0xc407b82fa806b 0x40208195079a 0x13401a879a80a7 0x42248322806b)) (q (w 0x185202cc575009b 0x12ec3ce85750b7e 0x24ac00d84dd069a 0x16e00080410ebe) (w 0xbc1aa80ff0035 0x402d80410ebe 0x1043af892b0032 0x3c43040198002))))))) (q (q (q (q (q (q (w 0x184c041852d0686 0x19c0b68d1101d2 0x1e82007c5a705de 0x1e5c005802f84e2) (w 0x10402980350042 0xb5401d40218032 0x16e424787971406 0x401080410036)) (q (w 0x17fc5a880028077 0xe6c17589490022 0x8e403382ef0702 0xd400d803b02da) (w 0x10400587a100a6 0x4601087a30032 0xaf441286fd0d31 0x1e5c07b844907ee))) (q (q (w 0x64008879d007e 0x10400580530f42 0x112008c001006a 0x7ba00cc00d00fe) (w 0x7fc0d782590436 0x403a81e103ba 0x3412c80ec8037 0x6e00081fb0036)) (q (w 0x1e92010c0a30f31 0x251469a4035839a 0x129416c84a28077 0x2cd4147800c807f) (w 0x1060008a6102e2 0x443d388990af9 0x9ac1254045806a 0x1140c387a680a7)))) (q (q (q (w 0x11600080350022 0x1e8c02280110041 0x40088052808b 0xf3412f825900a7) (w 0x17cc51e405b832a 0xca4062826c80bb 0xe8201fc6d3007e 0xd4000846301a6)) (q (w 0xf3412f805280c3 0x21e2031c001032a 0x19600082c514c2 0x4416b857d00b9) (w 0x24ac022853f08c6 0x176000875f006a 0x2c3d080d50f2d 0x1d7c01a826700ba))) (q (q (w 0x1ec3af8061008a 0x2c3d0805d0f2e 0x1e6a02ec045006a 0x1e6c08c8061800a) (w 0x1e8402283cd19ae 0x17400887990016 0x11433f8001006a 0x1b601a800b0f42)) (q (w 0x16e000803500b6 0x1e9c1b5803f1315 0x97c031829500b6 0x5b401a8195079a) (w 0x1740088799008a 0xfe000806d0f2e 0x91438383e10075 0x1e640b6845706a2))))) (q (q (q (q (w 0xe0411c839b0022 0xd400587a1007e 0x1b43cb804500ba 0xfe000821c8077) (w 0x8c2022c0010441 0x4125405b8002 0x18e00080f680bb 0x3e2036c00104a9)) (q (w 0x4129406f8002 0x1d6000825880e3 0x98a03bc0011255 0x413940798002) (w 0x206000827480f7 0xa82041c00104ed 0x404940878002 0x23600082788117))) (q (q (w 0x9fa047c00104f9 0x414240918002 0x26600082888127 0xa9204dc0010515) (w 0x4153409d8002 0x29600082aa8147 0x2912054c00101c1 0x416340ab8002)) (q (w 0x2be00082c8815b 0x74a058c00102d5 0x40ef40b38002 0x2e600082dc816b) (w 0xc4205dc00105cd 0x419040bf8002 0x30e00083228183 0x34a063c0010599)))) (q (q (q (w 0x449440cb8002 0x3460008a60819b 0x252069c00101e1 0x40aa40958002) (w 0x35e000825681ab 0x65206cc0010799 0x446640db8002 0x37600080dc81c3)) (q (w 0xe92071c0010649 0x41d340e58002 0x3ae000813881cf 0xd52076c0010325) (w 0x40fd40ef8002 0x3ce00081b881e3 0xf5a07ac0010455 0x40d940f78002))) (q (q (w 0xefc5e580188003 0x6606d80e101e2 0xdc2078c0cd0699 0x14a04ec09d031e) (w 0xf41de801b0b9e 0x1a00dc0db01c2 0xebc06880b7037a 0x440708000800f)) (q (w 0x1e940498a948003 0xec3ce87a31272 0x3c44a8875e807b 0x1e6c1bf87a70f4a) (w 0x443cc803d0afa 0xf601d879d0f46 0x272029c0d90211 0x36c06c80310ae6)))))) (q (q (q (q (q (w 0xcc00c4031877e 0x1e0bb80068033 0x1e7401e853f0031 0x6c00040198076) (w 0x1e82000c03d0a7e 0x163c38b80010a4a 0xf401b87a50032 0x14404340018ebe)) (q (w 0x148c5e68d390502 0x106a00cc52315aa 0x1c08a844f0be2 0x34e414a80190f42) (w 0x19ec47588310e12 0x1c5c38f815f0e92 0x16444508b7b0e46 0x14fc11c879d0f4a))) (q (q (w 0x85c0658748800f 0x1dc3d081090f4e 0x1e743af80070016 0x401e803b000f) (w 0xcc42087a08003 0xf401b87a50a7e 0x52a00cc03b0f3a 0x20c4291852f00ae)) (q (w 0x5d421080948037 0x6c40f7819106ea 0xb84038807d03b6 0x1314279835f00b6) (w 0x122c1de80d70946 0xa543a4801b0f42 0x88c11e8235045a 0xec3ce8ce5179e)))) (q (q (q (w 0x1c8c33d871701b6 0xf42ca87191026 0xdc3d280190022 0x1adc01e40198002) (w 0x255a00dc0010032 0xf42c987230cf6 0x6c3d0800b0f4a 0x25a000c0010032)) (q (w 0x15f401e853f0062 0x1e9400587a10f36 0x66008800106fe 0x1d2414a80ad0081) (w 0x1d7c03b878f0ba2 0x1e843cc8061007a 0x41bf87a50016 0xf401180190022))) (q (q (w 0x1e843cc879b00c2 0x41bf87a50016 0xd43ce40018022 0x1bc076803e8023) (w 0x19ec0da80728033 0x1bec2c987230c56 0x34076805c8037 0xce06387a68063)) (q (w 0x682018c0a90061 0x364149402d805a 0xd63cd801104a2 0x17cc3cd80d9116d) (w 0xc7201ac011006a 0xde430873b0b7a 0x3aa01dc58901ed 0x1e7a01ec58901a2))))) (q (q (q (q (w 0xe6c06f403f8002 0x1d7c0b687a30f2e 0x16241fd8031007a 0xec06c8075015e) (w 0x1e8400880350f36 0xc63ce80110016 0x41e9806315b5 0x40458076806b)) (q (w 0x22dc5a48292807b 0x1ec01ec031007a 0x2ea028c01107a6 0x26c066813d029a) (w 0x22c40d801f0ec2 0x18c0618051006a 0x400883d30062 0x44066800880a3))) (q (q (w 0x15e045875e8013 0xa4c05d814d027a 0x9c00f8b950012 0xc403180c3006a) (w 0xc5c00883d30b12 0x42004c00100a2 0x22643d1401f807a 0x7e3cb8011003e)) (q (w 0x2442f480210f4d 0xc5c00580b9079e 0x9e00880310002 0x7c01380570061) (w 0x263ce80010012 0x1e840b883610e91 0x2c05c83cf0182 0x1dc3af80010a7e)))) (q (q (q (w 0x22c00480310022 0x1e6c3ce80010062 0x7e50a87a48013 0x1e6400880d90065) (w 0x9e00483f900c2 0x232c1b183a90331 0x30c03c8adb0486 0x400c8063011a)) (q (w 0x3640eb85750aee 0xe2200cc5b904a2 0x168404d857501da 0x1d7c00c800101b2) (w 0x13cc4ad403184a2 0x1484320855d039e 0x1b0c68880030716 0x1e843cb848901d2))) (q (q (w 0xa54001c8150b4e 0x18c04680450486 0x184c4874033807e 0x91c17780031a22) (w 0xcc03887a10f2e 0x364005803f1032 0x169c00c816d04a2 0x443d180090062)) (q (w 0xe0138021004e 0x941fb85110059 0x6600084550056 0x96004851b0f4d) (w 0x1401281cd0f85 0x6200fc01f0012 0x1e9c00080b500c6 0x2ac2d040198006)))))))) (q (q (q (q (q (q (w 0x20e40d04025819a 0x26c01285750402 0x406980cd0b42 0x13a43d140258ebe) (w 0x9600f8003004a 0x1e8402080490e91 0x400580830f2e 0x2401280770ebe)) (q (w 0x11a012c01f0006 0x22a405e834b06d2 0x2c0b687a100c6 0x1e5c00787a0804f) (w 0x24012800f804e 0x6400f800b0006 0xc010805e8007 0x2d43d340038012))) (q (q (w 0x6600080030a7e 0x168c1db80ef0ec1 0x3bc3b5401f81b2 0x960058317038a) (w 0x8e43d089871611 0x2c29f8025003e 0x714434401f8002 0x3642c6800b0f42)) (q (w 0x94005800e804b 0x14fc2dc85f3003e 0x2400180110032 0xc02f80088007) (w 0x1e82001c0030042 0xc3ce4009813e 0x2940a081a08007 0x460598002801f)))) (q (q (q (w 0x6606c82510b45 0x384057817300c9 0xc22010c003003f 0x39c3a240258bda) (w 0x843af40279146 0x1e8c01280028043 0x19ec0138002804b 0x943b685910e46)) (q (w 0x28543d3879b0042 0x9607980f48043 0x3022013c1730181 0x3543d1402b81a2) (w 0xd2a016c0030f4a 0x55c227808103b2 0xb43af403186ca 0xa010c0210f36))) (q (q (w 0x7c43d340138026 0xb60018ce7075a 0x20c400dc1610035 0x4c01685910e2e) (w 0xffc17f87a08027 0x38c0df857109e6 0x26ec3cb844f0146 0x1e9c2f6810f0f32)) (q (w 0x19ec0018bcf052a 0x164438c88050e46 0x840098001007e 0x43c00d87988027) (w 0xc5e782950f4e 0x1c5c41887230cf6 0x285400980210b22 0xae2009c7a30f36))))) (q (q (q (q (w 0x113c03a88d511ea 0x14c3d2401b8bda 0x1e9a016c0030f4e 0x314007401b8036) (w 0x1194160806700d6 0x2643e180b10f6a 0x113c03a80e50062 0x42f681170052)) (q (w 0x6c01687a7007e 0x1e6c00980210006 0x169c01b85e2801f 0x2b7c10988de8037) (w 0x1004301865315ba 0x20c425c40298202 0x49c311862110de 0x26e406480cf0052))) (q (q (w 0x4e00987a48053 0x584005801b0f41 0x2cc3cc800f007e 0xc00983650f2e) (w 0xa64014401b8042 0x1e64160801b125a 0x5842d3822f0166 0x1e5c033800f007e)) (q (w 0x17bc00c802106ca 0x1e8c3cd80030026 0x20c43fc8039001f 0x4e3d285910e2e) (w 0xc00985ef0031 0x4c03b8a488033 0x3bc3af401b8006 0xc00985ef0036)))) (q (q (q (w 0x5c07d802a8043 0x1d7c3cc87a100ee 0xc010801b0f2e 0x4c005800f007e) (w 0x17bc02c86c68037 0x1e5a010c0030026 0x2c0078021005e 0x8600d80190026)) (q (w 0x166c2b8808f0f4d 0x4c00185ef09d2 0x240c6008b648053 0x53c1a2801506be) (w 0xee427480290b72 0x17bc005800f07f2 0x401080030026 0x13fc0258084802b))) (q (q (w 0xf2400b8cdb105e 0x1e643cb87a11376 0x8400a88ed0b4e 0x2c00783f9007e) (w 0x400d80190026 0x1c3cd400f8f46 0x7c007800308c6 0x1e3d380030ebe)) (q (w 0xa6414f89b10f31 0x1a5c02185290a4e 0x1e944c3874716d6 0x1c007853f0006) (w 0x33401340078002 0x4e003879b0006 0x2e400983cf0049 0x2c007853f019a)))))) (q (q (q (q (w 0x400180070f36 0x210400740078ebe 0x22445e87488027 0xf146178aef02c2) (w 0xc00987a11932 0x72009c00f000e 0x3c29f800308c6 0x1d417e8c16802b)) (q (w 0x1c644028003089e 0x543cc89bb0b22 0x401f87a70026 0x8e467280068027) (w 0x4e3d2800f0026 0xa7c05981830f31 0x2d3c38c85290532 0x261c2c88b6b0d2e))) (q (q (w 0x3c29f80030f3e 0x1e9400980010b4e 0x14c053800e8027 0x56001800b0f4e) (w 0x13d43d082f70f2d 0x3c0088799007e 0xec00380150016 0x150c3d040118026)) (q (w 0x44007823902c2 0x1c00980150016 0x1fe401c80078f36 0x462c887171062) (w 0x1dba009c29502a1 0x1e9200ac0d901c2 0x31c00bc01101b2 0x6e00887a48033)))) (q (q (q (w 0x5e414a80a11ad9 0x160c05f82bd008a 0x1124031804d07ee 0x5c00ec003001e) (w 0x5e01f80190f4e 0x1dc103801d0f4d 0x6601f80030036 0xe1c0db8111009d)) (q (w 0xd2c195832f03d2 0xb4402a8baf08f6 0xd4c5b18377185e 0x17ac03688dd0392) (w 0x14fc146800b0e4a 0x111c00383f9001e 0x5c06380010006 0x640348019022e))) (q (q (w 0x5e00780170472 0x37200cc05f000d 0x2cd403f800d0026 0xc068817301ea) (w 0x640088015001e 0x400b879f0ebe 0x1e6401187a08003 0x2c0008007001e)) (w 0x600b801b0032 0x5c3cc80090009 0x401f800f000e 0x1b0016)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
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
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2692155 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1107 85),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3323⟩,⟨Z182,Z1434,Z2485,Z3635⟩,⟨(R u15 Z517 15),Z1797,Z2771,Z3823⟩,⟨Z898,(R u101 Z1996 101),(R u121 Z2943 121),Z4027⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1171 85),Z2329,Z3432⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1525 u14 14),(R Z2588 u122 122),Z3666⟩,⟨(R Z586 u28 28),(R (R Z1839 u44 44) u52 52),Z2806,Z3863⟩,⟨(R Z932 u81 81),Z2031,(R (R Z3102 u108 108) u122 122),(R (R Z4058 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z116 65),Z1214,(R u78 Z2362 78),Z3506⟩,⟨(R u65 Z449 65),Z1726,Z2643,Z3722⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1879 37),Z2862,Z3885⟩,⟨Z1001,Z2058,(R (R Z3180 u58 58) u64 64),Z4120⟩⟩,⟨⟨Z158,Z1305,(R (R Z2434 u79 79) u127 127),Z3563⟩,⟨(R u78 Z491 78),(R Z1760 u97 97),Z2686,Z3776⟩,⟨(R u32 (R u15 Z783 15) 32),(R u101 Z1938 101),Z2911,Z3928⟩,⟨Z1041,Z2135,(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1112 85),(R Z2218 u108 108),Z3329⟩,⟨Z186,(R (R Z1441 u91 91) u96 96),(R u57 Z2490 57),Z3645⟩,⟨(R u15 Z530 15),Z1801,Z2790,Z3829⟩,⟨Z903,Z2009,(R u121 Z3028 121),Z4038⟩⟩,⟨⟨(R u65 Z69 65),Z1189,Z2340,Z3437⟩,⟨Z402,Z1544,Z2594,Z3694⟩,⟨(R (R Z591 u28 28) u44 44),Z1845,(R u63 Z2815 63),Z3873⟩,⟨Z946,Z2043,(R u57 Z3111 57),Z4103⟩⟩,⟨⟨(R u65 Z128 65),(R Z1230 u96 96),(R u78 Z2368 78),Z3512⟩,⟨Z463,Z1732,Z2674,Z3746⟩,⟨(R u78 Z711 78),(R u101 Z1895 101),(R (R Z2884 u52 52) u64 64),(R (R Z3902 u27 27) u91 91)⟩,⟨(R (R Z1014 u28 28) u52 52),(R u57 Z2067 57),Z3186,Z4125⟩⟩,⟨⟨Z162,(R (R Z1314 u28 28) u58 58),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3569⟩,⟨(R u78 Z497 78),Z1765,Z2690,Z3783⟩,⟨(R u32 Z794 32),Z1958,(R u57 Z2926 57),Z3932⟩,⟨(R u85 Z1060 85),(R Z2142 u58 58),Z3301,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1133 21),Z2276,Z3339⟩,⟨(R (R Z269 u5 5) u14 14),(R u85 Z1482 85),Z2560,Z3653⟩,⟨(R (R Z561 u79 79) u91 91),(R Z1813 u97 97),Z2794,Z3833⟩,⟨Z922,Z2019,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4043⟩⟩,⟨⟨Z88,Z1194,(R Z2352 u14 14),Z3460⟩,⟨Z406,(R u32 (R (R Z1627 u28 28) u31 31) 32),(R (R Z2616 u52 52) u59 59),Z3710⟩,⟨Z603,(R Z1865 u108 108),Z2838,Z3877⟩,⟨Z969,Z2048,(R u121 Z3137 121),Z4107⟩⟩,⟨⟨Z141,(R (R Z1256 u17 17) u27 27),Z2372,Z3519⟩,⟨Z475,Z1749,Z2678,Z3758⟩,⟨(R u78 Z718 78),(R u37 Z1910 37),Z2893,Z3909⟩,⟨Z1023,(R u57 Z2080 57),Z3200,Z4133⟩⟩,⟨⟨Z173,Z1325,Z2464,Z3614⟩,⟨Z501,Z1774,Z2696,Z3789⟩,⟨(R u78 Z814 78),(R u37 Z1970 37),(R u121 Z2935 121),Z3938⟩,⟨Z1076,(R (R Z2166 u108 108) u122 122),(R (R Z3312 u96 96) u127 127),Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1158 85),(R u101 Z2316 101),Z3372⟩,⟨(R u78 Z287 78),(R u32 Z1504 32),(R (R Z2567 u52 52) u58 58),Z3660⟩,⟨Z566,Z1819,Z2799,Z3859⟩,⟨Z928,Z2025,Z3096,(R (R Z4054 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z99 1),(R u32 Z1200 32),Z2356,Z3496⟩,⟨(R u65 Z434 65),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2636,Z3716⟩,⟨(R Z615 u108 108),(R Z1869 u108 108),(R (R Z2853 u117 117) u127 127),Z3881⟩,⟨(R (R Z988 u81 81) u91 91),Z2054,Z3158,Z4114⟩⟩,⟨⟨Z152,(R (R Z1282 u81 81) u91 91),Z2409,Z3534⟩,⟨(R Z484 u14 14),Z1754,Z2682,Z3762⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u101 Z1933 101),Z2906,Z3915⟩,⟨Z1032,(R u121 Z2102 121),(R Z3207 u122 122),Z4141⟩⟩,⟨⟨Z177,(R Z1337 u122 122),Z2477,Z3618⟩,⟨Z505,(R Z1787 u33 33),Z2766,Z3813⟩,⟨Z883,(R u101 Z1985 101),(R u121 Z2939 121),Z4023⟩,⟨(R u21 Z1085 21),Z2170,Z3318,(R u21 Z1085 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1108 85),Z2214,Z3325⟩,⟨Z183,Z1435,(R Z2486 u108 108),Z3639⟩,⟨(R u15 Z519 15),Z1798,(R Z2776 u53 53),Z3826⟩,⟨Z899,(R u101 Z1997 101),(R u121 Z2944 121),Z4030⟩⟩,⟨⟨(R u65 Z65 65),Z1182,Z2330,Z3433⟩,⟨Z353,(R u78 Z1532 78),(R Z2589 u122 122),Z3668⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1842 u44 44) u52 52),(R u63 Z2811 63),Z3864⟩,⟨(R Z934 u81 81),Z2033,(R (R Z3104 u108 108) u122 122),(R (R Z4061 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z117 65),Z1215,(R u78 Z2365 78),Z3508⟩,⟨Z455,Z1727,Z2644,Z3724⟩,⟨(R u78 Z698 78),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2869,Z3886⟩,⟨(R Z1010 u28 28),Z2060,(R (R Z3181 u58 58) u64 64),Z4121⟩⟩,⟨⟨Z159,(R (R Z1310 u28 28) u58 58),Z2435,Z3564⟩,⟨(R u78 Z492 78),(R Z1761 u97 97),Z2687,Z3778⟩,⟨(R u15 Z784 15),(R u101 Z1939 101),(R u57 Z2923 57),Z3929⟩,⟨(R u21 Z1044 21),(R (R Z2138 u44 44) u58 58),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u59 59) 63) u64 64),Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1129,(R Z2219 u108 108),Z3331⟩,⟨Z187,(R (R Z1442 u91 91) u96 96),(R u121 Z2516 121),Z3649⟩,⟨Z542,Z1808,Z2791,Z3830⟩,⟨(R Z906 u17 17),Z2011,(R u121 Z3039 121),Z4040⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1190 32),Z2341,Z3439⟩,⟨Z403,(R u78 Z1545 78),Z2606,Z3696⟩,⟨Z594,Z1847,(R u63 Z2823 63),Z3874⟩,⟨(R (R Z957 u17 17) u27 27),Z2044,(R u57 Z3112 57),Z4104⟩⟩,⟨⟨(R u65 Z129 65),Z1235,Z2369,Z3514⟩,⟨Z469,(R Z1734 u33 33),Z2675,Z3747⟩,⟨(R u78 Z712 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2885 u52 52) u64 64),Z3906⟩,⟨(R (R Z1015 u28 28) u52 52),(R u57 Z2070 57),Z3187,Z4126⟩⟩,⟨⟨Z163,Z1315,(R (R Z2459 u47 47) u64 64),Z3570⟩,⟨(R u78 Z498 78),Z1770,Z2691,Z3784⟩,⟨Z795,(R u37 Z1959 37),(R u57 Z2927 57),Z3933⟩,⟨(R u85 Z1062 85),(R (R Z2143 u44 44) u58 58),Z3302,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1142 21),(R u37 Z2284 37),Z3341⟩,⟨(R (R Z271 u5 5) u14 14),(R u85 Z1490 85),(R (R Z2562 u52 52) u58 58),Z3654⟩,⟨(R (R Z563 u79 79) u91 91),(R Z1814 u97 97),Z2796,Z3835⟩,⟨Z923,Z2020,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4046⟩⟩,⟨⟨(R u1 Z90 1),Z1195,(R Z2353 u14 14),Z3467⟩,⟨(R u1 Z408 1),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R Z2618 u52 52) u59 59),Z3712⟩,⟨Z605,(R Z1866 u108 108),Z2839,Z3878⟩,⟨Z972,Z2049,(R u121 Z3138 121),Z4110⟩⟩,⟨⟨Z149,(R u121 Z1268 121),(R u78 Z2373 78),Z3521⟩,⟨Z479,Z1750,Z2679,Z3759⟩,⟨(R u78 Z719 78),(R u37 Z1911 37),Z2897,Z3910⟩,⟨Z1026,(R u121 Z2093 121),Z3204,Z4134⟩⟩,⟨⟨Z174,Z1326,Z2465,Z3615⟩,⟨(R u78 Z502 78),Z1775,Z2753,Z3791⟩,⟨(R u78 Z816 78),(R u37 Z1971 37),(R u121 Z2936 121),Z4017⟩,⟨(R u21 Z1077 21),(R (R Z2167 u108 108) u122 122),(R (R Z3314 u96 96) u127 127),(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1159 85),(R u101 Z2317 101),Z3378⟩,⟨(R u78 Z288 78),(R u32 Z1511 32),Z2579,Z3661⟩,⟨Z567,Z1822,(R Z2802 u117 117),Z3860⟩,⟨Z929,Z2028,(R (R Z3099 u108 108) u122 122),(R (R Z4055 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z102 1),Z1201,Z2358,Z3500⟩,⟨(R u65 Z440 65),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2639,Z3718⟩,⟨(R Z616 u108 108),(R Z1870 u108 108),(R (R Z2856 u117 117) u127 127),Z3882⟩,⟨Z989,Z2055,Z3166,Z4115⟩⟩,⟨⟨Z155,Z1288,Z2413,Z3546⟩,⟨(R u78 Z486 78),Z1755,Z2683,Z3763⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u101 Z1934 101),Z2907,Z3922⟩,⟨Z1038,(R u121 Z2106 121),(R Z3209 u122 122),Z4144⟩⟩,⟨⟨Z178,(R Z1338 u122 122),(R Z2482 u108 108),Z3619⟩,⟨Z512,(R Z1788 u33 33),Z2767,Z3816⟩,⟨Z894,(R u101 Z1986 101),(R u121 Z2940 121),Z4024⟩,⟨Z1102,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3319,Z1102⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1109 85),Z2215,Z3327⟩,⟨Z184,Z1436,(R Z2487 u108 108),Z3642⟩,⟨Z521,Z1799,(R Z2777 u53 53),Z3827⟩,⟨Z901,(R u101 Z1998 101),(R (R u121 Z2945 121) u122 122),Z4031⟩⟩,⟨⟨(R u65 Z67 65),(R u32 Z1187 32),Z2332,Z3434⟩,⟨Z396,(R u78 Z1536 78),(R Z2591 u122 122),Z3670⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1843 u44 44) u52 52),Z2812,Z3866⟩,⟨Z936,Z2035,Z3105,(R (R Z4062 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z118 65),Z1218,Z2366,Z3509⟩,⟨Z459,Z1728,Z2645,Z3742⟩,⟨(R u78 Z700 78),(R u101 Z1889 101),(R (R Z2880 u52 52) u64 64),Z3895⟩,⟨(R (R Z1011 u28 28) u52 52),Z2061,(R Z3183 u58 58),Z4122⟩⟩,⟨⟨Z160,(R (R Z1311 u28 28) u58 58),Z2450,Z3566⟩,⟨Z495,(R Z1762 u97 97),Z2688,Z3780⟩,⟨(R u32 (R u15 Z785 15) 32),(R u101 Z1941 101),(R u57 Z2924 57),Z3930⟩,⟨(R u21 Z1050 21),(R (R Z2140 u44 44) u58 58),(R (R u63 (R (R (R Z3236 u31 31) u47 47) u59 59) 63) u64 64),Z4152⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1130 21),(R Z2220 u108 108),Z3333⟩,⟨Z188,(R (R Z1445 u91 91) u96 96),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3651⟩,⟨Z547,Z1809,Z2792,Z3831⟩,⟨(R Z908 u17 17),Z2016,Z3052,Z4041⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1191 32),Z2343,Z3446⟩,⟨Z404,(R u78 Z1546 78),Z2613,Z3707⟩,⟨Z597,Z1848,(R u63 Z2824 63),Z3875⟩,⟨(R (R Z962 u17 17) u27 27),Z2045,(R u63 (R u57 Z3117 57) 63),Z4105⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1242 57),(R u78 Z2370 78),Z3515⟩,⟨Z473,(R Z1735 u33 33),Z2676,Z3749⟩,⟨(R u78 Z713 78),(R u37 Z1906 37),Z2887,Z3907⟩,⟨Z1017,(R u57 Z2074 57),Z3198,Z4129⟩⟩,⟨⟨Z164,Z1316,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3598⟩,⟨Z499,Z1771,Z2692,Z3786⟩,⟨(R u32 Z796 32),(R u37 Z1961 37),(R u57 Z2928 57),Z3936⟩,⟨(R u85 Z1066 85),Z2152,Z3304,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1145 21),(R u101 Z2304 101),Z3351⟩,⟨(R u78 Z284 78),Z1500,(R (R Z2563 u52 52) u58 58),Z3656⟩,⟨(R (R Z564 u79 79) u91 91),(R Z1817 u97 97),Z2797,Z3854⟩,⟨Z924,Z2022,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4047⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1197 32),(R Z2354 u14 14),Z3488⟩,⟨(R u1 Z417 1),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R Z2619 u52 52) u59 59),Z3713⟩,⟨(R Z613 u108 108),Z1867,Z2842,Z3879⟩,⟨(R (R Z983 u81 81) u91 91),Z2051,(R u121 Z3150 121),Z4111⟩⟩,⟨⟨Z150,(R u121 Z1271 121),(R u78 Z2374 78),Z3524⟩,⟨(R Z480 u14 14),Z1752,Z2680,Z3760⟩,⟨(R u78 Z722 78),(R u37 Z1913 37),Z2898,Z3911⟩,⟨Z1029,(R u121 Z2096 121),(R Z3205 u122 122),Z4137⟩⟩,⟨⟨Z175,Z1328,Z2469,Z3616⟩,⟨(R u78 Z503 78),Z1782,Z2764,Z3792⟩,⟨(R u78 Z818 78),(R u37 Z1974 37),(R u121 Z2937 121),(R (R Z4018 u27 27) u91 91)⟩,⟨(R u21 Z1078 21),(R Z2168 u122 122),(R (R Z3315 u96 96) u127 127),(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨Z61,(R u85 Z1167 85),(R u101 Z2322 101),Z3412⟩,⟨(R u78 Z291 78),(R u32 Z1513 32),Z2583,Z3663⟩,⟨Z570,Z1825,(R Z2803 u117 117),Z3861⟩,⟨(R Z930 u81 81),Z2029,(R Z3100 u122 122),(R (R Z4056 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1202 32),(R u78 Z2359 78),Z3501⟩,⟨(R u65 Z443 65),Z1712,Z2641,Z3719⟩,⟨(R Z617 u108 108),(R u37 Z1873 37),(R (R Z2858 u117 117) u127 127),Z3883⟩,⟨Z990,Z2056,Z3178,Z4116⟩⟩,⟨⟨Z156,Z1293,(R Z2429 u127 127),Z3557⟩,⟨Z488,Z1757,Z2684,Z3764⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u101 Z1936 101),Z2908,Z3923⟩,⟨Z1039,(R u121 Z2109 121),(R Z3210 u122 122),Z4145⟩⟩,⟨⟨Z179,(R Z1339 u122 122),(R Z2483 u108 108),Z3620⟩,⟨(R u15 Z513 15),(R Z1791 u33 33),Z2768,Z3817⟩,⟨Z896,(R u101 Z1987 101),(R u121 Z2941 121),Z4025⟩,⟨(R u85 Z1103 85),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3321,(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1111 85),(R Z2217 u108 108),Z3328⟩,⟨Z185,Z1440,Z2488,Z3644⟩,⟨(R u15 Z525 15),Z1800,(R Z2778 u53 53),Z3828⟩,⟨Z902,(R u101 Z1999 101),(R u121 Z3027 121),(R (R Z4034 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z68 65),Z1188,Z2335,Z3436⟩,⟨Z401,(R u78 Z1543 78),(R Z2592 u122 122),Z3680⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z1844 u44 44) u52 52),(R u63 Z2814 63),Z3868⟩,⟨Z943,Z2042,(R u63 (R u57 Z3106 57) 63),(R (R Z4063 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z125 65),Z1221,Z2367,Z3510⟩,⟨Z462,Z1729,Z2646,Z3745⟩,⟨(R u78 Z709 78),(R u101 Z1891 101),(R (R Z2881 u52 52) u64 64),Z3900⟩,⟨(R (R Z1013 u28 28) u52 52),Z2064,(R (R Z3184 u58 58) u64 64),Z4124⟩⟩,⟨⟨Z161,(R (R Z1312 u28 28) u58 58),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3568⟩,⟨(R u78 Z496 78),(R Z1763 u97 97),Z2689,Z3782⟩,⟨(R u32 (R u15 Z787 15) 32),Z1957,(R u57 Z2925 57),Z3931⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2141 u44 44) u58 58),(R u63 (R (R (R Z3237 u31 31) u47 47) u59 59) 63),Z4162⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1132 21),(R Z2221 u108 108),Z3337⟩,⟨Z191,(R u85 Z1481 85),Z2541,Z3652⟩,⟨(R (R Z559 u79 79) u91 91),Z1811,Z2793,Z3832⟩,⟨Z920,Z2017,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4042⟩⟩,⟨⟨Z87,(R u32 Z1193 32),Z2346,Z3449⟩,⟨Z405,(R Z1548 u96 96),(R (R Z2615 u52 52) u59 59),Z3708⟩,⟨Z599,Z1860,(R Z2829 u53 53),Z3876⟩,⟨Z968,Z2046,(R u63 (R u57 Z3118 57) 63),Z4106⟩⟩,⟨⟨Z139,(R u57 Z1245 57),(R u78 Z2371 78),Z3517⟩,⟨Z474,(R Z1737 u33 33),Z2677,Z3756⟩,⟨(R u78 Z717 78),(R u37 Z1907 37),Z2890,Z3908⟩,⟨Z1020,(R u57 Z2076 57),Z3199,Z4130⟩⟩,⟨⟨Z172,Z1319,(R (R Z2461 u44 44) u64 64),Z3613⟩,⟨Z500,Z1773,Z2693,Z3787⟩,⟨(R u32 Z797 32),(R u37 Z1962 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3937⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2164 u108 108) u122 122),Z3307,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1156 85),(R u101 Z2310 101),Z3352⟩,⟨Z286,(R u32 Z1501 32),(R (R Z2565 u52 52) u58 58),Z3658⟩,⟨Z565,Z1818,Z2798,Z3858⟩,⟨Z925,Z2023,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),(R (R Z4053 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1199 32),(R Z2355 u14 14),Z3495⟩,⟨(R u1 Z420 1),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2630,Z3715⟩,⟨(R Z614 u108 108),(R Z1868 u108 108),Z2851,Z3880⟩,⟨(R (R Z984 u81 81) u91 91),Z2052,(R (R Z3155 u117 117) u127 127),Z4112⟩⟩,⟨⟨Z151,(R u121 Z1280 121),(R u78 Z2375 78),Z3525⟩,⟨(R Z481 u14 14),Z1753,Z2681,Z3761⟩,⟨(R u78 Z723 78),(R u101 Z1932 101),Z2900,Z3914⟩,⟨Z1031,(R u121 Z2100 121),(R Z3206 u122 122),Z4138⟩⟩,⟨⟨Z176,(R Z1336 u122 122),Z2471,Z3617⟩,⟨(R u78 Z504 78),Z1785,Z2765,Z3810⟩,⟨Z821,(R Z1983 u47 47),(R u121 Z2938 121),Z4022⟩,⟨(R u21 Z1080 21),(R (R Z2169 u108 108) u122 122),Z3317,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1168 85),Z2325,Z3417⟩,⟨(R Z296 u69 69),(R u32 Z1515 32),Z2586,Z3665⟩,⟨Z576,Z1831,(R Z2804 u117 117),Z3862⟩,⟨(R Z931 u81 81),Z2030,(R (R Z3101 u108 108) u122 122),(R (R Z4057 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z104 1),Z1205,Z2361,Z3505⟩,⟨(R u65 Z446 65),Z1723,Z2642,Z3721⟩,⟨(R (R Z643 u5 5) u14 14),(R u37 Z1875 37),Z2859,Z3884⟩,⟨Z992,Z2057,(R (R Z3179 u58 58) u64 64),Z4117⟩⟩,⟨⟨Z157,Z1296,(R (R Z2432 u79 79) u127 127),Z3560⟩,⟨Z489,Z1758,Z2685,Z3775⟩,⟨Z777,(R u101 Z1937 101),Z2910,(R (R Z3924 u27 27) u91 91)⟩,⟨Z1040,Z2117,(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),Z4146⟩⟩,⟨⟨Z181,(R Z1340 u122 122),(R Z2484 u108 108),Z3632⟩,⟨Z516,Z1796,Z2770,Z3820⟩,⟨Z897,(R u101 Z1995 101),(R u121 Z2942 121),Z4026⟩,⟨(R u85 Z1106 85),(R (R Z2194 u44 44) u59 59),Z3322,(R u85 Z1106 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
