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
private def s2687061 : Store4 := (node (node (node (node (node (lf 57349) (lf 846777897163571348) (lf 62129722662957) (lf 1966192)) (node (lf 7674566190327676371080) (lf 55530505183301) (lf 3080313) (lf 7674566190327676371080)) (node (lf 516119) (lf 14027448519) (lf 3522841) (lf 516119)) (node (lf 3288703013) (lf 16980353237) (lf 3514795) (lf 3288703013))) (node (node (lf 13221666949) (lf 1531963) (lf 1135037413527748780) (lf 136353669906516)) (node (lf 46732801155093) (lf 954875284611965060) (lf 16980598971) (lf 46732801155093)) (node (lf 1351717) (lf 16174948553) (lf 3244331) (lf 1351717)) (node (lf 7449485359) (lf 1603336999258325028) (lf 3441009) (lf 7449485359))) (node (node (lf 11208417415) (lf 11658900734477227950124) (lf 1657386792662171696) (lf 11208417415)) (node (lf 14295670933) (lf 44535120453701) (lf 1153060608667254972) (lf 14295670933)) (node (lf 125906229436549) (lf 1531270608053633044) (lf 3440961) (lf 125906229436549)) (node (lf 35737416605737) (lf 9076870068535266394310) (lf 3391869) (lf 35737416605737))) (node (node (lf 110511187370119) (lf 4362592303) (lf 1666398938913718322) (lf 110511187370119)) (node (lf 828750302635278484) (lf 14631420108) (lf 3252619) (lf 828750302635278484)) (node (lf 1333091880732508196) (lf 1126020867820241050) (lf 3195211) (lf 1333091880732508196)) (node (lf 132504104607913) (lf 136905372803301) (lf 105563317338136) (lf 132504104607913)))) (node (node (node (lf 1204359) (lf 106115288703145) (lf 68726792429613) (lf 116561118134336)) (node (lf 5570224147) (lf 55531042021381) (lf 3080313) (lf 5570224147)) (node (lf 4362346521) (lf 1712209) (lf 3227941) (lf 4362346521)) (node (lf 7315234853) (lf 14765654176) (lf 3424613) (lf 7315234853))) (node (node (lf 1006706695) (lf 12550824091) (lf 7449927727) (lf 138554572243056)) (node (lf 99516071190675) (lf 1630279) (lf 1711436586065690716) (lf 99516071190675)) (node (lf 55528894308389) (lf 5704933395) (lf 3211569) (lf 55528894308389)) (node (lf 11879702695) (lf 1062977070778040516) (lf 3391859) (lf 11879702695))) (node (node (lf 22541666164743) (lf 12953559221) (lf 141303419363561) (lf 22541666164743)) (node (lf 10268893331) (lf 1477220814650114056) (lf 141304224751809) (lf 10268893331)) (node (lf 56628003282983) (lf 120960574963860) (lf 3178821) (lf 56628003282983)) (node (lf 62126769446953) (lf 9076870068535266164902) (lf 3539325) (lf 62126769446953))) (node (node (lf 92919001325701) (lf 1581121) (lf 2023603) (lf 92919001325701)) (node (lf 119859250946194) (lf 7315529805) (lf 3350935) (lf 119859250946194)) (node (lf 101716168335525) (lf 191323345494100) (lf 3342667) (lf 101716168335525)) (node (lf 3557187603) (lf 136904835899561) (lf 126454038577176) (lf 3557187603)))) (node (node (node (lf 4630585349) (lf 136901614280873) (lf 132507057823917) (lf 138551351017536)) (node (lf 12013756563) (lf 117111747322053) (lf 140754200477880) (lf 12013756563)) (node (lf 12953329817) (lf 14027448521) (lf 3227943) (lf 12953329817)) (node (lf 15906250925) (lf 140752254009504) (lf 3359079) (lf 15906250925))) (node (node (lf 2617434119) (lf 68723839311931) (lf 131957436235982) (lf 2617434119)) (node (lf 117110136283283) (lf 13893181639) (lf 1711436585126035516) (lf 117110136283283)) (node (lf 10773348923201055662084) (lf 14295916691) (lf 3506485) (lf 10773348923201055662084)) (node (lf 12819226791) (lf 1062977070777794724) (lf 3424633) (lf 12819226791))) (node (node (lf 40133852209157) (lf 12685058221) (lf 9445818464106941382832) (lf 40133852209157)) (node (lf 10330320810210796666888) (lf 1044949476249747652) (lf 141303956250817) (lf 10330320810210796666888)) (node (lf 96218610196615) (lf 16510501062) (lf 3293511) (lf 96218610196615)) (node (lf 91882494582086001678942224) (lf 128108608659657) (lf 83572547584016) (lf 91882494582086001678942224))) (node (node (lf 110512261243017) (lf 1441187619047604256) (lf 1859795) (lf 110512261243017)) (node (lf 12684894349) (lf 14027432133) (lf 3547567) (lf 12684894349)) (node (lf 8560118005452542083208) (lf 1810651) (lf 3424597) (lf 8560118005452542083208)) (node (lf 1482805) (lf 132506789159081) (lf 1376296) (lf 1482805)))) (node (node (node (lf 13221568645) (lf 136902151184537) (lf 139104127590573) (lf 138551887888456)) (node (lf 46730922074131) (lf 125907571875973) (lf 1024123) (lf 46730922074131)) (node (lf 1581217) (lf 14027432137) (lf 3457321) (lf 1581217)) (node (lf 15906218125) (lf 15504023779) (lf 3244399) (lf 15906218125))) (node (node (lf 10134560903) (lf 68723839311917) (lf 62129856946257) (lf 10134560903)) (node (lf 99516071190661) (lf 15503843527) (lf 1153060609606910172) (lf 99516071190661)) (node (lf 99517145063557) (lf 51132995624981) (lf 3309885) (lf 99517145063557)) (node (lf 35737416622121) (lf 61029808136231) (lf 3539321) (lf 35737416622121))) (node (node (lf 40134926082057) (lf 9298023808194401697964) (lf 1007667) (lf 40134926082057)) (node (lf 1261025489527668744) (lf 2703436) (lf 3162371) (lf 1261025489527668744)) (node (lf 126455515504774) (lf 16510402710) (lf 3457353) (lf 126455515504774)) (node (lf 106114751783057) (lf 132506789404841) (lf 116557896908816) (lf 106114751783057))) (node (node (lf 13758472325) (lf 9445602264933595480224) (lf 16712130791) (lf 13758472325)) (node (lf 990895282853150860) (lf 15906480325) (lf 3375385) (lf 990895282853150860)) (node (lf 163831125229612) (lf 16980353229) (lf 3277149) (lf 163831125229612)) (node (lf 1387137825643986964) (lf 9150666052578913616040) (lf 1638472) (lf 1387137825643986964))))) (node (node (node (node (lf 141838207991812) (lf 828761849185206420) (lf 68727060930637) (lf 2031736)) (node (lf 7674638256168252850316) (lf 55531042054213) (lf 3080313) (lf 7674638256168252850316)) (node (lf 10551816850932691550222) (lf 16040730831) (lf 3293467) (lf 10551816850932691550222)) (node (lf 4094042157) (lf 16980353229) (lf 3309923) (lf 4094042157))) (node (node (lf 13221798021) (lf 4228358203) (lf 1957999) (lf 126459138850916)) (node (lf 46732801122309) (lf 1026932878649892996) (lf 138555311210682) (lf 46732801122309)) (node (lf 29140078370853) (lf 14027399313) (lf 3309867) (lf 29140078370853)) (node (lf 4228243495) (lf 1603340847750348836) (lf 3457393) (lf 4228243495))) (node (node (lf 13355901063) (lf 12953559227) (lf 13577312605488510795824) (lf 13355901063)) (node (lf 1237015) (lf 44535120453641) (lf 210014909087806) (lf 1237015)) (node (lf 810742502202318980) (lf 12544200348022960848916) (lf 3473729) (lf 810742502202318980)) (node (lf 62125695672361) (lf 9076870068535266394278) (lf 3416479) (lf 62125695672361))) (node (node (lf 110512261111943) (lf 532543) (lf 2056439) (lf 110512261111943)) (node (lf 828750302635278472) (lf 1679437) (lf 3260675) (lf 828750302635278472)) (node (lf 1333088032240467976) (lf 1810525) (lf 3244363) (lf 1333088032240467976)) (node (lf 8855301943827497320616) (lf 132506789388489) (lf 109961363914776) (lf 8855301943827497320616)))) (node (node (node (lf 9798992004) (lf 106115288703129) (lf 13429734148748914294828) (lf 125357211287616)) (node (lf 10134659219) (lf 11953868503918762827780) (lf 3080313) (lf 10134659219)) (node (lf 4362346513) (lf 62127843418185) (lf 3309861) (lf 4362346513)) (node (lf 7315365933) (lf 17181671584) (lf 3457381) (lf 7315365933))) (node (node (lf 1543577607) (lf 16845856923) (lf 1648379043718676526) (lf 1543577607)) (node (lf 117108257235091) (lf 56629748359175) (lf 1711436586065690684) (lf 117108257235091)) (node (lf 55528088969221) (lf 185823102918674) (lf 3391797) (lf 55528088969221)) (node (lf 12819243183) (lf 1062977070778040484) (lf 3252619) (lf 12819243183))) (node (node (lf 40133852209159) (lf 139101174472885) (lf 9445818464107210014928) (lf 40133852209159)) (node (lf 10268893319) (lf 1477224663142154248) (lf 17249050865) (lf 10268893319)) (node (lf 56627600613383) (lf 117112082825364) (lf 3293509) (lf 56627600613383)) (node (lf 62125695639569) (lf 9076870067985174806694) (lf 3359103) (lf 62125695639569))) (node (node (lf 110511187370117) (lf 11806208975238779502624) (lf 2056419) (lf 110511187370117)) (node (lf 10805797013) (lf 6241755205) (lf 3416479) (lf 10805797013)) (node (lf 128104447385737) (lf 191323345494092) (lf 3178833) (lf 128104447385737)) (node (lf 12550840499) (lf 128108474212521) (lf 131951596797976) (lf 12550840499)))) (node (node (node (lf 4630814725) (lf 136901614280857) (lf 139104396091597) (lf 116561655005256)) (node (lf 14161240211) (lf 125907840344261) (lf 136905708339384) (lf 14161240211)) (node (lf 1319065) (lf 114912858284177) (lf 3309863) (lf 1319065)) (node (lf 11611185293) (lf 1859683) (lf 3309933) (lf 11611185293))) (node (node (lf 4764917767) (lf 68723570860085) (lf 131957436039342) (lf 4764917767)) (node (lf 10268876933) (lf 15503794375) (lf 141304224768237) (lf 10268876933)) (node (lf 10773348927599370608644) (lf 1794259) (lf 3522869) (lf 10773348927599370608644)) (node (lf 16040452263) (lf 1892455) (lf 3449251) (lf 16040452263))) (node (node (lf 22541666230281) (lf 139100905971885) (lf 9445818463007429755056) (lf 22541666230281)) (node (lf 1261025489527685140) (lf 936859236700815496) (lf 17249018049) (lf 1261025489527685140)) (node (lf 127005338443943) (lf 14094483606) (lf 3342663) (lf 127005338443943)) (node (lf 91882494649641645491191824) (lf 128108608659625) (lf 1179664) (lf 91882494649641645491191824))) (node (node (lf 7379454317793297612932) (lf 1441187618913386528) (lf 1859763) (lf 7379454317793297612932)) (node (lf 990879889287708812) (lf 14832771277) (lf 3383707) (lf 990879889287708812)) (node (lf 8560118009301034107016) (lf 14832804045) (lf 3473749) (lf 8560118009301034107016)) (node (lf 33538661720085) (lf 136904835670185) (lf 1474612) (lf 33538661720085)))) (node (node (node (lf 11074117765) (lf 136901614182553) (lf 130307497500845) (lf 125358553464916)) (node (lf 46732801122323) (lf 125908377247941) (lf 8389615675) (lf 46732801122323)) (node (lf 10805780625) (lf 114912724066449) (lf 3522857) (lf 10805780625)) (node (lf 1433647) (lf 1876069) (lf 3285391) (lf 1433647))) (node (node (lf 11208302727) (lf 68723570810925) (lf 62129856946225) (lf 11208302727)) (node (lf 117108257235077) (lf 15503777927) (lf 1153060609606910140) (lf 117108257235077)) (node (lf 125906229469349) (lf 51132995510293) (lf 3350935) (lf 125906229469349)) (node (lf 62125695688745) (lf 1612349146651181126) (lf 3187075) (lf 62125695688745))) (node (node (lf 79791760605864921497911300) (lf 1564735) (lf 811091) (lf 79791760605864921497911300)) (node (lf 101715094462613) (lf 1695949) (lf 3187075) (lf 101715094462613)) (node (lf 1384489) (lf 135254024700054) (lf 3490121) (lf 1384489)) (node (lf 132504104607919) (lf 136904835915977) (lf 131951059927056) (lf 132504104607919))) (node (node (lf 113809185431687) (lf 9445602263833815416992) (lf 2040055) (lf 113809185431687)) (node (lf 270363) (lf 13758931085) (lf 3408153) (lf 270363)) (node (lf 1433773) (lf 1810637) (lf 3293533) (lf 1433773)) (node (lf 1387141674136010772) (lf 1941613) (lf 1736788) (lf 1387141674136010772))))) (node (node (node (node (lf 1106053) (lf 846776247694688404) (lf 68727060930605) (lf 2064508)) (node (lf 7674638256168252850312) (lf 46734143692805) (lf 3080313) (lf 7674638256168252850312)) (node (lf 1318945) (lf 16040714439) (lf 3522847) (lf 1318945)) (node (lf 7315267629) (lf 17248788641) (lf 3375461) (lf 7315267629))) (node (node (lf 7231862348606289805445) (lf 94905178124558541550665754) (lf 7584211047) (lf 131956697071716)) (node (lf 10182836929063844724740) (lf 1026937276696404100) (lf 2072701) (lf 10182836929063844724740)) (node (lf 55528357437477) (lf 16174948497) (lf 3326251) (lf 55528357437477)) (node (lf 7449468967) (lf 130307766132933) (lf 3482023) (lf 7449468967))) (node (node (lf 13356032135) (lf 12685107381) (lf 1657386792661942320) (lf 13356032135)) (node (lf 1677910035) (lf 44535120437257) (lf 141304224751857) (lf 1677910035)) (node (lf 1026915284316102788) (lf 1531274456545656852) (lf 3522881) (lf 1026915284316102788)) (node (lf 62126769446957) (lf 8781695141208057757862) (lf 3441021) (lf 62126769446957))) (node (node (lf 84122371432581) (lf 516155) (lf 2023651) (lf 84122371432581)) (node (lf 828750302635262088) (lf 5436448837) (lf 3293443) (lf 828750302635262088)) (node (lf 1333091880732508168) (lf 68725718556749) (lf 3260747) (lf 1333091880732508168)) (node (lf 1466419) (lf 132506789388457) (lf 116558433779736) (lf 1466419)))) (node (node (node (lf 1409359877) (lf 136902151184565) (lf 13429788191944442740780) (lf 126456722931776)) (node (lf 12013707411) (lf 11953940561512800755716) (lf 141303956185273) (lf 12013707411)) (node (lf 35736342700049) (lf 62127843385361) (lf 3326245) (lf 35736342700049)) (node (lf 11879686309) (lf 140752254009504) (lf 3506533) (lf 11879686309))) (node (node (lf 2617319431) (lf 1548349) (lf 132507192058063) (lf 2617319431)) (node (lf 12147925139) (lf 179225227747334) (lf 1711436586065559612) (lf 12147925139)) (node (lf 55528894341157) (lf 1745107) (lf 3424565) (lf 55528894341157)) (node (lf 11879702671) (lf 1044961022799544484) (lf 3375481) (lf 11879702671))) (node (node (lf 13745036271621) (lf 12953559213) (lf 9445818464107210014896) (lf 13745036271621)) (node (lf 83573018345606) (lf 1477224663142137864) (lf 17249050817) (lf 83573018345606)) (node (lf 1324083581899038726) (lf 990909030104334484) (lf 3342661) (lf 1324083581899038726)) (node (lf 62126769446929) (lf 132506789404901) (lf 3383707) (lf 62126769446929))) (node (node (lf 110511187435657) (lf 1441187619047702576) (lf 2056403) (lf 110511187435657)) (node (lf 12684894363) (lf 7315497029) (lf 3449251) (lf 12684894363)) (node (lf 8560118009301034123428) (lf 14832853205) (lf 3277139) (lf 8560118009301034123428)) (node (lf 12148170899) (lf 136905372803273) (lf 136349643374616) (lf 12148170899)))) (node (node (node (lf 10000343173) (lf 106115288604825) (lf 139104396091565) (lf 131954818023496)) (node (lf 1220629) (lf 125908377215173) (lf 140754200363192) (lf 1220629)) (node (lf 12953329809) (lf 16174948559) (lf 3408169) (lf 12953329809)) (node (lf 15906218149) (lf 6913040483) (lf 3342701) (lf 15906218149))) (node (node (lf 4765048839) (lf 35738221977645) (lf 131407076245678) (lf 4765048839)) (node (lf 12147957909) (lf 13490512007) (lf 141304224653533) (lf 12147957909)) (node (lf 99517413531813) (lf 1728659) (lf 3522875) (lf 99517413531813)) (node (lf 16040583343) (lf 61029808365639) (lf 3473785) (lf 16040583343))) (node (node (lf 40133852274697) (lf 16980091061) (lf 1007715) (lf 40133852274697)) (node (lf 1261021641035644936) (lf 1044949476249747592) (lf 17248952513) (lf 1261021641035644936)) (node (lf 127004935774343) (lf 16510501014) (lf 3408201) (lf 127004935774343)) (node (lf 106114751783081) (lf 136905372803303) (lf 105562780467216) (lf 106114751783081))) (node (node (lf 9731940485) (lf 106115557171361) (lf 1728691) (lf 9731940485)) (node (lf 990895282853200020) (lf 15906513101) (lf 3178761) (lf 990895282853200020)) (node (lf 385069) (lf 16980353237) (lf 3490133) (lf 385069)) (node (lf 1387141674136125476) (lf 8855486620552901755048) (lf 131953475846196) (lf 1387141674136125476)))) (node (node (node (lf 13221601413) (lf 864792845361676440) (lf 1080994217999302828) (lf 126458065109076)) (node (lf 29138736029701) (lf 125908377182341) (lf 1007675) (lf 29138736029701)) (node (lf 12953329817) (lf 16174948557) (lf 3162411) (lf 12953329817)) (node (lf 3288719399) (lf 1603340847750594628) (lf 3342703) (lf 3288719399))) (node (node (lf 13355786375) (lf 11658630518499585720364) (lf 62129856716849) (lf 13355786375)) (node (lf 12147925125) (lf 1035941177416278150) (lf 1153060609606779068) (lf 12147925125)) (node (lf 125905424130181) (lf 1531274456545771588) (lf 3375425) (lf 125905424130181)) (node (lf 35737416622097) (lf 1612349146651181094) (lf 3219847) (lf 35737416622097))) (node (node (lf 92918464454791) (lf 4362592315) (lf 811059) (lf 92918464454791)) (node (lf 101715631349911) (lf 1794253) (lf 3195139) (lf 101715631349911)) (node (lf 26940786663461) (lf 16846135515) (lf 3539273) (lf 26940786663461)) (node (lf 132503030833321) (lf 136904835915945) (lf 138548129792016) (lf 132503030833321))) (node (node (lf 44533509398537) (lf 1613893) (lf 2023655) (lf 44533509398537)) (node (lf 270359) (lf 15906480269) (lf 3424537) (lf 270359)) (node (lf 1532079) (lf 2072797) (lf 3342685) (lf 1532079)) (node (lf 103916265447573) (lf 68727060930661) (lf 1867876) (lf 103916265447573))))) (node (node (node (node (lf 1204357) (lf 846777897163456660) (lf 68726792429645) (lf 109964048269376)) (node (lf 7674638256168252833928) (lf 55531042086981) (lf 3080313) (lf 7674638256168252833928)) (node (lf 2214797329) (lf 1071971074416623758) (lf 3178789) (lf 2214797329)) (node (lf 4094009381) (lf 17181671632) (lf 3391845) (lf 4094009381))) (node (node (lf 1105927) (lf 12685107355) (lf 7584210991) (lf 131956831289446)) (node (lf 10268876947) (lf 1026937276964839556) (lf 68726792364093) (lf 10268876947)) (node (lf 29139809902597) (lf 1728595) (lf 3178801) (lf 29139809902597)) (node (lf 7449600047) (lf 130307766132901) (lf 3539313) (lf 7449600047))) (node (node (lf 1122313) (lf 16980091067) (lf 1657386792527724592) (lf 1122313)) (node (lf 1677910023) (lf 1477224663142154308) (lf 17249050873) (lf 1677910023)) (node (lf 1368103) (lf 120960574963908) (lf 3547567) (lf 1368103)) (node (lf 35737416572945) (lf 9076843046387410583718) (lf 3473789) (lf 35737416572945))) (node (node (lf 92918464454789) (lf 516143) (lf 2023635) (lf 92918464454789)) (node (lf 155035032051730) (lf 6241787981) (lf 3326211) (lf 155035032051730)) (node (lf 1333091880732491784) (lf 191321265045580) (lf 3293515) (lf 1333091880732491784)) (node (lf 3959857203) (lf 136904835899593) (lf 125354526933016) (lf 3959857203)))) (node (node (node (lf 2483101701) (lf 101716973658265) (lf 139104396091621) (lf 131954281152576)) (node (lf 12013723795) (lf 11953940565911115702276) (lf 140754200477928) (lf 12013723795)) (node (lf 10805780625) (lf 1513271052884082704) (lf 3211559) (lf 10805780625)) (node (lf 12685025453) (lf 17181573280) (lf 3539301) (lf 12685025453))) (node (node (lf 4764803079) (lf 35738222026805) (lf 132507192058031) (lf 4764803079)) (node (lf 14295408787) (lf 179227241013254) (lf 14020088513050138345532) (lf 14295408787)) (node (lf 55528894275589) (lf 14698586323) (lf 3473717) (lf 55528894275589)) (node (lf 16040468655) (lf 1062975421309026468) (lf 3408249) (lf 16040468655))) (node (node (lf 22541666164741) (lf 16980123837) (lf 8892402629997261095088) (lf 22541666164741)) (node (lf 1253401) (lf 114912455614661) (lf 17249018097) (lf 1253401)) (node (lf 1324114368627269638) (lf 120960574849172) (lf 3211591) (lf 1324114368627269638)) (node (lf 91880723694654925561987088) (lf 136904835916005) (lf 3408255) (lf 91880723694654925561987088))) (node (node (lf 110512261177481) (lf 1441187619047702560) (lf 2056371) (lf 110512261177481)) (node (lf 12684894357) (lf 7315628109) (lf 3514795) (lf 12684894357)) (node (lf 8560081976655523119240) (lf 16980353243) (lf 3391829) (lf 8560081976655523119240)) (node (lf 102266662445202) (lf 136905372803241) (lf 138548666662936) (lf 102266662445202)))) (node (node (node (lf 11074084997) (lf 136902151184553) (lf 139104127590605) (lf 136352864600136)) (node (lf 29138736029715) (lf 117111478853765) (lf 2056315) (lf 29138736029715)) (node (lf 1319057) (lf 14027448465) (lf 3424553) (lf 1319057)) (node (lf 15906349229) (lf 194620404039779) (lf 3211631) (lf 15906349229))) (node (node (lf 9597689991) (lf 68723839311925) (lf 1974385) (lf 9597689991)) (node (lf 14295441557) (lf 127007083520135) (lf 141304224653501) (lf 14295441557)) (node (lf 125905692598437) (lf 1744981) (lf 3178813) (lf 125905692598437)) (node (lf 1450033) (lf 56631493189671) (lf 3506553) (lf 1450033))) (node (node (lf 40134926016521) (lf 16980091053) (lf 1007699) (lf 40134926016521)) (node (lf 1261025489527685128) (lf 1044949476249731208) (lf 1157563659344281792) (lf 1261025489527685128)) (node (lf 95668787273862) (lf 135254024700054) (lf 3424585) (lf 95668787273862)) (node (lf 132503030849705) (lf 132506789404873) (lf 109960827043856) (lf 132503030849705))) (node (node (lf 13758505101) (lf 9445602264933595545760) (lf 1126035161941164210) (lf 13758505101)) (node (lf 990895282450497676) (lf 14832738501) (lf 3178773) (lf 990895282450497676)) (node (lf 483375) (lf 1810645) (lf 3539285) (lf 483375)) (node (lf 1387141674136125460) (lf 9150666052579047833768) (lf 1572928) (lf 1387141674136125460)))) (node (node (node (lf 11074183301) (lf 1116998273120764072) (lf 1135039063399170220) (lf 131955623329876)) (node (lf 46730922074117) (lf 1026937276964864197) (lf 16980599003) (lf 46730922074117)) (node (lf 12953329809) (lf 14027432081) (lf 3195179) (lf 12953329809)) (node (lf 4228259887) (lf 1603340847750594596) (lf 3408241) (lf 4228259887))) (node (node (lf 10134610055) (lf 11658900736126696767532) (lf 1657386792662171728) (lf 10134610055)) (node (lf 14295408773) (lf 1646665) (lf 1139548160517701820) (lf 14295408773)) (node (lf 125906229502117) (lf 1531274456545771540) (lf 3408193) (lf 125906229502117)) (node (lf 62126769446959) (lf 1612345298024710182) (lf 3375485) (lf 62126769446959))) (node (node (lf 92919001325703) (lf 4362592303) (lf 679987) (lf 92919001325703)) (node (lf 720660063086346376) (lf 1794255) (lf 3227907) (lf 720660063086346376)) (node (lf 10920688686960707141640) (lf 16846119067) (lf 3162443) (lf 10920688686960707141640)) (node (lf 106114751733905) (lf 128108608430249) (lf 1245208) (lf 106114751733905))) (node (node (lf 44533509529617) (lf 46734412161093) (lf 2039929) (lf 44533509529617)) (node (lf 516129) (lf 8707854109071898083468) (lf 3473689) (lf 516129)) (node (lf 12483674284) (lf 14832804045) (lf 3318163) (lf 12483674284)) (node (lf 846777897163571364) (lf 62129722662989) (lf 1884262) (lf 846777897163571364))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcf2315c381097d 0x161a316c4a908ae 0x18c62cf862f8b86 0x1702319c0a103ed) (w 0x109426146358b86 0x3e411380e88c6f 0x2bc005463981e6 0x18ee1a383490042)) (q (w 0x18f625c846d0691 0xd6231fc5cd0b95 0x167a1a9c35308ce 0xd6621f84a90c6a) (w 0x190626384d30c21 0x16b2321c3950775 0x191624285cb0b9a 0x191e27685b1090d))) (q (q (w 0x1582324c5c30a7d 0x16cc296464b8b7a 0x193e22d83a08c9b 0x17c2328c5c30add) (w 0x177c2fb8215842a 0x1956324852a8ca7 0x15c232bc2b306ad 0xa441a346598b66)) (q (w 0x197624c84c28cb7 0x14f232fc2b506a5 0x191c2a046618b9a 0x14f4138464784e2) (w 0x7ea279c5cb09e6 0x1252331c5410c9a 0xa441a7466587da 0x199e20784c08523)))) (q (q (q (w 0xb64291857f0acd 0x11ec248466982f2 0x19b60f682008cd7 0x14960bc84e90a49) (w 0x19be29585c30b5d 0xe82338c32d0691 0x95425e467388ba 0x19de250817e8ceb)) (q (w 0x17c233cc3810691 0x14aa107c5f3041e 0x104c260467b8b86 0x16942b9467d8706) (w 0x19fe1d083410b16 0x15d22e5c6610b95 0xfec26046618b02 0x1a0e2d985b08d03))) (q (q (w 0x17342c846858a82 0x173624f83608b23 0xd02343c0a70015 0x148c0bc468988be) (w 0x1a2e1be86748a47 0x7e221ac3050869 0x13cc31b468d88b2 0x44405a80e489e7)) (q (w 0x193632685c48d1f 0x12b2348c5b30b89 0xa42349c1fb0c9a 0x2ac005429186fe) (w 0x1a1a34ac0bb06ff 0x1b406f46878166 0x1a5e24c84ac80db 0x1a660db810504e5))))) (q (q (q (q (w 0x12b234dc4990955 0x84c2f9469d86c6 0x1702350c5df0d3f 0x1a8e13786498c92) (w 0x1502352c0b301c9 0x7da353c5170b66 0x192c2cb46a988be 0x192e215859785b2)) (q (w 0x1742355c5b30aad 0x16ac26f46ad80ae 0x1ac600185210d5f 0x107a359c15b02ad) (w 0x1ad61d483ad032a 0x158a28bc5b30a2d 0x1abe16c80030d5e 0x12aa35bc455073d))) (q (q (w 0x170c2aa46b9845a 0x95c0bf46bb8ade 0x4a41d04247848e 0x139e27484e68d7b) (w 0xcf4274c45b0739 0x161e275856f0b0e 0x19b235fc04502ad 0x1264254466d815a)) (q (w 0x1b0e24f84768d83 0x1802362c1290745 0x9ba363c5fd07fa 0x112a32ac1f70caa) (w 0x112c21084510322 0x1b2632484aa8897 0x123a2adc5810ab5 0x13c4280458188f2)))) (q (q (q (w 0x1b2e02c82ca8a03 0x1712366c2110be5 0x115c19f46cf8cb2 0x13bc2e28575095a) (w 0x13be296853109da 0x137e27084df0005 0x117c2768571067d 0x13bc25681f70b8a)) (q (w 0x13b622f833e89c3 0x6a413c452d83f2 0xbc415041b18362 0x15c601181428a63) (w 0x13822bac0590591 0x1672270c0a1046e 0xa0c2fc459d8a4a 0xbb425446d18bfa))) (q (q (w 0x1b5604a83448da7 0x2a28dc4f10a35 0x96c26146d783da 0x13c627885328db3) (w 0x1b5a299c6b102f1 0x1ac610382010282 0xa8236bc3fb0951 0x13bc0fb46db85f2)) (q (w 0x138411b80a108b2 0x13be290817889c3 0xb62290c4550739 0x9140bf45638ac6) (w 0x16942d146dd84a2 0x1b7e14182c68b47 0x19d633a846f0409 0x7e2370c62f0aa9)))))) (q (q (q (q (q (w 0x13ac295856f0d12 0x1b8e05081f88adf 0x13fc2acc5a50ab1 0x24604881ee8dcb) (w 0x9c20f7c07501f1 0x10641d546e78a82 0x1bae32884fa8dd3 0x136626d84d90005)) (q (w 0x1b8a26dc5a50a31 0x16cc27e451989e2 0xeb2376c54109fb 0x1bb406b46ef853a) (w 0x1bce04e80d88de3 0x12b237ac12902c5 0x17040fb86f788b2 0x1bd2275c4eb0a56))) (q (q (w 0x15c41d4452b80b2 0x17061fe84a88ae3 0x11da2cec59d0855 0x12aa115c22b0452) (w 0x96237cc4050476 0x71c1394227844e 0x1bee109849284b3 0x90e121824d02fd)) (q (w 0xd3a126c4570681 0xcb41a546fd84fa 0x1c0622e839e8dff 0x1640b2470383f2) (w 0x1c1e22d83ba8e0b 0x12ec237818d03fd 0xe641e3418d8322 0xb32237c479079e)))) (q (q (q (w 0x134c33546bb8d76 0x1c2e34885888e13 0x12a2386c33306a1 0x14c2eb470f88aa) (w 0x46413d45d780b2 0x1c4e09082068e23 0x19a238ac3050865 0xf6c24947178852)) (q (w 0x16862d985a08e33 0xeea38dc4250881 0xc641c8471d88aa 0x1b3c257471f86f2) (w 0x16cc2c446cf8686 0x12bc385839e8b13 0xe3a257c409024a 0xdc41c545b3862a))) (q (q (w 0x1c8e1fe84aa8e43 0x108c392c2a90795 0x16942c54727828e 0x11e41e784928b17) (w 0x1ca605a82068b4b 0x111c2abc5a10aad 0x168602b830d059a 0x120425686910b61)) (q (w 0x81a348c4990b63 0xf0200ac015002e 0x254389472b8846 0x12ee20784ba8e5b) (w 0x1cbe30f84250c39 0xf1a398c4cd0d15 0x11cc0ff4733807a 0x1cde18682cc8e6b))))) (q (q (q (q (w 0xa39cc2f50721 0x11f41e344e789ce 0xb3239dc399079a 0x504101473d80ae) (w 0x1d061ca83bc8e7f 0x1c4a3a1c2b705a9 0x71c2ed4713845a 0x151c2a247458392)) (q (w 0x1d1e18684468a8b 0xefa3a4c01b01f1 0x125c25f474b872a 0x1d3e18484468e9b) (w 0x183a3a8c3990781 0x14123a9c5d50396 0x98c32345058a8e 0x1d5e23583ae8eab))) (q (q (w 0x64c0a247598972 0x11ec24741938036 0x24611480908eb7 0x1a3a114c47b0925) (w 0x11e438c468f8416 0x636129818c8e33 0xa2d0c1cb0b41 0x137400144e589ca)) (q (w 0xe271800289bb 0x5e2271c51d02f1 0x14d411241798a3e 0x14762af82d8844b) (w 0xb6228fc56105b1 0x159c16c45358aca 0xb662b482d88abf 0xe5a195c56d0655)))) (q (q (q (w 0x16a423043978b06 0x151c11244618b86 0x138e2dd84e2844b 0x137228ec5bb0a39) (w 0x16f40bc44dd8b7a 0x147e2de851e82f3 0x1442284c5ab0a11 0x166c00145118b56)) (q (w 0x14d62cd85348007 0x152a281c57f0a05 0x15fc2a845478afe 0x15462bf857a8a97) (w 0x157a272c57f09c9 0x14ec286455f8afe 0x14ee09487028a1b 0x1586094867303e9))) (q (q (w 0x159619882970015 0x159e0f481e70a65 0x158633d862f0ac1 0xf8c190829905ad) (w 0x162438081f48533 0x12ac2e485c509e2 0x12f22b4c12907fa 0x11b42b6c41d032e)) (q (w 0x18f41a4834f05f2 0x19bc0fb457b86ea 0x1a14137457f8906 0x166e1318583890a) (w 0x16a60e683fd0e8d 0x12e22d5c1cd0c8d 0xc541c3456d8ada 0x14bc2c5839e8b77))))))) (q (q (q (q (q (q (w 0x4a42b481f508aa 0x14be2b4845907fa 0x15a6103819301f1 0x18bc31a870f073d) (w 0x170e19486ae8b7b 0x191e06c86eb0689 0x7da337c1950839 0x19ce33d86510d12)) (q (w 0x130425e81910ced 0x5240a585328cef 0x1bae23683568d0b 0x90627185370481) (w 0x169a381c1c904e5 0x4542e9470f8a02 0x157c2c9840c822b 0x1d7606384e68e8f))) (q (q (w 0x1d7e04c80c501a5 0x122c3b0c4db0b69 0x1d8e25084bc8917 0xb323b2c0c10691) (w 0x1c3c22147678aae 0x16414182cc8887 0x12406380d68ed3 0x1db61fe839c8ed7)) (q (w 0x8f627185370479 0xa8a3b2c32d0ec9 0x3e41a682fb003a 0x97c138401d8182) (w 0xbee24d84ac84bf 0x1b021a6c6350d81 0x684261476f87fa 0x138c293419f833e)))) (q (q (q (w 0x15aa3b8c1d30a4f 0xacc1a8451d8a3a 0x15323b9c47d0ad7 0xa1c2c3477589ce) (w 0x8c417d4777880e 0x1de601983be85f7 0x1dee027809f01b1 0x1de23bec58b0b69)) (q (w 0x14042dc47798062 0x1e0624380d70eff 0xe8a3c1c3950739 0x19d23c2c2eb05de) (w 0x1dfc24447878496 0x1e2e15983c08f13 0x12aa3c6c3950ef1 0x9ba3c7c4090306))) (q (q (w 0x1484255479184ba 0x1e4611887908f27 0x1ade20486b70f1d 0x4ae095804f02cd) (w 0x12242dc854504bd 0x1e263c480d28f1f 0x59a245c48b02c9 0x16da3b0c4890ec2)) (q (w 0x40406947958ab6 0x1e6606183528f2f 0x1e6e17282e90b0d 0x130a3cec2a906a5) (w 0xba4316479f893a 0x164c20547a185ca 0x1d7c299440b8abe 0x148a2c9c77b0ed6))))) (q (q (q (q (w 0x5923d1c1b90382 0x1a5a3d2c2710d4e 0x1bb406c47a7845a 0x1c2e385839c8ddb) (w 0xf5c3d4c2b305a9 0x1a8e35186968f57 0x137a3d6c6ed04e1 0x1dae3b5875f0ef6)) (q (w 0x9ba3d7c27d0591 0x1a9c13546c98d92 0x19d612a867484d7 0x1ec626282550cf9) (w 0xb82080c10101ad 0xc4c16a47b38562 0xf040d981568f6b 0x13f43734157878e))) (q (q (w 0xb5400c82d089fb 0x1ede15382d08dcf 0x13ca058c0b10695 0x57422044f38932) (w 0x168c3dcc39f0e82 0x1ef619a800a8f77 0x64e0c984750409 0x1ee61ca84250f71)) (q (w 0xe720dec1bd04bd 0xa8a12fc281080e 0xd4156428185f2 0x1f0611b84aa8f7f) (w 0xd66212849906b1 0x2a3e1c4c70921 0x2e407247c580c2 0xdd41a747c780d6)))) (q (q (q (w 0x1f2e20784b88f93 0x19642c484e90685 0x1d9c2d447cd8b8a 0x116c36745a9861a) (w 0x8b434e46cf88aa 0x1cce01d87328d3b 0x8dc1fe870b0961 0x1c2e1fd839c8963)) (q (w 0x2cc3b3c06501c9 0x1f4626484908f9f 0x124a3e9c4c50921 0xcd41aa47d587ce) (w 0xe407247d788f6 0x152414647d981c2 0x4fc1d5454989b2 0x2cc005413f8822))) (q (q (w 0x1f6e1cc83aa8823 0x2a3eec32d06ad 0xe543b640ad815a 0x1f7e28485628edb) (w 0x1cda3f0c32d068d 0xdd426047e380aa 0x1f9e19084528fcb 0x2b23f4c395073d)) (q (w 0x191426140ad817a 0xc841c746458932 0x14be11b852e8fd7 0xd223f6c4d30715) (w 0xe1a3f7c3470042 0xa5c1a747f18642 0x1df41ce40bf817e 0x45c1c4477d8906)))))) (q (q (q (q (q (w 0x1fd6192838c8fe7 0x1e431c47f78996 0x1fe6085875480f3 0x1e5416447fb838e) (w 0x11f41ab4795890a 0x1ffe12784c08ffb 0x1eda32bc47d0cad 0xc8420987b78dce)) (q (w 0xc5c1c748018fce 0x2016278858e9007 0x1602403c47b06a9 0x14540b3480987b6) (w 0x20360e382709017 0xf5623c83d5091d 0x9c2407c3cf0b01 0xdcc1a748118212))) (q (q (w 0xd4402183549027 0x20561bd838a8087 0x205e23d832d0085 0x123a40cc04106a5) (w 0xeaa40dc47b099e 0x18c421f481d881e 0x106c0a14631873a 0x119c1d2848e8837)) (q (w 0xa8a31ec63d0f92 0x19e23e4c40f0826 0x10a40fc32d016e 0x1302410c46308da) (w 0xddc1a447398e72 0x209618c83889047 0x9ba413c4250c89 0x44c1c848298212)))) (q (q (q (w 0x20b619883489057 0x197a14cc06b0531 0x66420f482f8196 0xd1c23684b89063) (w 0xb4a419c2f105ea 0xc34222406b80d6 0x65c20f4835839a 0x20e61ee8492906f)) (q (w 0x195a41dc1c90889 0x20641e34657866a 0xf6c159847b02ae 0x19c241ec3991033) (w 0x1dc043483f816e 0x210e12a86669083 0x1f82422c1210761 0xccc1aa4295852a))) (q (q (w 0x212619082d6908f 0x199a030c06101c5 0xdd41a3484b8996 0x213e1b184be909b) (w 0xb4437382f9054d 0xd5415d87bc854f 0x5323dec47d06a6 0x21461dd83bf034a)) (q (w 0x214e04d80a309cd 0x17361b783330b99 0x2156188831905c1 0x196a2b3c56703ed) (w 0x71c3d6465b86e6 0x1dfc06c47ad80a6 0x14c06c477f890a 0x1e2e1cc878a90af))))) (q (q (q (q (w 0x1a0242cc2130cd5 0x25437e4681845a 0x1f9c34c83908dfb 0x195e06486568d33) (w 0x114a42dc0230541 0x1ce242ec413063a 0xcb433c473986f2 0xbf617e883090bf)) (q (w 0x20ca403c32d100d 0xd943bb42f385e6 0x6f608581bc8eef 0x1ada3d6c10d0f59) (w 0x132c40046b78302 0xf1423283c89003 0xf26173879a878b 0x1af23cdc3650f41))) (q (q (w 0xdf442146bd872a 0x175c35685e28f43 0x121c33985ae8baf 0x20c609781f88d5b) (w 0x20ce0a5804902c5 0x216a421c2f90981 0x20141d0485b85ee 0x94c260486183f2)) (q (w 0xb40a64253882a 0xd94369833c90c7 0x292432c6350ca2 0x4ca052c4d909ee) (w 0x2e43b341338302 0x32405480e089ef 0x219e08e80e48ecf 0x21a60ce81a50889)))) (q (q (q (w 0xd4a435c62f0a75 0x1c3201ec039007a 0x18ca436c47d0566 0xc5c170463383ce) (w 0x13142474317863e 0x98c414486f88f6 0x1f4e23d87d29053 0x21c624984790bfd)) (q (w 0x3da3c5c3d10f15 0x1c00f801b01d2 0x16c26c84f48037 0x13bc288814c80b7) (w 0x3de121871081d3 0x7e20a6c2f71085 0x4741c842f78252 0x6640cb80f889eb))) (q (q (w 0x32c01e80de8333 0x55415d83c681bf 0x684215415588fa 0x210e13f86ae8e23) (w 0xa5e14b80bb069d 0x1302392c1470e49 0x1944296487386fa 0x14b62dc85af09e2)) (q (w 0x59a43ac3770715 0x1141e048778252 0x29c07040458786 0x15408380d890f3) (w 0x21f624c863690f7 0x1c5c261487f8c7e 0x220e05080d49103 0x19a23eac47b0fa9)))))))) (q (q (q (q (q (q (q (w 0x2ec4334885880a 0x221e1fe844090cf 0x1d522b8c5710755 0x222e0db88898212) (w 0x1fba446c32d1099 0x2042447c375065a 0x30c3c4481184c6 0x61c0c5839e9123)) (q (w 0x8bc11a85249127 0x225e14186bc912b 0x9ca44cc05902cd 0x1394289489b83e6) (w 0x227e09081fa913b 0x171c2c885890f75 0x1eee1ca85bf0b8a 0xb1a450c0a10ce5))) (q (q (w 0x382370c39d0dc2 0xffc33440b7816e 0x98c27943ff8802 0x1eee3dd84a89147) (w 0x9b2452c12903e9 0xd022e5c87d0b96 0x25c35748a78506 0x22a60f381f48d5f)) (q (w 0x22ae05082830ce5 0x1514456c2371051 0x14ca457c4850b72 0x7040b345338d6e) (w 0x14741874125824a 0x147605086ac861f 0x158a356c25d0f3d 0x16416646b78ed6)))) (q (q (q (w 0x22ce19183889163 0x9b245ac1a302c9 0x8cc25548b78392 0x22ee33488b98936) (w 0x19a245ec22d0981 0x71413648bf8306 0x11140c2843e9183 0x14d42bc836a9187)) (q (w 0x10fa462c2eb06d7 0x18d420184a905ce 0xb9e2da85a30b5e 0x231e130825d0a45) (w 0x1ffa38ec71d0c6d 0xef2464c4cd06fa 0x14dc11f48cb88aa 0x69c1de453789c6))) (q (q (w 0x44405b41a38346 0x69e141864e816f 0x231a327c2bb0795 0x132c34548cd89ca) (w 0x19d61be8674919f 0x102425548d18996 0x59c0ce814e8813 0x14c0b348d382c6)) (q (w 0x96e12d864491ab 0x12aa3d0c4cb0f41 0x4cc0b248d78936 0x4b40fd413382c6) (w 0x8e420448d9846a 0xf5c19082d08813 0x103c1f1845285a3 0x48c11a81fa87af))))) (q (q (q (q (w 0x236e0c2816688a7 0x13ba1cbc55f072d 0x22a246ec1c30376 0xbac2a448a98466) (w 0x1d622a4c33f0682 0x103c333822d113e 0x227e26586008eb3 0x237e1cc83cd0751)) (q (w 0x177a470c1c9088d 0x92471c5f30142 0x8d4291402580ea 0xe541d048e5845e) (w 0x17ac05085f491cf 0x23a61fe83a28beb 0x210a475c08b0015 0x109c2614285850a))) (q (q (w 0x130c388826c9087 0x135426586108e23 0x23b621384408c23 0x23be0fb81870261) (w 0x16a211ec18b0479 0x1ba22d4c28300aa 0x10bc1e146e9826e 0x1ca612a872891e3)) (q (w 0x1252479c41902fd 0x14842e048f5899e 0x2d436e82068a43 0x23e62a285a691ef) (w 0x23b247dc4230785 0x11e441c48fd833e 0xeac01086da9073 0x100c4424021875a)))) (q (q (q (w 0x22161bd82e08db7 0x13f406b48ff86e2 0x1ad615086b489fb 0x24061b7837905c1) (w 0x19ca481c4230789 0x6a40ac46738026 0x24161b2866882b3 0xe42483c3e90925)) (q (w 0xa9c3f34909863a 0x240e1548902854f 0x7dc0fc82350261 0xd04462833e9217) (w 0x243e1be838c921b 0x19da0c3c1870a6d 0x20242fc41ab8356 0x15c39b49118bfe))) (q (q (w 0x244e05a85f28e6f 0x234c0b3851111b9 0x237610685f291a7 0x14ea48ac105071d) (w 0x15dc2b984f10b16 0x7ec340853a8ae7 0x1a061f3848e8a77 0xf5a020c041078d)) (q (w 0x7a42a443d78642 0x245e20a817e8a93 0x1b82481c1471205 0x1b8618483fb0552) (w 0x78a3edc3cd0fb5 0x2060438081035a 0x12e20d6c4a111e5 0x15b20f1c4170706)))))) (q (q (q (q (q (w 0x6b4260438385ea 0x12e20d6c247097a 0x6fc47243838706 0x23ce1be81ac8adb) (w 0x1f0a0f7c0b303dd 0x11f43c5491988f6 0x2176265885c8f17 0xf5a48dc4cf0fd5)) (q (w 0x19b21ebc8010996 0x199420e480184aa 0x1fbc15184bd032e 0xd1c17c8495074a) (w 0x118c1ba84b908ce 0x246a0cbc4c70922 0xc041e043a5820a 0x13042508916883b))) (q (q (w 0x177a233c247097a 0x15406c44a18436 0x4242f64665821a 0x245e0c584408bdb) (w 0x13f248dc12703f1 0x18da27ec053021a 0xb3c29846379196 0x9543b1817e859f)) (q (w 0x19ec317853a8a63 0x4bc2b3453b8252 0x21aa3b1c8d903f6 0x131c247486b8cf6) (w 0x53e016814e923b 0x19e23d7c2a90f5d 0x1ffa48fc0af0662 0x10bc22847ff8702)))) (q (q (q (w 0x9e40ec86769243 0x19de02c877e83b3 0x15b6137856d04e1 0x6ac13d4923918e) (w 0x71446341ab84ee 0xe6409e86ee84ef 0x1d8e4728762827b 0x9de137827704e5)) (q (w 0x4b60fd812d0acd 0x248c13b817511c9 0x231e0f381f684ef 0x9ca491c32305ad) (w 0x249611a81fb0302 0x59a493c1170fed 0xa6c1704929838e 0x133408c81aa9257))) (q (q (w 0x226c0b341ab849e 0xd2415b85649137 0xade1ed82d505ae 0x11c419887330015) (w 0xadc1a4834f0032 0x6aa00cc47907b6 0x9743d141ab86fa 0x226a15bc27304de)) (q (w 0xb8216bc5450a36 0x1bf40fd4565863a 0xa8c42646fd8ac2 0x12ee23584ba8f47) (w 0xd1a44dc27d0d89 0x20140fd492d88da 0xdd43f787a2900b 0xc4618883868f47))))) (q (q (q (q (w 0x2132497c46d0f45 0x1f9425e828108da 0xe0c179892e909b 0x18f433c42f386ea) (w 0x14c405438386ea 0x14ee29d81290396 0xa2a129c2530a61 0x6e4138428b85da)) (q (w 0xbb602b89288373 0x5820dcc2610371 0x18bc3dc414f829e 0x168c2d685910b5e) (w 0x24b425e41618b6a 0x740c980f88a63 0x64e02786f2803b 0xebc1d8839907ed))) (q (q (w 0x59c13e83fb0242 0x72c02b873d088e 0xc4c17043af857e 0x1f1416943138636) (w 0x27404b84e685a7 0xed61da84608637 0xbd617a82f10751 0x23521fbc1171165)) (q (w 0x19bc102463d8396 0x5f60be82528cdf 0xa0c430845f0cfd 0x10b43a842538252) (w 0x17242a28828885b 0x19fe3e082370cf3 0x1e5a39ec1190fd9 0xd6a3a8c0a101fe)))) (q (q (q (w 0x1aa419f4327864e 0xf0c35f83c086b7 0x12f407685cc8d53 0x3b61b7838b093e) (w 0xdbe16c80c50eb9 0x127e08481070ba9 0xd4235fc3fb1191 0x6740b342b18562)) (q (w 0x1bd609480590dea 0x1e0a3aec62f0f05 0x232c26147978506 0x13b61b184ec8f73) (w 0x13a23e2c6e70015 0x18bc260834107f6 0x99c42147ed8ca2 0x1c7e08c871e9017))) (q (q (w 0xf2a188c37d0621 0x218623e835108e2 0xe2a459c30105c1 0x23561be84cd023a) (w 0x1334076831105c1 0x1bae23186ea8623 0xc46266871f0621 0x35c016802f077d)) (q (w 0x11d41a8471f8f1a 0x14fc414492988d2 0xebe18683ae925b 0x103629285950819) (w 0x59a2cac3cf0759 0x9ae0e3805704d6 0x172a498c23704d9 0x43412c45cb8392))))))) (q (q (q (q (q (q (w 0x12641fe867e84b3 0x94c22d88a69267 0xf5626783d488b7 0x1a6a49ac40f0fb5) (w 0x24de24085af0c6a 0xcfa412c37b1049 0x26e04d89398652 0x14f249dc09501c9)) (q (w 0x149c0e7487f90fe 0x116e050845a8a4f 0x100e13f84030c59 0x18b61de87bf0775) (w 0xd36244834d0b5d 0x19ec31787011061 0x9d425e412f825e 0x3bc42642758716))) (q (q (w 0xdd42bd82f30722 0x1c061fd887285e7 0x9ca3dfc36d0715 0x215a426c1cd021a) (w 0xddc3b24857821a 0x21ce01680d48ecb 0x100a49ec2c10739 0x27c272440386ca)) (q (w 0x6cc219493f8132 0x220a4a0c3c70782 0x7cc3c9494380b2 0x18bc31a88a70746) (w 0x13721d1c2830ca2 0x1bdc4524945812e 0x15ea37bc67b0c6a 0x69c19e43838706)))) (q (q (q (w 0x10b20d3c6510c5e 0x724498442d8572 0x8c00f834a8af7 0x1040ab434b865a) (w 0x11f415c83508083 0xdce1b98908914b 0x3e2058c3310161 0xa3a079c0f3044e)) (q (w 0x133c1c3422785ca 0xe642ca428f862a 0xb4615982d08663 0x21ba125c24b106d) (w 0x6040fd459587da 0x42c40649478306 0x204e14d8812901b 0xe1c06e830106a5))) (q (q (w 0xdec03c43018716 0x98c351407985ba 0x1a8e08d87f485bb 0x1fd606580c90015) (w 0x1e7c220814907fd 0x164431f85a30e82 0x98c138853d0a86 0x1ffa3a0c1c90212)) (q (w 0xe041a387ef0502 0xb82140c4c9065a 0x3b42d989011212 0x131c44782f28fff) (w 0x242608b839085e7 0xe2c1b888031109 0x155c4704885822e 0x1b6c1b384a88aaf))))) (q (q (q (q (w 0x14d42bc826704ca 0x6043f443678932 0x190a0c0c4010e36 0x17142c88589127a) (w 0x9e2200c3950b7e 0xfec2b842438486 0x11dc1af84a284f3 0x22c1aa422b8456)) (q (w 0x1ef404784768117 0xcb4045834906ba 0x10b2045c39908fa 0x12c26f408f88fa) (w 0xaac142435d80a2 0x164431f871c86bf 0x6cc1e3442d884a 0x11f4159839907a2))) (q (q (w 0x23a0d9c4310866 0xbc157408f879a 0xcf21e3c2c7059a 0x1ff2218c09f0b86) (w 0x1d742cf44a38576 0x205c47588068a6b 0x190e0c182708af3 0xcb43f785790ce1)) (q (w 0x18bc31a87928af3 0x109429a84408e3b 0x1c05980788a6b 0x13a445340798226) (w 0x18bc328828307fa 0x11040d286688ebb 0x25123fec1c90e0a 0xcd40664807813a)))) (q (q (q (w 0x11040a388fa91c3 0x31c46648eb82ca 0x31c26f48cd818a 0x1643ca48fb818a) (w 0x1b0e19986c28f2b 0x96a49ec1090efd 0x8b4381425b8846 0x204408486f08e07)) (q (w 0x1d163a287528de3 0xcc23a9c92b0751 0xe6449587530836 0x10ec325441b879e) (w 0x151413684c30342 0xbbc2d6863f0b72 0x8dc34b84990f82 0x8f2325c5af0c6a))) (q (q (w 0x47c401423d8446 0x237c42d8934928b 0xbbc2cb485b881e 0x126434884ab0e22) (w 0x16bc31a85b90a8a 0x165e24185ad0c7e 0x12aa218c4310689 0x1c4611c826d030a)) (q (w 0x1bea09ec3d30279 0x83438446fb88f6 0x7be08781ee926b 0x10a493c37d124d) (w 0x131c1c143338666 0x2526065800a8707 0x13f20d3c283034d 0x133413a44fd838e)))))) (q (q (q (q (q (w 0x76060801c84eb 0x3ca1d7c15b075d 0x1aa2079c2fd0332 0x66622783c30352) (w 0x11820d4c315060d 0xa4c17042fd872e 0xa4e168808f10da 0x1e003800900e5)) (q (w 0x1f6407280170015 0x5e26587e48013 0x662039c0af1059 0xf040a0813b059e) (w 0x237c3ed839908fa 0xf8440d4141879a 0xb3e1be838a8333 0xc6415e42d1822e))) (q (q (w 0xb6c1c3882106a2 0x19f2183c46d08c6 0x89c1644315845a 0xfb440d42278596) (w 0xc661bb85788593 0x24ea1cbc5570ed1 0x72440843c18226 0x15dc22e8518889f)) (q (w 0x284094845b04a6 0x116e3ba822684a7 0x1eca28cc4250e81 0x1435a4577904a) (w 0xe644a0815705b6 0x8b41b1856882af 0x18606580608d6b 0x11b423a866f0c55)))) (q (q (q (w 0xe0412a83490522 0xe543be42918182 0xabc28f854e8703 0x15d418580310772) (w 0x111c382844101aa 0x13ec28a85550b3e 0xa0c3ae83fd0392 0x235c3fe444780b2)) (q (w 0x18bc2cf83fd0806 0x1634330858b0b8e 0x8c4482833c88eb 0xe742c684750cc2) (w 0x6941e585c30726 0x51c15480350846 0x1c140928575110e 0x14542aa859f0256))) (q (q (w 0x49602c81c907fa 0xcc2095c1070ed5 0x51c090846f0f5e 0x1aac28b81651132) (w 0x150440841a580b2 0x6e42c941a5834a 0x1b0411e84ac867b 0x3fc35b423d8932)) (q (w 0x229c15483268797 0x156c2d786510dbe 0x41c3c043278b6e 0xddc3f9447580aa) (w 0x12ac0c18440895b 0x11140c285268957 0x2544114185887e 0x147e2e183408a2f))))) (q (q (q (q (w 0x4fa293c2eb0da5 0x102a09fc399079a 0x1e8a2aac6691086 0x32c251458b865a) (w 0x164e12485f28b1b 0x1d6a0afc1f302bd 0x17e41f685c389a2 0x126c2d8462b8c02)) (q (w 0x46443a449b8466 0x129c44d834e8cc3 0xacc169466f86c6 0x18400542d38cae) (w 0x2a030c7c70ece 0x28429646b78fb2 0x1b4e13e88448a5b 0x1a6c3a0c18903f5))) (q (q (w 0x99c334423b8476 0x1344219469b84ca 0x87406d87bc8867 0xea415082db0866) (w 0x50c0bd81950d52 0x11e441e8021003e 0x7e40783cf0732 0x128406dc4990cfd)) (q (w 0x181409b83ab07f6 0x17cc1e783990dd2 0x169410b85f70422 0xeac14d841e85b7) (w 0xa6e1e783990662 0x7ea1b6c36d0af1 0xfec04a87c10c9a 0xdb417087531026)))) (q (q (q (w 0x17cc30282370932 0x48410b85f70422 0x5a41e1846f060a 0xe6423c83cf0b4a) (w 0x55448f800a82d3 0x4f41e7839902d2 0x2c046847682d3 0x12d40aa832d0ce2)) (q (w 0x5a41d5829b0966 0xf3c1cc8479027a 0x107a046c2db101e 0xcc41d582f9098e) (w 0xb6c40783cf0732 0x556263880e827b 0x8dc0fd867b1259 0x4f409081550c0a))) (q (q (w 0x86c04685fb11c6 0x17dc10885f30942 0x203c26785a5042e 0x7c40d286a0811b) (w 0xaec02084a2827b 0x24ac058841a82d3 0x2294005808b05c2 0xf3c046832d02d2)) (q (w 0x1bba045c4790732 0xf3c1cc808b0696 0x24c432487c08117 0x16408487a48163) (w 0x7c413c80b082d3 0x72413181690d42 0x133c26986010bee 0xf0c0bd81470932))))))))) (q (q (q (q (q (q (q (q (w 0xf3c1cc84790d52 0x18142f885a5101e 0x2c6046883d0bf2 0x15c408988ff01e5) (w 0x55c15c871502f6 0x20f41e7839908f2 0x874045801f0162 0x4f42d28269011a)) (q (w 0x17e42f884370b4a 0x17da00fc08d107a 0x203c00f808b89a6 0x7c0e4808a803f) (w 0x7e04685f1101e 0x203c00f84cf0c01 0x274357401f82aa 0x23611786328117))) (q (q (w 0x2c60dc88e5056d 0x21c2079c4c701d9 0x4f61ee83b3042e 0x55647186d10681) (w 0x131c2f989330c09 0x20e42c082110942 0x180400f85fd07ba 0x55209ec13d0bee)) (q (w 0x5562fe86d109d2 0x2c3f7832f062d 0x134c1bb80730722 0x174c08a88d3004e) (w 0x146c278863d1152 0x874094839f0b1e 0x1641fe80cf0be6 0x9e2fe87650be2)))) (q (q (q (w 0x1c142ba87270881 0x171c28d86ab0b46 0x8b439185c90b8a 0x16842e98117003a) (w 0x3041bb834f04fa 0xafc2fe83fd0be2 0x11e410685f70392 0x198200ec5f1003e)) (q (w 0x254337407389a6 0x4a431785bd10d6 0x74039821c822b 0xecc01384550726) (w 0x7c30080cf027a 0x641978854803b 0x87406083770692 0x742fc880909a6))) (q (q (w 0x87200cc0cf027a 0x4f440484c90522 0x6430280cf003e 0x22340fe814c803b) (w 0x9e26383830b16 0x7401382810439 0x1814067801f027a 0x207c30240198032)) (q (w 0x17f42f885f70a5e 0x177c3508219003e 0x6609e86010032 0xde400ec31f0721) (w 0x46c401802785c2 0x1b14116870080e7 0x59c28a862f0ac2 0x3cc03985d300ae))))) (q (q (q (q (w 0xf6c48886d10252 0x642fd83b3091a 0x17dc29786050392 0x4f42f886010432) (w 0x7c2fe80cf0d42 0x15c263858080af 0x1a842fb852f0c0a 0x4f42f880cf0432)) (q (w 0x15e00f85fd0c02 0x226404a81210ce9 0x131c280851b0cca 0x16a43f186050aba) (w 0x7242ef82530be6 0x13ec1b187ec80e7 0x174a060c0d90c8e 0x23742fb8073110a))) (q (q (w 0x17e436885df04a6 0x2020abc5fd0be2 0x3e41288639000e 0x45c18f807706f6) (w 0xd4c2388040800f 0xb82020c2b9114a 0xc242ab4007800e 0x1c3415483890aea)) (q (w 0x45c020800706e2 0x18141fe8447012a 0x174c0ab84c7091a 0x17cc46e85f700e6) (w 0x11e42fc86d104a6 0x17f4300813d0be2 0x177c00c85fb003e 0x11e42b5400780ae)))) (q (q (q (w 0x4f4003881908e2 0x1e4c04a86b4800f 0x18d43ae8587022e 0x17dc1fe81250c5e) (w 0x17f412985f30506 0xc342e9830b0be2 0x6448c86048033 0xe5a00cc01f08f2)) (q (w 0x6448c860507fa 0x17dc2f8801f0bfa 0x6438c85f88033 0x1c300813d0e12) (w 0x6dc3a7882a8033 0x8b41a1827b06c6 0x13c417b81fb08be 0x167c2c7811d09a6))) (q (q (w 0x21ac2b986c50bee 0x1061fe81290a5e 0x194364810b0ba5 0x1f642b4800b045a) (w 0x44c05a876701ca 0x15e2fe83fd06c6 0x126402b87cd0edd 0x17cc49a85f704c6)) (q (w 0x18141fe85f10082 0x23a2020c5fd1232 0x15142c4826d0e26 0x15c3b785c90b8a) (w 0x17dc13181c90932 0x18142fe85f1126a 0x10602080951232 0x17cc29787090bed)))))) (q (q (q (q (q (w 0x17f448c86050082 0x642ef85f10c02 0x4f400387190da2 0x32c2084019803e) (w 0x17ca020c0e501c6 0x17dc29780578eca 0x180423c849109a6 0x65c302813d0be2)) (q (w 0x17f400380190bf6 0x8e42924007803e 0x4a433d86fc8033 0x7c1b186f6803f) (w 0x2843318258803f 0x1ce131826a80cb 0x1a62003c3d5000d 0x1a5c3e0836307f6))) (q (q (w 0x19ec278853f0b92 0x20611b84990642 0x1482092c37d1211 0x4f61fe862f0c6a) (w 0xe8a0abc6f91175 0xff409e875d0672 0xff4141871c827b 0x65e4a487bc82d3)) (q (w 0x65e0cb80c90f79 0x9243b380150d6d 0x696088868f016a 0x1ada0fec7330e85) (w 0x84c3b380b509ee 0x1b9a05ac10f0be6 0x45c00e420d90aa 0x84608b838a803b)))) (q (q (q (w 0x1cb2109c31f0fe5 0x5a43ae88e9045a 0x17ca0b4c2830c5e 0x8bc32a42498dba) (w 0x47c4a2802684a3 0x5ec21087e6804f 0x1edc2258435035e 0x131c3ad41af8642)) (q (w 0x9e600385fe84d7 0xa06131887f1051 0x8dc14042918c4a 0x180442685d28537) (w 0x18d4482876e856f 0xc1623d870c85b7 0x8fa00ec37b0039 0x21b4106423f8a72))) (q (q (w 0x7b60f685f2841b 0x1112085c10b1145 0x17ca18fc427033e 0x62438d420b8416) (w 0x149c18582cc8313 0x4d609a85f2865f 0x17ca0ffc1ff0be5 0x8042f942038406)) (q (w 0x81610285f28403 0x17ca103c2070be5 0x2a42f940bd817a 0x2e605c85f28153) (w 0x17ca104c2090be5 0x7ac2f941398272 0x91612285f283d7 0x87209dc13b0be5))))) (q (q (q (q (w 0x7c410f421d83e2 0x50e0f88142843f 0x24212ac2550be5 0x1cc42f9409183e2) (w 0x5600a85f28663 0x17ca0c6c18d0be5 0x1cd42f9434b8e7e 0xdb63d885f2869f)) (q (w 0x17ca1bcc7870be5 0x2b42f943838d16 0xe5e42c85f2815b 0x17ca1d1c7a10be5) (w 0x23442f943cf919e 0xf6e0f885f487ab 0x17ca1eec8f70be5 0x19b42f944118e52))) (q (q (w 0x107e40085f28837 0x17ca0bec17d0be5 0x92c2f944218df6 0x10ce49a85f28497) (w 0x17ca21ac6b10be5 0x1842f941418282 0x4fe09f85f280c3 0x17ca0aac1f102a9)) (q (w 0x5a42f941a5834a 0xa24344883082d3 0xd0422f86e283e3 0x46008800f0513) (w 0x111e31080070c39 0x12641fe88fd02ad 0x16b431f85af0c6a 0x55e3bb85b50b46)))) (q (q (q (w 0x7ea225c33905f9 0x13c42d780a30ce6 0x11fc1d7446f8b72 0x156c2dc851b086e) (w 0x12042da85a30b6e 0x59439282ca88e3 0x11de04e891a8597 0x1104111819f117d)) (q (w 0x19142da85a3126e 0x120c17385ad0c7e 0x91410244798932 0x8c400c424583d6) (w 0xacc03582d28033 0xb4e1fe847880d7 0x17fa246c86d0bfd 0xb82250c32d114a))) (q (q (w 0xcb432d84a1091a 0x1286196865a891b 0x33442387b306ad 0x20bc00540438086) (w 0x2ae14b80ab019b 0x12fc2fb822d056d 0x1db41fd86051192 0x18bc2fe86010702)) (q (w 0x120c2dc85af0a8a 0x177c1fb84630c06 0x11ec196834704fa 0xa5614a848d0156) (w 0x11241b081a905c1 0x1fc41c482d501d6 0xe401f82950642 0x128419682b50cbe))))))) (q (q (q (q (q (q (w 0x2bc05f800b08c6 0xcb405580af0086 0x220201cc6710942 0xddc01c403f8932) (w 0x223c3e4888c8073 0x1e2a00bc039002e 0x133c1cb40438366 0x19ec328835a8157)) (q (w 0x2fe09188da815f 0x19a2075c0490ec1 0x714185863f0f3e 0x14d43188585037e) (w 0x10941ca82830f2e 0xa5648980e48353 0x139a14bc37305c1 0x23ec06b42b5805e))) (q (q (w 0xd601a80e8856f 0x9b21a3c22f118d 0x9b60e284410316 0x3e21abc0a10cc9) (w 0xe3203ac075017a 0x48414440f98996 0x2841d483ab04fa 0xc1419982bc8513)) (q (w 0x21a4465430588f6 0x18fc2c88425063e 0xc7e2da85a30b5a 0x22ca1adc6430b05) (w 0x11b41a88387060e 0x11542a7862c860f 0xd463cf84c302f2 0x6760cf819d1195)))) (q (q (q (w 0x20d21b0c4cb0fe1 0xb7c18243738e1e 0x9fc3ef42df800e 0x14b41a280130262) (w 0x4e2d786510142 0x9aa182c6d50409 0x6fc408426b87ce 0x28e05181f08703)) (q (w 0x125c22a870b097d 0xe3608987fe83e3 0xe5e26582550981 0x1b0a1f3c4a70689) (w 0x5a048c5cd0122 0xc0c20e4449849e 0x12f40a6892e883b 0x2c20a6c3750a62))) (q (q (w 0x18da058c19309ca 0xdd621285910c7e 0xb34163800d0569 0x3401780a4856b) (w 0x1812006c2cd058e 0x32c05b40a58d82 0x5ce0b985f0816f 0x17c20d2c20b0349)) (q (w 0x76c13d413b8276 0x7b410141db89aa 0x241c2f841ed8152 0x17e02f85f08407) (w 0x13d2105c0c910f1 0x9ee170837b063a 0x1c22236c0c90fad 0x5c42f842198432))))) (q (q (q (q (w 0x88e111879e82e3 0x14dc0fc845d1125 0x7042924187830e 0x2254137827304ba) (w 0x53c3b0425d8372 0xdf420a8396829f 0x1056265867c84e7 0x84a1f8c3f10be1)) (q (w 0xdf41cb421386f6 0xf5e01c83d6872f 0x42a013c0ed004d 0x6840ce410b839a) (w 0x68601c82f2833b 0xc1a008c09f0021 0xe5438f42f388c6 0x7e08a801e860f))) (q (q (w 0x17c208ac21b0be1 0x7742f8421b87de 0x4d609a85f083bb 0x17c20eac1d50be1) (w 0x7842f841df83be 0xfa61f485f083c3 0x17c21f7c3f30be1 0xf4c2f843e587ca)) (q (w 0xfae1f585f087a7 0x17c21ecc3d90be1 0x85c2f843df87be 0x82610485f0842f) (w 0x17c20ebc1d70be1 0x1c42f8406f80de 0x1a603485f080e3 0x17c2033c0670be1)))) (q (q (q (w 0x18c2f8405d80ba 0x4e609c85f080c7 0x17c20a8c1510be1 0x4dc2f8415382a6) (w 0x5ae0b585f0826f 0x17c21f9c6cd0be1 0x5bc2f8416d82da 0x5160ad814482df)) (q (w 0xfe20a1c15b0285 0x56c1fa43f982b6 0x8760ad821c87eb 0xeba0adc15b043d) (w 0x4ec1d6421f886e 0x1236062835c875f 0x11ec250c1150925 0x45410d88f48947))) (q (q (w 0x1e5c1f388aa894f 0x18bc32880a10506 0x22a4018853287cf 0x4a429586f510ee) (w 0x133c24844b380b2 0x12fe22f8548896b 0xd04146c2eb0519 0x130619087a885d7)) (q (w 0x13263c6802d1105 0x139222bc4571219 0x5fa274c93f1272 0xb820eec1dd03ae) (w 0x20542d987eb05be 0xdc04144f5899e 0x1a44334037810e 0x7e1fe801e8107)))))) (q (q (q (q (q (w 0xd9a043c2630c95 0x18d4212882705ce 0xd9e24c84830b5e 0x1f1227bc2351181) (w 0xe640d9830303fa 0xacc23e878b07a2 0x25c0f481f88367 0xbc01980d483fb)) (q (w 0x123c1fa81148067 0x128a181c0070922 0xfcc24943d187d2 0xa7437f448f87de) (w 0xd2434e8200853b 0x2de10a80b68403 0x6ca249c79d0859 0x2e41a544a38cae))) (q (q (w 0x4a440288968697 0x2e409c82068a2b 0x4e6249853c8173 0x21bc3e9821d0435) (w 0x148619683548927 0x384071805f0d0d 0x5cc0ac81708a5b 0x14c6172830e82b3)) (q (w 0x2a299c233118d 0x17c034816b03da 0x984214865c82d7 0x130c0d1866884c3) (w 0x68e24c83950e2e 0xec0bf813502e5 0x54c478413582a2 0x1b84228453587b2)))) (q (q (q (w 0x75c1e28393089a 0xf640a9842f0a6a 0x8b413e851c878b 0x10be05086670eb2) (w 0x17f41fd88bd1155 0x1944317842f02aa 0x121c2dc85af09e2 0x2072226c5f90bbe)) (q (w 0xf9409d82550976 0x8e01181428977 0x3320a0c40f0281 0x46412140cd8532) (w 0x4d609a816c8487 0xa5a14cc5b305c1 0x9ea14bc5b30f7e 0x9ee08e85b30e42))) (q (q (w 0x4de20c81370755 0x17c20cc0690015 0x6440ca81728a73 0x2334272856c8323) (w 0x4d420c8172832b 0x244c1ee824503ae 0x4ec10781ed07ca 0x1dc03d82e0826b)) (q (w 0xde18b8037010a 0x1a92009c9050025 0x6f427740778222 0x1d7c06388fb00b6) (w 0x284492808d0022 0x1ee156885080b7 0x15da042c395060e 0xfdc08b82d506e2))))) (q (q (q (q (w 0xc120ebc32300de 0xec41d5827d08e6 0xa560898294860b 0x174a09ec2830279) (w 0x20dc103432390f6 0xeac1d6802105f2 0xec61cc83d30276 0x81a1eec1eb03fd)) (q (w 0xeb401082f90496 0xe641e9813b0756 0x225c2fe424b8412 0x7e43698344875b) (w 0x16bc32885b909e2 0x137c24d84ee83f3 0x1f3c2e944738136 0x1d24102449b82b6))) (q (q (w 0x11c436840bd817a 0x12242db855b0e6e 0xd3c01044df8bf2 0x10d605684348a93) (w 0x1b2c22283f91205 0x72c18684710e0a 0x156c2dc851b08fe 0x120c2da85a30b6e)) (q (w 0x10d62c984348397 0x11162fb81a50bbd 0x11c62d8818b0951 0x14427288e50acd) (w 0x1e243bf80c7018a 0x16e42788545124a 0x3140ca45578912 0x13c42a289250f12)))) (q (q (q (w 0x31c02884890b72 0x16e4280878901b2 0xb5c33b40c58912 0x12cc22d419580b2) (w 0x64c06b8097018e 0x13c428d85010cee 0x16bc31a862f0b72 0x16424485b70ab6)) (q (w 0xb16162851e8327 0x942111c2230a6d 0xfbc250425183ce 0x116e10d886e85af) (w 0xabe15788070a9d 0xb82250c21b0eb5 0xeaa259c7b30f6a 0x201435e451f87a6))) (q (q (w 0x103c144455d8252 0x50a2b0c399079a 0x43c036414384ae 0x207401183a880db) (w 0x17ea011c7cb08d6 0x103c011410f907e 0x5a011c4c507c2 0x186c42f829701de)) (q (w 0x25418a855c84af 0x19c43f7827d0546 0x8c2ca832d0fc2 0xa8e262846702f6) (w 0xb442ec810d00e5 0xa8c30985e511ca 0x95c094819b0b2a 0x1314233817b0046)))))))) (q (q (q (q (q (q (q (w 0x17fc262810f0942 0x8743354023800e 0x20ec47c825c82f7 0x184c186810d0e5e) (w 0x131c168826b0bb2 0x15e430f85e50c36 0x1a9c13b4257800e 0xb442ec810d0c7a)) (q (w 0x15e430f85e5098e 0x95e08782570252 0x97623d83e91239 0x95c2fd81a18342) (w 0xda42be85510046 0xb7a011c363094a 0x204212bc4cf0fe2 0x14c0b384db0a86))) (q (q (w 0xb8400e85d9038e 0x133c30d812904ae 0x15e42f28199051e 0x20ac12b85648547) (w 0x206a168c28f099e 0xb4415183158436 0x179414d861e8547 0x18141518579088e)) (q (w 0xd8c011810f0537 0x34445084fa8047 0x4a403940d18142 0x3442f185e70ba2) (w 0x1415e86eb0186 0x3c417f827d054a 0x20ac1c885d7020a 0xc7400e84b9045a)))) (q (q (q (w 0x116c17084130cfa 0x16540cc828f01e6 0x160038337098a 0x872039c37306ad) (w 0x1c0a068c91904d2 0xbcc2d384bd0a8a 0xe1c08283091076 0x50c3ab40f18716)) (q (w 0x105c0f182f10e72 0x2154170830300f2 0x344089882b0602 0x131c079891908f6) (w 0x1ce03985d2821f 0x180421285df0bf2 0x844087811507de 0x1448c84c7123a))) (q (q (w 0x11ec00383630bfe 0xc741c340058046 0xa3c267825705c2 0x176a0f1c3630287) (w 0x1454032861507ee 0x14bc31383db0bd6 0x172a032c2370252 0xa8e2f5825784c6)) (q (w 0x42441480590dd9 0x1f52152c2810c2a 0xa8c05082a5043a 0x1552152c23704d2) (w 0xaf629e84050c7e 0x98c40880db04a2 0x189c05081c90212 0x1c1cd82a50bd2))))) (q (q (q (q (w 0x19414842a58932 0x189a032c2370546 0xa9403286230a5e 0xd941b181e3000e) (w 0x19601180050c0a 0x17fc11b82570c01 0x1941b182d1000e 0x1ca032c0050c0a)) (q (w 0x1ce16f85f9062e 0x18fc33d8741007d 0x20a4128853d0a7e 0x17ac084826301b6) (w 0x177a0f1c23707b6 0x8dc0f182918502 0x9441fe82bc83c7 0x42413180db1052))) (q (q (w 0x78c2f486270142 0x50c11b80070932 0x11b429c804081b7 0x19406d8113022a) (w 0x8c002860506ca 0x3bc14b400586c6 0x8e42f80170996 0x1f8a002c0050c05)) (q (w 0x19aa020c3570dca 0xaac0454065842e 0x3be1f7849481b7 0x50e26d85590595) (w 0x9d2032c4d300c9 0x1c48c80f305e6 0x1cf430141e389a6 0x110c06c425186c6)))) (q (q (q (w 0x182425c80a107f6 0x1834212857905e6 0x181c18680f3000e 0x14ea079c0530c1e) (w 0x9ac304860b0142 0x1d1424f80f30072 0x181432082110baa 0x17da079c60f0bc2)) (q (w 0xdfa002c00504a2 0x9ea041c0b70106 0x8642fb40b789aa 0x946194835e8423) (w 0x102a13ac77102c9 0x18d41a284a904fe 0x46414b427b8ca2 0xa8e24c869284ff))) (q (q (w 0xf5a152c6790d2d 0x132c076885d0f66 0x836159820c857b 0xa72152c2370549) (w 0x14e403b40bb8176 0x1de29680c90fea 0x15ea10fc5a3043d 0x8dc13186970c92)) (q (w 0x5240ce8164853b 0xb2e35d834482cb 0x19442c88707067d 0x36416084fb09f2) (w 0x94436542c18c8e 0x13fc3288559067e 0x94602c82cb09f6 0x1f42165c6ad0069)))))) (q (q (q (q (q (w 0x4942e942d1842e 0x131c212804100e6 0xb442fd86d10bee 0x11ec0d0825d04f2) (w 0x10630086030bbe 0x17fc2fb82370521 0x11ec0038203042e 0x1dbc200835880e7)) (q (w 0x1834092c42507fa 0x24cc31141a18c16 0x1940d082370502 0x1ce302800700e6) (w 0x16fc31f826310f9 0x1942f082370d2e 0x181400380730bd2 0x194152860e80e7))) (q (q (w 0x1430280730bd6 0x17da020c0410c06 0x17e2032c5fb09c2 0xc6430140418082) (w 0x78e1be81e280e7 0x97618489150581 0x3ce252837d01e5 0x131c003837d01e1)) (q (w 0x78c0798279084a 0x10416f86010c06 0x1e644a140f18c06 0x9741c782511166) (w 0x28408c838b06f6 0x17fc02c84250bf6 0x19416f800709a6 0x1407886050c02)))) (q (q (q (w 0x10603986030082 0x177a032c29d0c09 0x392020c5f90082 0x15e41c288170d2a) (w 0x14e408a847b0922 0xf04367407388da 0x188c14183fd0962 0x17f2072c2370c3a)) (q (w 0x18040d080e5024a 0x14e41e88219000e 0x4543e1860508da 0x180c002807308f6) (w 0x43a039c5f90082 0x4e413840e586fa 0xb3c08280dd01e3 0x11ec3e184c704c6))) (q (q (w 0x84413c80650392 0x14301804100e6 0x134c07740418c02 0x248a039c5f7042e) (w 0xd0c13e85d300de 0x213405081f708be 0x19642e484f10a8a 0x181411b86970b8a)) (q (w 0x177c2fd83ef123a 0x11ec00280730072 0x1ce30080410c06 0x872077c4eb1259) (w 0x11ec3ea868109a6 0x43e05085fa81e7 0x181408ac3110bed 0x1b1c3dd85fc824b))))) (q (q (q (q (w 0x180413c842501e6 0x180c00281250932 0x180a079c0730082 0x1cc07980e581ca) (w 0x3cc039800500ca 0x181411b80ee80cb 0x8dc15140ef84d6 0x189409480d10c0a)) (q (w 0xe430f83db01de 0x3cc00280650bd6 0x196301804100e6 0x1812039c47b05ad) (w 0x8dc12b40d184d6 0x1cc13c860101a2 0x180c02080650422 0x14bc072860481a3))) (q (q (w 0x34403982110bfa 0x1804301804100ca 0x86c10b82288083 0x19630180410bee) (w 0x17f2039c4d104fd 0x10dc31585fb04a6 0x170c2ef83e100e6 0x1ce03280410c06)) (q (w 0x180c03984cf02f5 0x1812032c0650082 0x9a42494073854a 0x1403986030082) (w 0xddc14d407380ca 0x19401183370c06 0x45c14c40d18082 0x174416f84cf003a)))) (q (q (q (w 0x225c2c7851b05da 0x179c09480d10bca 0xc5403985e90bc6 0x10430180070332) (w 0xe9416e401d80ca 0x1cc2f085ef046e 0xafc3158595000a 0x180c0208437003a)) (q (w 0x12d406e8354803b 0xcb423d84cf052e 0x46c401890080cb 0x146c17685d30d46) (w 0x17f409488970b1e 0xf8413c85f90bf6 0xeb2039c4c510de 0x17ec13c85f90332))) (q (q (w 0x8dc34b85c50b12 0x19410880730c0a 0x98c01f4065894e 0xe542e788a9095e) (w 0x20437b82e30252 0x133c24c81af0bfa 0x129c2ff80390332 0x1c3028211046e)) (q (w 0x7403283ed0b2a 0x1600286030082 0x90a00ec3990a3d 0x245a020c4d51242) (w 0x23ec3c040658306 0x27404b84ef06ba 0x31427b822f037e 0x1514131859b0eaa))))))) (q (q (q (q (q (q (w 0x1ce00284810b72 0xaba040c75106cd 0x210a062c193018e 0x154a068c1bb116a) (w 0x17fa06ec3c7056a 0x217c30240e588fa 0x1e24079c09501df 0x46e00287dd0186)) (q (w 0xb1c13e888d0c09 0x156c072811b0552 0x46e00284810b6e 0x9e26680270ba5) (w 0x46e08d830d0c0a 0x46e08d80730bed 0x2234013827d0fc5 0x156c2fb8605004f))) (q (q (w 0x42400284810b6e 0xa141e3411b8236 0x156c3af84e70aa6 0x364028804b0b6e) (w 0x12042dc85010142 0xc2c1624139800a 0x36402580510272 0x16e428085fb0142)) (q (w 0x1424085af0ca2 0x107417041398236 0xe641e9809105ea 0x55635f81548123) (w 0x17fc0aa8091121d 0x194415f85fb099a 0x1424085af0c5e 0x17dc30280e5020a)))) (q (q (q (w 0x46e08d81390212 0x19da013c0270bed 0x2844a1813981fa 0x16e428080270bf6) (w 0x1424085b70ab6 0x4240ca40278236 0x46c2dc80270392 0x9e30280050902)) (q (w 0x364069848d09dd 0x46e27885010a66 0x126440586f90a2e 0x18fc2d786350b72) (w 0xcb400284810b5a 0xccc02e803682ab 0xcb42e981df0c76 0x17dc08380e506ee))) (q (q (w 0x5540848155020a 0x4f42998012806f 0x1be42dc84f10142 0x12042d786350932) (w 0x18fc40585fb000a 0x9c24c80370b5a 0x19c2009c0050902 0x284062403786ee)) (q (w 0x16e4280867701ae 0x17602c80050902 0x79c13280fb0449 0x31624c85b90466) (w 0x34437c832f0cd2 0x18d42dc851b0932 0x156c2d6863f0b5e 0x16400284810b6e))))) (q (q (q (q (w 0x4e009802700ba 0x36402580510acd 0x3cc013c4f10a02 0x10942d6863f0446) (w 0x1424085b900e6 0x251c0c481fa8097 0x217c25685dc80bb 0xc24186805d012a)) (q (w 0x16e427888c300ca 0x1424085b50b46 0x36c06c40d1884a 0xc2c22a83bb0586) (w 0x16e4280831f1016 0x12042d6863f0b22 0x9a06dc425000a 0x12c2fd82230142))) (q (q (w 0x12042d6863f0b72 0x36c0028073084a 0x344087805c804f 0x16e4278802700ca) (w 0x1424085b50b46 0xef2013c013084a 0x79c025c3bb006a 0x1ce11181f708ba)) (q (w 0x11642bf855f047d 0x5dc18f880b0616 0x18fc2c884f100e6 0x12042dc84250b5a) (w 0x19402e40d1800a 0x16e427880d100bb 0x1424085b50b46 0x3bc2fd4065884a)))) (q (q (q (w 0x42403280950142 0x209a013c013004e 0x16e428080050102 0x9c032c0050902) (w 0xdc2fd40278026 0x1433b80950142 0x176212805c8103 0x250c06a80f30bf5)) (q (w 0x16e4280808101fa 0x9c02c80050902 0x187a009c01300ca 0x9e04a80a110be) (w 0x352009c0130c01 0x155a032c0d901fa 0x14040324081833a 0x177a068c4810b72))) (q (q (w 0x115c26140138026 0x3ce299866881b7 0x18fc2aa81e705f9 0x24dc19c869b0932) (w 0x18d424c86f90d22 0x8cc33440fb800a 0x13c440580f301f6 0x1be42d6863f0b72)) (q (w 0x194431a84030932 0x1424385af027a 0x216c368834481f7 0x17ec050844d06c6) (w 0x18142ff889f0046 0x19440098437057e 0x43e00284890b5e 0x1354228825b0081)))))) (q (q (q (q (q (w 0x10419283228083 0x46414b85fb0142 0x16e428084d503c2 0x4f61ec8005090a) (w 0x17fc09e80870bed 0x14242810f0026 0x135414b85fa827b 0x1942fb81190142)) (q (w 0x12142dc85010026 0x22b409e8059000a 0x43c24285b90a8a 0xdf4226410f800a) (w 0x1415f80230bf6 0x4f630280130c22 0x55621482670c89 0xa5c09883e70bf5))) (q (q (w 0x46c1ae810503fa 0x1404032805109aa 0x14cc0aa84ef0a12 0x13c42d786350476) (w 0x46e00284810b72 0x46c050827f0bf5 0x4f4087801309aa 0xe5412f81a28237)) (q (w 0x14241ae81fd0262 0x55403284ef00a2 0x13c428085330476 0x16bc31a862f0b72) (w 0x12042d6863f0b22 0xdc3044051800a 0x46c02880950142 0x222201bc13d021e)))) (q (q (q (w 0x18fc2c881090102 0xdc00284810b5a 0xc1c1134051821e 0x151c272835d0556) (w 0xaac113408189de 0x148a08dc54709ca 0x16442dc85010102 0x12042db855b0b5a)) (q (w 0x2040ce878e8103 0x12042d6863f0b22 0x424414822f000a 0x1424085b90a8a) (w 0x4f604b809d0142 0x4f40bdc2351051 0x1424085b90a8a 0xde087803700a2))) (q (q (w 0x352028c9470a6d 0x16e402c85010272 0x4e601b80050902 0x118209ec68504e9) (w 0x74c24583b70656 0xaac40380030a52 0x12740f380a10b5e 0x164431f8165027a)) (q (w 0x16404e80970b5a 0x1424085b90a36 0x1e7c19583b4827b 0x79c155800304ca) (w 0x31c0454003893a 0xc365879505ca 0x14042d780d70102 0x27405085b70ab6))))) (q (q (q (q (w 0x18fc02c8165012e 0x16e428d85ad0b22 0x46a001c0050902 0x146c34285230a56) (w 0x12042db855b0b72 0x2740508059000a 0x14c43ca4081812e 0xc083813d0d96)) (q (w 0x120421b85b70ab6 0x3fc0804003800a 0x116411383b90986 0x60c18d81f50a9a) (w 0x226441981630fd2 0x14040018123017e 0x156c2d7862f09e2 0x16404e80a10b6e))) (q (q (w 0x16e428d85ad0c7e 0x20a2001c0050902 0x70444c408b845e 0xc04580810246) (w 0x16e428d854502ca 0x12042d6863f0b22 0x4c09c8059000a 0xe2ef8037021e)) (q (w 0x17e42ff878b0bf9 0x1f437982b68027 0x10fc22081cf00fe 0x168c2dc8501081a) (w 0x13bc00284890b6a 0x181201bc1790a52 0x1e7a03ec5f90622 0xffc097407f84ca)))) (q (q (q (w 0x20600284890b5e 0x1404069802b0efd 0x35a045c4890b72 0xa647d81030052) (w 0x1f62fb800300f9 0x21b405fc8550f51 0x20447d40ff87be 0xd1c28080d30026)) (q (w 0x1424485b909e2 0x1a32009c1090846 0x98c47d84c3001e 0x13c428080d30efe) (w 0x12242d6863f0b72 0x13bc0098109000a 0x12242dc84f1068e 0x39c014400f800a))) (q (q (w 0x20a4131822f09de 0x151413b850309ca 0x12242dc85050a02 0x14007809d012e) (w 0x2224002400f8212 0xc03e800f037e 0x78430882a6801f 0xe419085f70526)) (q (w 0x17fc1ec85f90566 0x4e00780030c02 0x21543d480471279 0x18a41ef802710da) (w 0x1dfa013c0050c2a 0x28408480d300b6 0x151430c80230c26 0x19442dc84f10a02)))))))))) (q (q (q (q (q (w 0xa600284890b5e 0x1444481b70579 0x9c014860507b2 0x4c00780030bfe) (w 0x4e00185f8801f 0x133408c8855071d 0x17fc013c5f710da 0x12142dc854502f6)) (q (w 0x1814002800f0026 0xa6018815e801f 0x20443fb81c90c3d 0xc62ec837d022e) (w 0xc402dc1090679 0x13c42a28857068e 0x12142dc85010072 0xa4058407d800a))) (q (q (w 0x4340e3825901ae 0x28404b803100a6 0x4c08a803900fa 0x16e42a285010a36) (w 0xa6002800f090a 0xc6131880d0061 0x53c075804f1139 0x5d400281c302ce)) (q (w 0x21ac2fe40538246 0x2842b081fb0316 0xe402986010bf6 0x4c09181fd0ca2) (w 0x16e42d7851b09e2 0x3c00284850bfe 0x16a007c6050052 0x1ca009c08d08a6)))) (q (q (q (w 0x16442dc84f100ba 0x16d42d185ad0c7e 0x8b44274029884a 0x11ac050857f03f2) (w 0x142dc84f10512 0x17e2029c5af0ca2 0x23bc37140738072 0x61203ec0a1097e)) (q (w 0x109402e803705ca 0x168c2dc84f10142 0xde00284850b6a 0xc7c47682e50e8d) (w 0x18fc2c88037033a 0x16d42d1805d0b5a 0x28424285b909e2 0x2241754037800a))) (q (q (w 0x142c26c854709d2 0x176050807d0a0e 0x22404d88c50681 0x12142d786510142) (w 0x153c042407d800a 0x1f427284dd0a26 0x364045801100ba 0x13c428080a101a6)) (q (w 0x16442d786510b72 0x1f600284850b5a 0x103c21784ed00a5 0x18042fe84cb07e2) (w 0x194400280a10bf2 0x2062d785b909e2 0x5dc40580370499 0x194405080810052))))) (q (q (q (w 0x12142d785ad0c7e 0x13243a54037800a 0xaf2040c0a10066 0x4b40c3822103ba) (w 0x17e4014860107e2 0x16bc31785b909e2 0x10a413380da8053 0xdc05180810052)) (q (w 0x1404050807d020e 0x16bc32885b909e2 0x12142d6863f0b22 0xa600280730bf6) (w 0x5940b381e700a1 0x13c093847708de 0x16442dc84f10a36 0x28424185ad0c7e))) (w 0x151c1464037800a 0x14dc29180af0a3a 0x1405084830b5e 0xa3))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,10201145397),(2,983093),(3,2040039),(4,6789145001034830217362),(6,812112846981132661042488451090),(7,684615319926775833),(8,102770058244427991996243973),(9,6491133728860677942192146714140692),(10,846777894210412596),(11,139104395894972),(12,1842040971433844782),(13,8117549280517546090629),(14,1062976521021718568),(15,126038375570812574338818089),(16,70126147164364328548991125),(17,16980517077),(18,7231862348606625349765),(19,139103724707904),(20,626435140379164046148640243737),(24,96723400576480935862935577),(25,1261046930004410375),(26,2619698892536864374823),(27,307040262718864136922816782341),(28,1745097),(30,1122439),(31,115457027923128060794585132),(32,596757225156423557884501008505),(33,1080990919531544777),(34,9076870068535266394247),(37,886398317388842342966651879464),(40,168796671066915888347247358532201444745220),(41,7647094889571741830131582700503065),(43,1744948),(45,792366253086255658372862124057),(46,462835196318765461505762107813352431468548),(47,84121834545192),(48,905324690909896756),(49,110510113611816),(50,153933305774088),(51,79723788017704),(52,84121834528808),(53,1040445876622360729),(54,905307647808536721),(55,110510650499112),(56,110511187370024),(57,1744968),(58,8117414157132810461236),(59,869295893890932776),(60,13758570629),(61,886463606429780309089248935942),(63,25636487227),(64,886449696736189490349335584775),(65,7859182271293690126376),(67,1697925785841049653),(70,11363577191111498047513),(71,132506655170767),(72,76473634929166982429712424),(82,208924121595996),(84,84122639949876),(85,136905372147764),(86,10000318516),(90,136899466502196),(91,16174817433),(92,6936804518167793008680),(93,125908376821893),(94,8117414167029421744180),(95,1044962121774342280),(96,42540427780243015090040092231427325960),(98,1697925782955270177),(102,1085493417767805074),(104,66522131365896),(110,99135680704518736002064402),(111,87971199090823),(114,2023526),(116,2140029502325107515398),(118,17181941979),(119,14295400572),(120,45338887663615752318353440),(121,93091900138647585665941524),(123,1153027619828400302),(124,1139543211641536672),(125,4612194981266078638133),(127,127007083003944),(133,563012082741026833),(146,13489897536),(149,14647975849153043570705),(153,732948758531360015135107252228),(154,1085493414545752104),(155,9335097462319832473640),(157,125905154768936),(159,1085494519158644788),(160,76473450493252543580897332),(161,70620227338165436563151446210335023112),(162,1026915284114505769),(166,9445872501803636555964),(168,96218475716648),(169,127005338427432),(170,68727597752367),(171,126044426102868751072010293),(172,70126183868674899044253736),(173,1116998273119723561),(176,13909353997715435724841),(180,1032497607963904402924228911156),(181,8597011484801921089576),(182,8560118009300832780328),(183,8560081975006121230376),(184,8560118003803140194344),(185,8560118009300698333224),(188,216057927548972),(190,9445872508950931791924),(192,13578406981846893895725),(195,59156893101626338539887560399002124308),(198,9445872477611964604468),(200,8744801627218558124072),(203,15503401092),(204,16712081637),(206,1720571877149515823),(207,210014908588079),(210,12953264180),(211,15385039471619370197028),(212,279807093676109726595594854462),(213,16980123832),(214,1153060608197492910),(216,9445602263833211363488),(217,1080990919531503762),(220,1441187618040913952),(222,175926222905361),(229,4868350293625306349178532969783313),(234,106114751782952),(235,127556838891560),(236,633901772789642017670159401105),(237,8892199941622528860320),(239,106114751537192),(240,132504104607784),(241,16980582593),(245,12550823988),(246,828752501658509364),(247,990895282383364229),(248,107603732989098573951705156),(255,846777896962129972),(256,7707843075319765066406325224685620),(257,1121531562514907176),(258,846774597487591476),(259,846777896022474804),(260,106115287646248),(261,101165808427155),(262,127558852616325),(263,101715093651496),(265,1679505),(266,106115288473640),(271,8620836259687392407567476462002193),(277,9298267022916855414939),(285,14020912673427523215380),(286,114852564963774553303449646),(288,4575067281746565644332),(290,102815344263220),(291,16980091054),(292,12685000756),(293,594281042772628935630511308840),(298,16980090932),(304,1720443784045010991),(309,139104932896969),(310,111232981829720293580980269),(313,139104395567156),(317,69288544883580419532259125757573693460),(322,382846105131565062),(325,11953981098307493601284),(327,136905372696783),(330,101165338525748),(331,140753663336608),(344,135254024773833),(350,1139543212446785712),(356,16712081609),(357,945819438093800350059491295271),(361,563016481458995301),(364,3342412),(365,1032479775865289177381439127596),(367,16711901384),(371,13909408048608216727629),(379,11363649242107862130708),(381,1711436584052072507),(386,6896603643066257636832965005320244),(387,108209191496116877589159943),(391,61578087596048),(393,119860794826897),(399,1697919188838514735),(403,933481144093561159378027487252),(408,139104999710772),(419,1387144423317872660),(421,8449437545957214429236),(422,68727597793372),(423,1022420481855488052),(424,945894392933633645898367352876),(425,1622166),(429,11806461178467313885216),(432,139104395952329),(437,8322261068),(438,1139547611097309236),(439,41783119765508),(442,1860048775423705126),(444,77380587498735596114968628),(448,1441214007527989273),(449,140754468945972),(454,140754468872345),(459,139104396083252),(465,139104396025908),(471,8560320698773867495464),(472,5111761501162993575770337231405096),(482,5192905997880459851354673313775656),(483,12102532341912450965572),(484,1878056575655616589),(485,10330559529031345446937),(487,139105000103988),(489,128108608659496),(490,1139543207882948660),(492,132506789404712),(494,846779546632224820),(495,128108608430120),(498,132506789388328),(501,128108474212392),(504,132506789158952),(505,136901613223976),(506,8855486620552901754921),(508,9150666052578913615913),(513,114860497212371975625351241),(516,14020088513049668362285),(517,504463088360718380),(520,1139511871801598004),(522,139104395829436),(524,689131016531525672),(525,103366442246196),(527,139100570148916),(528,136904768167988),(534,1860048775423770686),(536,102762089251000796739477510),(537,16711688244),(538,1031430429889052724),(546,4295393304),(548,139104395894977),(549,8458066892923630367442364728229909),(551,1441214007527940121),(563,1153060609002799278),(568,14020088513051010760749),(569,56494725421668678994313165067526389764),(570,544975688764145681),(572,563016481458995308),(583,1121531560634777640),(589,614076293828537346001476067344),(592,140754200436776),(593,1080990919531503769),(597,940945655644529074519124312109),(601,8560271147083674820744),(605,9445872508951534665768),(607,6896266878941755256873348539400196),(608,1085495069048905864),(621,3481897),(623,7379242627166844035089),(625,213858904293420),(626,222652312633348),(627,224851335888900),(628,122416283436329223074136068),(631,217707194990636),(632,3547445),(633,37783101291024319976439840),(634,16712081568),(635,11806425149670294986797),(638,2398355975300804952081),(640,3547417),(644,3252517),(646,3350821),(648,3252519),(652,4169428086949677441049),(653,3547433),(656,16510525590),(657,222105241501740),(658,224854020571180),(659,1711436586065436741),(665,1387177408666705940),(666,9076883578784056729640),(674,3547457),(675,3318085),(676,4706086068665628226504392199807028),(677,3318087),(684,3481929),(685,3514697),(689,3244108),(695,15384967400829044949012),(698,12101392913613734617113),(710,127007687123079),(712,3383655),(713,12953559092),(715,37783396479482237142155324),(717,66524816048160),(718,4132570628148563394604),(721,3481969),(725,4464621008333893271569),(733,140753663393999),(736,14020088513050473963612),(758,1116976278525190177),(791,3416421),(794,3416445),(799,3383679),(802,68727597809726),(807,9076870067985174544519),(808,3416405),(809,101709120864280),(814,210015110414398),(820,41785334546476),(827,4464440851152645595156),(833,3449209),(840,68727597662268),(842,117108257235078),(845,5100789804),(847,136901614051380),(848,136901613223960),(854,210014103412795),(857,95668719894569),(860,1711471770639220844),(863,16980123757),(864,208915598770268),(867,131956697178221),(869,12101424440460527869977),(872,125357748035653),(875,1711498158918287452),(876,210019539697774),(877,563012083143622702),(879,12101519022650443767878),(881,11363577184513824161817),(888,292760365736050696),(892,14020088513050473570349),(895,14295793812),(904,114859759342613973703311405),(907,499956188587704364),(917,9076843046387410583663),(919,1080990368634101844),(925,1085494519158849702),(933,1612345298226036774),(934,1139540462862303355),(938,66524815949856),(943,1261054627055607827),(944,544961945942654984),(945,1000348642757232654570198564870),(948,99135643833552435346219033),(949,14647975849153043628057),(951,1711436585461653596),(953,15503868105),(955,1878069770868924493),(956,1612345298024325127),(957,10330559509787811454981),(959,544953148775759880),(960,544953148775776264),(961,1603340847884836932),(962,1603336998922854436),(966,1612345298225651719),(968,1441220604597854240),(970,4464440867097980248089),(971,13134568225872584286281),(973,14021056788617746849869),(974,1228871),(979,208919893876828),(980,1044962121103253640),(981,1085494517749588104),(982,2398355975300804935697),(988,14094924821460748320806),(990,15503376516),(992,14020088513050138124341),(1004,828750302635262087),(1020,66524815949841),(1021,66524815892497),(1025,140751381201041),(1029,210014909112367),(1030,1441187619047546897),(1032,175926222913561),(1039,16980287641),(1043,563016481458937918),(1044,175926223011865),(1047,13490135175),(1049,10920936384940078211079),(1056,7674768869354546274440),(1060,1085495067035598984),(1061,1139543212245614780),(1065,1842018980395655174),(1066,14631444681),(1069,76473450461726246140805320),(1071,16980287636),(1072,130857387475110),(1073,1324083581899038729),(1074,15385147574503101579341),(1078,15503941833),(1081,10330352335408188260359),(1086,1720443784716410942),(1092,66524815949849),(1093,97314899763225),(1096,680110066334113812),(1101,13134969048988199067689),(1103,17249050736),(1111,563016478237302809),(1112,12101424440460393652249),(1115,11806425149670295044137),(1116,1711436585125765173),(1124,16980476097),(1130,16980123801),(1132,11363649248705133256724),(1136,116008678514822),(1138,1819489987679658030),(1139,1603338098971279396),(1141,500944830533512696605728723771656488951816),(1144,74357830281905344559308966),(1145,140754468774062),(1150,14094969864054763257903),(1151,1810638),(1154,4612104899925870231596),(1157,6247705145133200958469876819853316),(1161,10268876852),(1164,16980582584),(1171,16980517009),(1172,1622195),(1179,68727597793340),(1187,1387137825576951828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687061,get4 s2687061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x146c41984bf0dc5 0x16bc32885b909e2 0x1f600280a10906 0x10a40a482670f71) (w 0xf8c2078052810b 0x130c21286010bfa 0x1440f3849d04ca 0x2142fc807d0246)) (q (w 0x120c2d685910c7e 0x1403985fb006e 0x79c0c340378052 0xdc09482f703f6) (w 0x13c403985fb0142 0x2142d7862f0b72 0x120c2d685910c7e 0x742014c0050052))) (q (q (w 0x134131881106ea 0x4074810901b2 0x5e429485010a8a 0x16b42dc84f1068e) (w 0xefa000c0050906 0x1394019877910e6 0x4485845d03d2 0x140429184e30a0e)) (q (w 0x13c41a385ad0b22 0x600284830b72 0x13c400089471111 0x600284830b72) (w 0x143c291854b00f5 0x4014403782f2 0x1cbc11a8350809b 0x98c414822d1096)))) (q (q (q (w 0x2541be885f0c36 0x16e42a283b3009a 0x120c2d6863f0b22 0x1d2a026c029000a) (w 0x140401980d5005a 0x1e342d685910b72 0x13c41a388d9006e 0x120c2d685910b72)) (q (w 0xb61ca80050052 0x151c473828b073d 0x20a41ca88e503e6 0x1514026802d013a) (w 0x120c2d7862f0b72 0xc0078029000a 0x16440ce8888805b 0x1424185ad0c7e))) (q (q (w 0x20446c8036809b 0x2840468001072a 0xc014804d005a 0x16442dc84f10a02) (w 0x1400784830b5a 0x44015805c8003 0xae05080d301b2 0x15142fc80390061)) (q (w 0xa400284830b72 0x15142788012805b 0x16e401680a10a02 0x400284830052) (w 0x63028003001e 0x77c03783131081 0x16e4278823a801f 0x16ba009c5af0c6a))))) (q (q (q (q (w 0x101c3c1402982ae 0xe42fd402d8a4e 0x1bc00784b28063 0x17fc2e983df10da) (w 0xac08281070bee 0xa428084f10ca2 0xc424285b90b5e 0xc00080050bf2)) (q (w 0x78402085fe801f 0x17e41f883210bee 0x14001800f0c02 0x1be434d400f8002) (w 0x120c2d782e70c6a 0x12640028425104e 0x35407e877e8053 0x15bc3a581308057))) (q (q (w 0x212416a827d0552 0xfc4023801110c6 0xac32880a10642 0x14cc27785090a22) (w 0x55428084f10b22 0x4c2dc85af0b5a 0x17e401880a1090a 0xc00780290c02)) (q (w 0x12007c001000a 0x40078011915e 0x5544828472801f 0x13c02487ab0c1a) (w 0x14040098065008e 0x13c429985af0ca2 0x1405084850b72 0x4641c7402b8642)))) (q (q (q (w 0x1804190802b09aa 0x1241b284e88057 0x19429180f3009e 0x18fc299802b1016) (w 0x16b428084f10ca2 0x121400985b90b5e 0x3c00880310142 0x17e40008499000a)) (q (w 0xfc40eb40018006 0x600085de8007 0x91c2dd841505c1 0x3e26580ed06fa) (w 0xac2008c2631019 0x11f402181b3066a 0xf6403884c08027 0x163434a80ee8057))) (q (q (w 0x3a01bc001065a 0x17ec2658283078a 0x11f42fc85fd0c0a 0x21c01b80010056) (w 0x2007c0050906 0x17da015c5f7016e 0xaa01bc60511aa 0xf7c05f400f801e)) (q (w 0x3c300402b80e2 0x1e141b5400f8bfe 0xaa01cc62f034e 0x6f43b1402b90da) (w 0x152c01785d310a6 0xf1c16680250aa6 0xc24090829f0dbe 0xe403480790166)))))) (q (q (q (q (q (w 0x17e436881970712 0x207c089837d0bf6 0x13c42a286050bfa 0x16dc2ad85af0b72) (w 0xac0028483010e 0xd22012c0010bfe 0xb6c2fd832d0106 0x170445c88fd06c6)) (q (w 0x194c2fb85fd0d8e 0x18fc21b8001019e 0x1be42da85a30b5a 0x120c2d786350932) (w 0x85403b402b800a 0x940158036805f 0xe22007c00f0002 0x1814048811306fa))) (q (q (w 0x120c000847d010e 0x47403b4025800a 0x406786530bee 0xbe01780008057) (w 0x17fc00780250055 0x96088802e801f 0xb6406287110a49 0x1424c82630b36)) (q (w 0x18d42dc8545046e 0x1f0434882ef0b5e 0x18d424c8261046e 0x16b431f800f0b5e) (w 0xe2a015c0050906 0xc2418f402f913e 0x13dc35680350712 0xbc212842d06ea)))) (q (q (q (w 0x1514131837d0226 0x16b431f800f0b72 0x181400080050906 0xac2fb400f8bee) (w 0x94000400f801e 0x1fec24d400f801e 0x14007847f0002 0x3843ec80c90016)) (q (w 0x14007847f02b6 0x38a012c0010226 0x44c23f815b007a 0x14007800b0196) (w 0x9400080a70166 0x405b80258bee 0x180401485fe8057 0x446a86050056))) (q (q (w 0x1b1c44d4029804a 0xac251806b0bfa 0x40128269006e 0x3c24185af0c5e) (w 0xa44368855000a 0x9a401b8000805f 0x2ec0cb4025804a 0x120c2d7801f0bfa)) (q (w 0x940148005001e 0x601586010002 0x180400080fb0bf5 0x17e401483b30056) (w 0x5fa000c025005e 0x402b400583aa 0x41f98202801f 0x409a401f88f6))))) (q (q (q (q (w 0xa61a783aa804b 0x102c17485271161 0xae24c86c108e2 0x562017c0010889) (w 0x5fa01ac00b00d2 0x6340a8825507ba 0x402f817302e2 0x2c12a80b8806f)) (q (w 0xde00081ed006e 0x5cc0c781910051 0x2a014c0010276 0x42c9841b002a) (w 0x7840b681730076 0x409d83e50412 0x6c40da864e802b 0xde40d681d9015a))) (q (q (w 0xe6000847d0732 0x7ac0b980290009 0x164c21a81ff00c6 0x410483eb0276) (w 0x18d436b8304800b 0x81a014c0010ca2 0x30c078403b8a92 0x4007803a8083)) (q (w 0x104448980088077 0x42c940098002 0x11e00082048087 0x7aa024c0010151) (w 0x412a404d8002 0x14600086a0809f 0xcc2029c0010491 0x41b640578002)))) (q (q (q (w 0x17e000824080bb 0xe8a031c0010705 0x409940698002 0x1c600083ce80d7) (w 0x107a039c00107a9 0x40be40778002 0x1ee000842080f3 0x8f203ec0010865)) (q (w 0x403040818002 0x20e000813e80c3 0x1a7a043c0010169 0x448940898002) (w 0x23600081688117 0x91203ac00100e9 0x405540918002 0x26e00083ae812f))) (q (q (w 0x4ea04ec00107e5 0x40d240a18002 0x29e000820e8147 0x32054c0010411) (w 0x41cb400d8002 0x2b600082728157 0x5aa057c00103d9 0x40a040b18002)) (q (w 0x2d600082948167 0x123a05bc0010401 0x425d40b98002 0x2fe000834a8177) (w 0x92a062c0010761 0x405e40d38002 0xfac41780348003 0xd605080a7015e))))))) (q (q (q (q (q (q (w 0x8e411881bd1209 0x642058936817b 0x13c3a6401985b2 0x2cc42d84230986) (w 0x1672059c00f081e 0x165c32282310472 0x3540cd86b281ab 0x191421183c3008a)) (q (w 0x2c049822a81af 0x14c026800101ea 0x1cec47882bb02fe 0x11f41e680830732) (w 0x1140d886b28003 0x12dc01d40458786 0x29c00e83d3006e 0x7bc0cb401d8142))) (q (q (w 0x3c05380c4806f 0x14e26580ba8077 0x24e08680bd04dd 0x841fd86b9008d) (w 0x3c23284690756 0x18d43d380288177 0x9430040298932 0x442e940258bbe)) (q (w 0x334064804900da 0x120c2dc85450bbe 0x18040cc8603004a 0x9ec194800c8023) (w 0xd9443285270f36 0x18d432887110032 0x181413082630932 0x15142d7839b00d2)))) (q (q (q (w 0x156c2d6863f0b72 0x442fc84870b6e 0x664301800f0bf6 0x2cc302400d8c02) (w 0xe641e6826301ae 0x18fc00685ff01ca 0x9400884870b5a 0x3630081990c06)) (q (w 0xc2e982630125 0x16bc01485b90a8a 0x664301800d090a 0x14c30283e50142) (w 0xe00785fb0c02 0x1c4432e87910e2d 0x151424c82630212 0x16b431f86350b72))) (q (q (w 0x12142d7802906ca 0x2840cc8603001a 0x1804029860507ca 0x5fa008c00f0bf6) (w 0x20c29a80210122 0x2ec00885ff0732 0x14c30284990006 0x16bc31a80a107ca)) (q (w 0x664301800f090a 0x1a430040038c02 0x1c443c8805a8023 0x14042a282630212) (w 0x12142d786350b72 0xd9401540198932 0x16dc2ad85af0c6a 0x643024025890a))))) (q (q (q (q (w 0x180c00680030022 0x3c2fd86010332 0xc00a85f68007 0x1a4302400d8c02) (w 0x13541c740118c02 0x17dc00ac1190642 0x1aa00cc6010006 0x26428684e70296)) (q (w 0x23fc0004029813e 0x1ac2ff8147011e 0x34404a809f0052 0x16e428d85f70232) (w 0x9416c850d094a 0x4400c85f900b2 0xc017800d090a 0x17ec30081990c06))) (q (q (w 0x2a000c39b001e 0xd4c49480cb017e 0x130c22a83bb0552 0xe2c8863f084a) (w 0x12aa005c09d1231 0xca006c9050db6 0x22c436582850676 0x126421d843d0952)) (q (w 0x6600980348023 0x9626d8559043d 0x6600084370031 0x421b801d0075) (w 0x17fc1318002803b 0x6424085ad003a 0x7c05380af0c06 0x177c01780010142)))) (q (q (q (w 0x9b4042805e8007 0x10941318827116e 0x200a00cc4250d5a 0xdc47f837d09ae) (w 0x22dc11680190bfe 0x15142c8863f0b46 0x16b42da81050ba6 0x120c3aa87f90b72)) (q (w 0x10dc0e482690c06 0x21c2e9401d84c6 0x17fc48c86050216 0x177c00e800700a2) (w 0xc000801d805e 0x7140df83508007 0xa6212888904c6 0x164431f80050bee))) (q (q (w 0x4c2ff84810b5a 0x7c30182bf086e 0xdd2002c0010006 0x18fc212842d0596) (w 0x45c1b180748057 0x54c0bf8137014a 0xa84026806702de 0x841fd82f9008e)) (q (w 0xe641e9809b0756 0x8b42e9802b0bfe 0x6dc0e681c5037e 0x28444482631052) (w 0x18d42dc85450b5a 0x3c00084870b5e 0x99400680808043 0x181424c887d1016)))))) (q (q (q (q (q (w 0x18d400785fb0356 0x17fc00084250bee 0x842fb80a901a6 0x168c2d6863f0b5e) (w 0x421b84870b6a 0x7c3018005001e 0x9ac30140058006 0x13cc3418605090e)) (q (w 0x72440882630a82 0xc08480050002 0x421b80130bfe 0x21f417383ca801b) (w 0x16e428084250932 0x49200fc5ad0c7e 0x180c242801f001a 0x17fc00685f700fa))) (q (q (w 0x17ec00084370026 0x360028003001e 0x18c0ec84970db1 0x1334127811f06fa) (w 0x642e985f70027 0x18fc2d180250c0a 0x16d400f85450b22 0x11fc24285b90b5a)) (q (w 0x17ec00685f9000a 0x42128003001e 0x98c02086f08033 0x1f42fb81c90212) (w 0x16400080190c06 0xc002800d0bf2 0x23241d380388033 0x72c2e9811f06fa)))) (q (q (q (w 0x17fc0038603000a 0x421b80030032 0x1334127800d0bf2 0x7640da8044803f) (w 0x13341be88f3003e 0x17dc08f8399049e 0x12142dc8545089e 0x10dc07281cb0ba6)) (q (w 0x17fc00386030002 0x1400685f90032 0x794225401f8006 0x48421c8047014a) (w 0x108c00887610286 0x16d41cc80e50736 0x17dc02185b70ab6 0x100c24c8545089e))) (q (q (w 0x2542d786350ca2 0x7c30280650132 0x400685f900b2 0x180c24285b90a02) (w 0x1400c85ff000e 0x46001800f0bf6 0x100c00883cb0cb9 0x17e4000801f0c0a)) (q (w 0x19442dc8501001a 0x16b431f85af0c6a 0x3c2fd8003090a 0x642ff80070c06) (w 0xd6c02d4001800a 0x16e4280854504c6 0xab43a54003890a 0x1da4273815d0aa6))))) (q (q (q (q (w 0xf241ca83070742 0x158c03f842b050e 0x1d7c3b580030b32 0x16bc317844f1022) (w 0x156c2d6863f0b22 0x6e4280877b0b6e 0xe24285b90a8a 0x2e2002c39311d5)) (q (w 0x42fe400d88f6 0x1cc00d81448023 0x1dc08980088033 0x132c1c64009814e) (w 0x203449385d08037 0x8600485de803f 0x7a00dc01b0c01 0x120c2dc854504c6))) (q (q (w 0x1814010801b0bd6 0x37c10584188037 0x29c0458113016a 0x3540168668803f) (w 0x18bc1318755033e 0x15143c885ad0c7e 0x16bc31a84090b72 0x8600884990906)) (q (w 0x66c15c86b310c1 0x101c01f86690bfe 0xdc41a682fb05c2 0x84c06f838906c6) (w 0x108c2e9808b064a 0x98c40686450226 0x16b431f85b90a8a 0x120c2d786350812)))) (q (q (q (w 0x6c30080110932 0x2d200dc5df003e 0x44c030401f8162 0x180c04b8600804b) (w 0x17414782e08057 0xb616482df06fa 0xbc00d802b0bbd 0xfc415e86048037)) (q (w 0x424001402b9116 0xae018802b0007 0xfec1e287970bfd 0x1c4055846708c6) (w 0x17ec36885f906fa 0x8b430284cb002e 0x18bc2dc85451052 0x400884830b5e))) (q (q (w 0xae008801b0056 0x181400b80030bf5 0x16e42a28829045a 0xac008801b0906) (w 0x5e08480208007 0x6a010c00f0bf5 0x1822001c003002e 0x11243024017801e)) (q (w 0x1482015c5fb0bee 0x19404a80b708d2 0x174c23a80550186 0x14041968297023e) (w 0x120c2d786350b72 0x17ec05484d50932 0x15d2015c02b0bee 0x30c37f827d0f3a)))))))) (q (q (q (q (q (w 0x41433b8781012a 0x120c2db855b052e 0x5c26a85fb00b2 0x6c01885f90056) (w 0x6ac30240178006 0x492015c5f70152 0xdf407c40338006 0x1da418486050232)) (q (w 0xac2fb80330bf2 0x120c2db855b0006 0xce00d80170022 0xc3a001c0030bed) (w 0xd63b485630256 0x46402181db01ed 0xc0f080a909aa 0x5401a85f8806f))) (q (q (w 0xcc3bb8003006e 0x16dc280855b002e 0x6c24185b90b5e 0xd82001c6010022) (w 0x2c301401586fa 0x5430240178c0a 0x30404a8018802b 0x185c2f6828300b2)) (q (w 0xb4076862100f2 0x8c1be804f015a 0x4400084cb019e 0x5600a80170c0a) (w 0x17dc00bc07d0c05 0x56001801b002a 0x1dcc3de803d11c1 0x19443bb84308033)))) (q (q (q (w 0x203427e853f018e 0x27c1b740238506 0x98c00d84fd0f5a 0xe0018602805b) (w 0xb417082130ba5 0xb7c1b18365051e 0x54250807d0bee 0xb24267800f0bf6)) (q (w 0x45c27a402d8006 0x17ec01680230ba6 0x1f42fb8263001e 0xb242fc80150022) (w 0xc26784a10036 0x2400e80038c02 0x17ea004c6050bbe 0x109c1188239120a))) (q (q (w 0xd3423c8937001e 0x10dc30180158d8e 0x2600080090006 0x6e00480890049) (w 0x1ec00d83f5003d 0x1c00184370112 0x262ef80010012 0x16b431f85910051)) (q (w 0x2415f80030906 0x1bc2d585d28037 0x21543d4810904c6 0x6c2ff886d07be) (w 0x12a00dc0030012 0xe540c086ad0702 0x16e42a28009084a 0x168c2c885af0c5e))))) (q (q (q (q (w 0x120c2d6863f0b6a 0x2244193401d8006 0x1d5421e875f01ba 0x16b431f84c30212) (w 0x7c407285b70ab6 0x16e4280837d009e 0x120c2d7862f0012 0x17ec36882630006)) (q (w 0x6c2fc801d001e 0x6e00080110c0a 0x6c0e488890011 0x5200dc6030006) (w 0x6c0008003086e 0x14642ff40158c06 0x181400580110006 0x6a42fc400b800e))) (q (q (w 0x17ec00883fd0bfe 0x1c0018263001e 0x5400680090016 0x98c27985fe801b) (w 0x3400181c90212 0x2400a800b000e 0x17ec018814c800f 0x17dc30284cd049e)) (q (w 0x1c01540098002 0x17dc35f86048017 0xc005848302c2 0x1caa006c0070022) (w 0xaa402b801308d6 0x1b4426f87950ba6 0x17fc01385f907f2 0x17dc30280e50012)))) (q (q (q (w 0x16b431f800d005e 0x2c21b847f0906 0x2600080070006 0x181430181e30bed) (w 0x42004c0070012 0x24001842505a6 0x3600385f68017 0xf7c07f820d0031)) (q (w 0x82009c0a30bfe 0x16bc00985f9011a 0x3405480110906 0x2e00480030016) (w 0xe22003c007005d 0x12009c86d10aa 0x1643b4839d087a 0x4c1fc85f90da2))) (q (q (w 0x17fc00781190bf6 0x11fc21b847901ca 0x156c31785b90a36 0x5842da85a30b6e) (w 0x18d43b7836307fa 0xc00484870b5e 0x2c0088007001a 0x5c00640018002)) (w 0x2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h27 h28 h44 h47 h52 h58 h59 h63 h64 h78 h91 h108 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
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
  have u111 := (R u47 Z2382 47)
  have u48 := (R u63 (R u47 (R u15 Z2392 15) 47) 63)
  have u45 := (R u63 (R u47 (R u15 Z2398 15) 47) 63)
  have u43 := (R u63 (R u47 (R u15 Z2401 15) 47) 63)
  have u39 := (R u63 (R u47 (R u15 Z2402 15) 47) 63)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u107 := (R (R (R Z4055 u27 27) u43 43) u91 91)
  have u112 := (R (R (R Z4056 u27 27) u48 48) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2687061 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1337 u122 122),Z2766,(R (R Z4061 u27 27) u91 91)⟩,⟨Z401,Z1724,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z401⟩,⟨(R u47 (R u15 Z743 15) 47),(R u101 Z1985 101),Z3439,(R u47 (R u15 Z743 15) 47)⟩,⟨(R u21 Z1077 21),(R u78 Z2374 78),Z3763,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1447,(R Z2804 u117 117),Z4121⟩,⟨Z475,(R Z1760 u97 97),(R u121 Z3138 121),Z475⟩,⟨Z883,(R u112 Z2054 112),Z3521,Z883⟩,⟨(R u21 Z1133 21),(R (R Z2565 u52 52) u58 58),Z3828,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1525 u14 14),(R (R Z2881 u52 52) u64 64),(R u65 Z128 65)⟩,⟨(R u78 Z504 78),Z1819,(R Z3210 u122 122),(R u78 Z504 78)⟩,⟨Z929,(R (R Z2141 u44 44) u58 58),Z3616,Z929⟩,⟨Z1193,Z2641,Z3874,Z1193⟩⟩,⟨⟨Z176,(R u63 Z1562 63),(R (R (R u57 Z2929 57) u58 58) u59 59),Z176⟩,⟨(R Z614 u108 108),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3322,(R Z614 u108 108)⟩,⟨(R (R Z1011 u28 28) u52 52),(R Z2325 u111 111),Z3663,(R (R Z1011 u28 28) u52 52)⟩,⟨Z1226,Z2684,Z3925,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1431,Z2771,Z4068⟩,⟨(R u1 Z421 1),Z1732,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),(R u1 Z421 1)⟩,⟨(R u15 Z783 15),Z2011,Z3491,(R u15 Z783 15)⟩,⟨(R u21 Z1083 21),(R u112 (R (R Z2483 u108 108) u111 111) 112),Z3778,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1490 85),(R u63 Z2824 63),Z4163⟩,⟨Z488,Z1765,(R (R Z3179 u58 58) u64 64),Z488⟩,⟨Z898,(R u57 Z2074 57),Z3546,Z898⟩,⟨(R u85 Z1156 85),(R Z2588 u122 122),Z3835,(R u85 Z1156 85)⟩⟩,⟨⟨Z149,(R u78 Z1538 78),Z2890,Z149⟩,⟨(R u107 Z542 107),(R (R Z1842 u44 44) u52 52),Z3303,(R u107 Z542 107)⟩,⟨Z943,(R (R Z2166 u108 108) u122 122),Z3632,Z943⟩,⟨Z1200,Z2645,Z3879,Z1200⟩⟩,⟨⟨Z181,Z1606,(R u121 Z2938 121),Z181⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1908 37),Z3328,(R (R Z670 u69 69) u79 79)⟩,⟨Z1017,(R (R (R Z2352 u14 14) u45 45) u48 48),Z3670,Z1017⟩,⟨(R u57 Z1245 57),Z2688,Z3933,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1435,Z2792,Z4077⟩,⟨(R u65 Z449 65),Z1749,(R (R Z3101 u108 108) u122 122),(R u65 Z449 65)⟩,⟨(R u78 Z815 78),(R u112 Z2042 112),Z3501,(R u78 Z815 78)⟩,⟨(R u85 Z1106 85),(R u112 (R Z2487 u108 108) 112),Z3784,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1504,(R (R Z2853 u117 117) u127 127),(R u1 Z102 1)⟩,⟨Z495,(R u107 Z1796 107),(R (R Z3184 u58 58) u64 64),Z495⟩,⟨(R Z906 u17 17),(R u121 Z2100 121),Z3569,(R Z906 u17 17)⟩,⟨(R u85 Z1166 85),(R Z2593 u122 122),Z3860,(R u85 Z1166 85)⟩⟩,⟨⟨Z156,(R u78 Z1543 78),Z2910,Z156⟩,⟨(R Z586 u28 28),(R Z1865 u108 108),Z3308,(R Z586 u28 28)⟩,⟨Z968,(R (R (R u107 Z2217 107) u108 108) u111 111),Z3649,Z968⟩,⟨Z1205,Z2676,Z3895,Z1205⟩⟩,⟨⟨Z187,(R (R Z1631 u28 28) u64 64),(R u121 Z2942 121),Z187⟩,⟨(R u78 Z711 78),(R u101 Z1932 101),Z3339,(R u78 Z711 78)⟩,⟨Z1039,(R u112 (R u78 Z2359 78) 112),Z3710,Z1039⟩,⟨Z1288,Z2692,(R (R Z4018 u27 27) u91 91),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1439,Z2797,Z4112⟩,⟨Z463,Z1754,(R u63 (R u57 Z3106 57) 63),Z463⟩,⟨(R u112 (R u78 Z819 78) 112),(R u112 Z2048 112),Z3512,(R u112 (R u78 Z819 78) 112)⟩,⟨(R u85 Z1112 85),(R u121 Z2516 121),Z3821,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1515,Z2862,(R u65 Z116 65)⟩,⟨Z499,(R u107 Z1808 107),(R Z3205 u122 122),Z499⟩,⟨Z923,Z2124,Z3603,Z923⟩,⟨Z1187,Z2613,Z3864,Z1187⟩⟩,⟨⟨Z161,Z1548,(R u57 Z2925 57),Z161⟩,⟨(R (R Z591 u28 28) u44 44),(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39) u45 45) u53 53),Z3317,(R (R Z591 u28 28) u44 44)⟩,⟨(R (R Z988 u81 81) u91 91),(R (R (R u107 Z2221 107) u108 108) u111 111),Z3656,(R (R Z988 u81 81) u91 91)⟩,⟨Z1216,Z2680,Z3907,Z1216⟩⟩,⟨⟨(R u78 Z291 78),Z1656,(R u121 Z3027 121),(R u78 Z291 78)⟩,⟨(R u78 Z723 78),(R u101 Z1937 101),Z3432,(R u78 Z723 78)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u112 Z2369 112),Z3746,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2699,(R (R Z4053 u27 27) u91 91),(R (R Z1312 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1338 u122 122),Z2767,(R (R Z4062 u27 27) u91 91)⟩,⟨Z403,Z1726,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z403⟩,⟨(R u15 Z745 15),(R u101 Z1987 101),Z3447,(R u15 Z745 15)⟩,⟨(R u21 Z1078 21),(R u78 Z2375 78),Z3773,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1449 21),Z2806,Z4141⟩,⟨Z479,(R Z1761 u97 97),(R (R Z3155 u117 117) u127 127),Z479⟩,⟨Z894,(R u112 Z2055 112),Z3524,Z894⟩,⟨(R u21 Z1140 21),(R (R Z2567 u52 52) u58 58),Z3829,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u78 Z1529 78),(R Z2882 u52 52),(R u65 Z129 65)⟩,⟨Z512,Z1825,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z512⟩,⟨(R Z930 u81 81),(R Z2142 u58 58),Z3617,(R Z930 u81 81)⟩,⟨Z1195,Z2642,Z3875,Z1195⟩⟩,⟨⟨Z177,(R u63 (R u15 Z1563 15) 63),(R u121 Z2935 121),Z177⟩,⟨(R Z616 u108 108),Z1905,Z3323,(R Z616 u108 108)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2329,Z3665,(R (R Z1013 u28 28) u52 52)⟩,⟨Z1230,Z2685,Z3928,Z1230⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1432,(R Z2776 u53 53),Z4071⟩,⟨(R u65 Z434 65),(R Z1734 u33 33),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R u65 Z434 65)⟩,⟨(R u15 Z785 15),Z2023,Z3495,(R u15 Z785 15)⟩,⟨(R u21 Z1085 21),(R u112 (R (R Z2484 u108 108) u111 111) 112),Z3780,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1493 85),(R (R Z2829 u39 39) u53 53),(R u1 Z90 1)⟩,⟨Z489,Z1775,(R (R Z3180 u58 58) u64 64),Z489⟩,⟨Z899,(R (R (R Z2086 u33 33) u43 43) u45 45),Z3564,Z899⟩,⟨(R u85 Z1157 85),(R Z2589 u122 122),Z3854,(R u85 Z1157 85)⟩⟩,⟨⟨Z150,Z1539,Z2906,Z150⟩,⟨(R u107 Z547 107),(R (R Z1843 u44 44) u52 52),(R u112 Z3304 112),(R u107 Z547 107)⟩,⟨Z946,(R (R Z2167 u108 108) u122 122),Z3639,Z946⟩,⟨Z1201,Z2646,Z3880,Z1201⟩⟩,⟨⟨Z182,(R Z1627 u28 28),(R u121 Z2939 121),Z182⟩,⟨(R u78 Z698 78),(R u37 Z1910 37),Z3331,(R u78 Z698 78)⟩,⟨Z1031,(R (R (R Z2353 u14 14) u45 45) u48 48),Z3689,Z1031⟩,⟨(R u121 Z1268 121),Z2689,Z3936,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1436,Z2793,Z4103⟩,⟨(R u65 Z450 65),Z1750,(R (R Z3102 u108 108) u122 122),(R u65 Z450 65)⟩,⟨(R u112 (R u78 Z816 78) 112),Z2044,Z3505,(R u112 (R u78 Z816 78) 112)⟩,⟨(R u85 Z1108 85),Z2488,Z3816,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1507,(R (R Z2856 u117 117) u127 127),(R u1 Z103 1)⟩,⟨(R u78 Z496 78),(R u107 Z1799 107),Z3186,(R u78 Z496 78)⟩,⟨(R Z908 u17 17),(R u121 (R u107 Z2102 107) 121),Z3570,(R Z908 u17 17)⟩,⟨(R u85 Z1168 85),Z2594,Z3861,(R u85 Z1168 85)⟩⟩,⟨⟨Z158,Z1544,Z2911,Z158⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1866 u108 108),(R u112 Z3309 112),(R (R Z588 u28 28) u44 44)⟩,⟨Z969,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3651,Z969⟩,⟨Z1206,Z2677,(R (R Z3902 u27 27) u91 91),Z1206⟩⟩,⟨⟨Z191,(R (R Z1632 u28 28) u64 64),(R u121 Z2943 121),Z191⟩,⟨(R u78 Z719 78),(R u101 Z1933 101),Z3341,(R u78 Z719 78)⟩,⟨Z1041,(R u112 Z2366 112),Z3712,Z1041⟩,⟨Z1305,Z2693,(R (R Z4034 u27 27) u91 91),Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1440,Z2798,Z4116⟩,⟨Z469,Z1755,(R u57 Z3112 57),Z469⟩,⟨(R u112 Z821 112),Z2050,Z3515,(R u112 Z821 112)⟩,⟨Z1129,Z2541,Z3823,Z1129⟩⟩,⟨⟨(R u65 Z117 65),Z1518,Z2863,(R u65 Z117 65)⟩,⟨Z500,(R u107 Z1811 107),(R Z3206 u122 122),Z500⟩,⟨Z924,Z2135,Z3613,Z924⟩,⟨Z1189,(R (R Z2615 u52 52) u59 59),Z3866,Z1189⟩⟩,⟨⟨Z164,Z1553,(R u57 Z2926 57),Z164⟩,⟨Z594,(R u101 Z1889 101),Z3318,Z594⟩,⟨Z989,(R (R u107 Z2222 107) u111 111),Z3658,Z989⟩,⟨Z1217,Z2681,Z3914,Z1217⟩⟩,⟨⟨Z333,Z1658,(R u121 (R u107 Z3028 107) 121),Z333⟩,⟨(R u47 (R u15 Z728 15) 47),(R u101 Z1938 101),Z3433,(R u47 (R u15 Z728 15) 47)⟩,⟨(R u85 Z1060 85),(R u112 (R u78 Z2370 78) 112),Z3747,(R u85 Z1060 85)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2753,(R (R Z4054 u27 27) u91 91),(R (R Z1314 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1339 u122 122),Z2768,(R (R Z4063 u27 27) u91 91)⟩,⟨Z404,Z1727,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z404⟩,⟨Z777,(R u101 Z1996 101),Z3467,Z777⟩,⟨(R u21 Z1080 21),(R u112 Z2477 112),Z3775,(R u21 Z1080 21)⟩⟩,⟨⟨Z87,Z1470,(R u63 Z2811 63),Z4144⟩,⟨(R Z480 u14 14),(R Z1762 u97 97),Z3158,(R Z480 u14 14)⟩,⟨Z896,(R u112 Z2057 112),Z3525,Z896⟩,⟨(R u21 Z1142 21),Z2579,Z3830,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u78 Z1532 78),(R (R Z2884 u52 52) u64 64),(R u65 Z130 65)⟩,⟨(R u15 Z513 15),Z1831,Z3301,(R u15 Z513 15)⟩,⟨(R Z932 u81 81),(R (R Z2143 u44 44) u58 58),Z3619,(R Z932 u81 81)⟩,⟨Z1197,Z2643,Z3876,Z1197⟩⟩,⟨⟨Z178,(R u63 (R u15 Z1569 15) 63),(R u121 Z2936 121),Z178⟩,⟨(R Z617 u108 108),(R u37 Z1906 37),Z3325,(R Z617 u108 108)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2346,Z3666,(R (R Z1014 u28 28) u52 52)⟩,⟨Z1235,Z2686,Z3929,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1433,(R Z2778 u53 53),Z4072⟩,⟨(R u65 Z440 65),(R Z1735 u33 33),Z3096,(R u65 Z440 65)⟩,⟨Z794,Z2030,Z3496,Z794⟩,⟨(R u85 Z1103 85),(R u112 (R Z2485 u111 111) 112),Z3782,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1500,Z2838,(R u1 Z91 1)⟩,⟨(R u78 Z491 78),(R (R (R Z1787 u33 33) u39 39) u43 43),(R (R Z3181 u58 58) u64 64),(R u78 Z491 78)⟩,⟨Z901,(R u121 (R u107 Z2093 107) 121),Z3566,Z901⟩,⟨(R u85 Z1158 85),(R Z2591 u122 122),Z3858,(R u85 Z1158 85)⟩⟩,⟨⟨Z152,(R u78 Z1540 78),Z2907,Z152⟩,⟨(R (R Z559 u79 79) u91 91),(R (R Z1844 u44 44) u52 52),(R u112 Z3306 112),(R (R Z559 u79 79) u91 91)⟩,⟨(R (R Z957 u17 17) u27 27),(R Z2168 u122 122),Z3641,(R (R Z957 u17 17) u27 27)⟩,⟨Z1202,Z2674,Z3881,Z1202⟩⟩,⟨⟨Z185,(R (R Z1628 u28 28) u64 64),(R u121 Z2940 121),Z185⟩,⟨(R u78 Z700 78),(R u37 Z1911 37),Z3333,(R u78 Z700 78)⟩,⟨Z1037,(R u112 Z2356 112),Z3703,Z1037⟩,⟨(R u121 Z1271 121),Z2690,Z3937,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1437,Z2794,Z4110⟩,⟨Z459,Z1752,(R (R Z3104 u108 108) u122 122),Z459⟩,⟨(R u78 Z817 78),(R u112 Z2045 112),Z3509,(R u78 Z817 78)⟩,⟨(R u85 Z1109 85),(R u57 Z2490 57),Z3817,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1511,(R (R Z2858 u117 117) u127 127),(R u1 Z104 1)⟩,⟨(R u78 Z497 78),(R u107 Z1800 107),Z3198,(R u78 Z497 78)⟩,⟨Z920,(R u121 (R u107 Z2106 107) 121),Z3596,Z920⟩,⟨(R u85 Z1170 85),Z2606,Z3862,(R u85 Z1170 85)⟩⟩,⟨⟨Z159,(R u78 Z1545 78),(R u57 Z2923 57),Z159⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1869 u108 108),(R u112 Z3310 112),(R (R Z589 u28 28) u44 44)⟩,⟨Z972,(R (R (R u107 Z2219 107) u108 108) u111 111),Z3653,Z972⟩,⟨Z1213,Z2678,Z3903,Z1213⟩⟩,⟨⟨(R u78 Z284 78),Z1644,(R u121 Z2944 121),(R u78 Z284 78)⟩,⟨(R u78 Z720 78),(R u101 Z1934 101),Z3351,(R u78 Z720 78)⟩,⟨(R u21 Z1044 21),(R u112 Z2367 112),Z3713,(R u21 Z1044 21)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2696,Z4046,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1441 u91 91),(R Z2802 u117 117),Z4117⟩,⟨Z473,Z1758,(R u63 (R u57 Z3118 57) 63),Z473⟩,⟨(R u112 Z822 112),(R u112 Z2051 112),Z3517,(R u112 Z822 112)⟩,⟨(R u21 Z1130 21),(R (R Z2562 u52 52) u58 58),Z3825,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1521 u14 14),Z2869,(R u65 Z118 65)⟩,⟨(R u78 Z502 78),(R Z1814 u97 97),(R Z3207 u122 122),(R u78 Z502 78)⟩,⟨Z925,(R (R Z2138 u44 44) u58 58),Z3614,Z925⟩,⟨Z1190,(R (R Z2616 u52 52) u59 59),Z3868,Z1190⟩⟩,⟨⟨Z173,(R u63 Z1557 63),(R u57 Z2927 57),Z173⟩,⟨Z597,(R u101 Z1891 101),Z3319,Z597⟩,⟨Z990,(R u101 Z2310 101),Z3660,Z990⟩,⟨Z1221,Z2682,Z3916,Z1221⟩⟩,⟨⟨Z372,Z1712,(R u121 (R u107 Z3039 107) 121),Z372⟩,⟨(R u47 (R u15 Z731 15) 47),(R u101 Z1941 101),Z3434,(R u47 (R u15 Z731 15) 47)⟩,⟨(R u85 Z1066 85),(R u112 (R u78 Z2371 78) 112),Z3749,(R u85 Z1066 85)⟩,⟨Z1326,Z2764,(R (R Z4057 u27 27) u91 91),Z1326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1340 u122 122),Z2770,Z4067⟩,⟨Z405,Z1729,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z405⟩,⟨(R u15 Z782 15),(R Z2009 u111 111),Z3488,(R u15 Z782 15)⟩,⟨(R u21 Z1081 21),(R u112 (R (R Z2482 u108 108) u111 111) 112),Z3776,(R u21 Z1081 21)⟩⟩,⟨⟨Z88,(R u85 Z1481 85),(R u63 Z2815 63),Z4150⟩,⟨(R u78 Z486 78),(R Z1763 u97 97),Z3178,(R u78 Z486 78)⟩,⟨Z897,Z2064,Z3545,Z897⟩,⟨(R u21 Z1144 21),Z2580,Z3832,(R u21 Z1144 21)⟩⟩,⟨⟨Z141,(R u78 Z1536 78),(R (R Z2885 u52 52) u64 64),Z141⟩,⟨(R u15 Z517 15),(R (R Z1839 u44 44) u52 52),(R u112 Z3302 112),(R u15 Z517 15)⟩,⟨Z936,(R (R Z2164 u108 108) u122 122),Z3620,Z936⟩,⟨Z1199,Z2644,Z3877,Z1199⟩⟩,⟨⟨Z179,(R u63 (R u15 Z1573 15) 63),(R u121 Z2937 121),Z179⟩,⟨(R (R (R Z643 u5 5) u14 14) u45 45),(R u37 Z1907 37),Z3327,(R (R (R Z643 u5 5) u14 14) u45 45)⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R (R Z2351 u14 14) u45 45) u48 48),Z3668,(R (R Z1015 u28 28) u52 52)⟩,⟨(R u57 Z1242 57),Z2687,Z3932,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1434,Z2790,Z4075⟩,⟨(R u65 Z446 65),(R Z1737 u33 33),(R (R Z3099 u108 108) u122 122),(R u65 Z446 65)⟩,⟨(R u78 Z814 78),(R (R Z2035 u39 39) u48 48),Z3500,(R u78 Z814 78)⟩,⟨(R u85 Z1104 85),(R u112 (R (R Z2486 u108 108) u111 111) 112),Z3783,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1501,Z2839,(R u1 Z92 1)⟩,⟨(R u78 Z492 78),(R (R (R Z1791 u33 33) u39 39) u43 43),(R Z3183 u58 58),(R u78 Z492 78)⟩,⟨Z903,(R u121 Z2096 121),Z3568,Z903⟩,⟨(R u85 Z1159 85),(R Z2592 u122 122),Z3859,(R u85 Z1159 85)⟩⟩,⟨⟨Z155,(R u78 Z1542 78),Z2908,Z155⟩,⟨Z565,Z1845,(R u112 Z3307 112),Z565⟩,⟨(R (R Z962 u17 17) u27 27),(R (R Z2169 u108 108) u122 122),Z3644,(R (R Z962 u17 17) u27 27)⟩,⟨Z1203,Z2675,Z3882,Z1203⟩⟩,⟨⟨Z186,(R (R Z1629 u28 28) u64 64),(R u121 Z2941 121),Z186⟩,⟨(R u78 Z709 78),(R u37 Z1913 37),Z3337,(R u78 Z709 78)⟩,⟨Z1038,(R u112 Z2358 112),Z3708,Z1038⟩,⟨(R (R Z1282 u81 81) u91 91),Z2691,Z3938,(R (R Z1282 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1438,Z2796,Z4111⟩,⟨Z462,Z1753,Z3105,Z462⟩,⟨(R u112 (R u78 Z818 78) 112),(R u112 Z2046 112),Z3510,(R u112 (R u78 Z818 78) 112)⟩,⟨(R u85 Z1111 85),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3820,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z115 65),Z1513,Z2859,(R u65 Z115 65)⟩,⟨(R u78 Z498 78),Z1801,Z3199,(R u78 Z498 78)⟩,⟨Z922,Z2117,Z3598,Z922⟩,⟨Z1182,Z2610,Z3863,Z1182⟩⟩,⟨⟨Z160,(R u78 Z1546 78),(R u57 Z2924 57),Z160⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1870 u108 108),(R Z3312 u127 127),(R (R Z590 u28 28) u44 44)⟩,⟨(R (R Z983 u81 81) u91 91),(R (R u107 Z2220 107) u108 108),Z3654,(R (R Z983 u81 81) u91 91)⟩,⟨Z1215,Z2679,Z3906,Z1215⟩⟩,⟨⟨(R u78 Z288 78),Z1655,(R (R u121 Z2945 121) u122 122),(R u78 Z288 78)⟩,⟨(R u78 Z722 78),(R u101 Z1936 101),Z3412,(R u78 Z722 78)⟩,⟨(R u21 Z1050 21),(R u112 (R u78 Z2368 78) 112),Z3715,(R u21 Z1050 21)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2698,(R (R Z4050 u27 27) u91 91),(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1442 u91 91),(R Z2803 u117 117),Z4120⟩,⟨Z474,(R Z1759 u97 97),(R u121 Z3137 121),Z474⟩,⟨(R u112 Z823 112),(R u112 Z2052 112),Z3519,(R u112 Z823 112)⟩,⟨(R u21 Z1131 21),(R (R Z2563 u52 52) u58 58),Z3827,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1524 u14 14),(R (R Z2880 u52 52) u64 64),(R u65 Z125 65)⟩,⟨(R u78 Z503 78),Z1818,(R Z3209 u122 122),(R u78 Z503 78)⟩,⟨Z927,(R (R Z2140 u44 44) u58 58),Z3615,Z927⟩,⟨Z1191,(R (R Z2618 u52 52) u59 59),Z3873,Z1191⟩⟩,⟨⟨Z175,(R u15 Z1561 15),(R u57 Z2928 57),Z175⟩,⟨(R Z613 u108 108),(R u101 Z1895 101),Z3321,(R Z613 u108 108)⟩,⟨(R Z1010 u28 28),(R u101 Z2322 101),Z3661,(R Z1010 u28 28)⟩,⟨Z1225,Z2683,(R (R Z3924 u27 27) u91 91),Z1225⟩⟩,⟨⟨Z373,Z1723,Z3052,Z373⟩,⟨(R u47 (R u15 Z734 15) 47),Z1957,Z3436,(R u47 (R u15 Z734 15) 47)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u78 Z2373 78),Z3756,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1336 u122 122),Z2765,(R (R Z4058 u27 27) u91 91),(R Z1336 u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
