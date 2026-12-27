import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2692074 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 57349) (lf 57349)) (lf 12685025453) (lf 12322920481182758518798) (lf 1007699)) (node (node (lf 1207006482650996740) (lf 117659824472116) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 12550824083) (lf 14967038151) (lf 25636585534)) (node (lf 18143619768341) (lf 16980091067) (lf 15101305041) (lf 3424553)) (node (lf 125905692598437) (lf 56630687899719) (lf 8855486620552901755048) (lf 3424597))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 62128917192777) (lf 16712130791)) (node (node (lf 7674638256168252850312) (lf 109964048269376) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 103915996881045) (lf 16711852233) (lf 3162371)) (node (lf 14698373275) (lf 4362592303) (lf 1603340847750594596) (lf 3391797)) (node (lf 96218610196615) (lf 44535120453701) (lf 139104396091621) (lf 3293533))) (node (node (node (lf 11208302727) (lf 126453501706256) (lf 11208302727) (lf 11208302727)) (lf 35737416605737) (lf 1728595) (lf 1024123)) (node (node (lf 29138736029701) (lf 138551887888456) (lf 29138736029701) (lf 29138736029701)) (lf 864792845361676440) (lf 16846119067) (lf 3383707)) (node (lf 2214797329) (lf 141300197728417) (lf 1612345298024710182) (lf 3522881)) (node (lf 101716168335525) (lf 8560226109437932765320) (lf 7584210991) (lf 3424613))) (node (node (node (lf 40134926082057) (lf 138548666662936) (lf 40134926082057) (lf 40134926082057)) (lf 132503030849681) (lf 1531274456545771588) (lf 14020088513050138345532)) (node (node (lf 12147925125) (lf 131956428636256) (lf 12147925125) (lf 12147925125)) (lf 35738222026805) (lf 139103322218709) (lf 3522841)) (node (lf 106113677861009) (lf 55531042021381) (lf 132506789404873) (lf 3490121)) (node (lf 483373) (lf 14027432133) (lf 1657386792662171696) (lf 3244399)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 14966972615) (lf 679987)) (node (node (lf 11611021453) (lf 131953475846196) (lf 11611021453) (lf 11611021453)) (lf 29140480991253) (lf 14430150857) (lf 141304224751841)) (node (lf 10330320810210796666888) (lf 12953559213) (lf 17248821409) (lf 3162411)) (node (lf 99517413499013) (lf 56630687883271) (lf 1941613) (lf 3359063))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (lf 11745419407) (lf 101553310987325458780586000) (lf 3080313)) (node (node (lf 1812127763) (lf 125357211287616) (lf 1812127763) (lf 1812127763)) (lf 846776247694688404) (lf 15101141145) (lf 3252619)) (node (lf 990879889287708812) (lf 1581121) (lf 130307497435301) (lf 3522869)) (node (lf 95668787273862) (lf 1477224663142154308) (lf 139104396091565) (lf 3408225))) (node (node (node (lf 1122313) (lf 92369177608216) (lf 1122313) (lf 1122313)) (lf 62126769446957) (lf 6107619411) (lf 1007675)) (node (node (lf 10182836929063844724740) (lf 126458065109076) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 8254890043) (lf 68725987057755) (lf 3195149)) (node (lf 6509830161) (lf 9445602264933595545776) (lf 131407143297191) (lf 3260741)) (node (lf 101716705222821) (lf 181425459019852) (lf 13503521126143398363182) (lf 3359079))) (node (node (node (lf 84122371432583) (lf 109962437656616) (lf 84122371432583) (lf 84122371432583)) (lf 106114751766673) (lf 14295916741) (lf 141304224768189)) (node (node (lf 1237015) (lf 131956697071716) (lf 1237015) (lf 1237015)) (lf 68723839311925) (lf 16980386013) (lf 3522847)) (node (lf 29140078370853) (lf 125907840344261) (lf 128108608430249) (lf 3244363)) (node (lf 1532077) (lf 15906480325) (lf 141303419363565) (lf 3375473)))) (node (node (node (node (lf 2483101701) (lf 3375485) (lf 2483101701) (lf 2483101701)) (lf 1433647) (lf 1712209) (lf 2023603)) (node (node (lf 96216999387271) (lf 1736788) (lf 96216999387271) (lf 96216999387271)) (lf 1387137825643986964) (lf 16711950551) (lf 141304224555201)) (node (lf 1261025489527668744) (lf 139100905971885) (lf 194620404039779) (lf 3309867)) (node (lf 1026919682631073957) (lf 118211393167559) (lf 68727060930637) (lf 3490135))) (node (node (node (lf 1543577607) (lf 98965710602256) (lf 1543577607) (lf 1543577607)) (lf 16040452239) (lf 132506252353743) (lf 3080313)) (node (node (lf 10403111059) (lf 138551351017536) (lf 10403111059) (lf 10403111059)) (lf 136902151184565) (lf 1008923978503880856) (lf 3350935)) (node (lf 990895282853150860) (lf 35738221944865) (lf 1062975421309026468) (lf 3309885)) (node (lf 26940786663433) (lf 1477224663142137864) (lf 1080994217999302828) (lf 3514795))) (node (node (node (lf 40134925950983) (lf 109961363914776) (lf 40134925950983) (lf 40134925950983)) (lf 62126769446929) (lf 14295916691) (lf 138555311210682)) (node (node (lf 99516071190675) (lf 123159664394326) (lf 99516071190675) (lf 99516071190675)) (lf 12819341499) (lf 68725987057741) (lf 3522833)) (node (lf 53330676293657) (lf 9445602263833815416992) (lf 9076843046387410583718) (lf 3211591)) (node (lf 128105521160357) (lf 14631420108) (lf 131407143362735) (lf 3506535))) (node (node (node (lf 92918464454789) (lf 125355600674856) (lf 92918464454789) (lf 92918464454789)) (lf 132503030800529) (lf 990909030104334484) (lf 141304224653501)) (node (node (lf 5838675991) (lf 136354877866086) (lf 5838675991) (lf 5838675991)) (lf 11658900736126696767540) (lf 123710025162959) (lf 3326245)) (node (lf 55528894308389) (lf 125907840311429) (lf 136904835899593) (lf 3359055)) (node (lf 3288703013) (lf 15906480269) (lf 141303419314385) (lf 3482023)))) (node (node (node (node (lf 4630814725) (lf 3473789) (lf 4630814725) (lf 4630814725)) (lf 4228243495) (lf 53331750412305) (lf 1859795)) (node (node (lf 82209907356971112272592904) (lf 1884262) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 101716973740197) (lf 16711868569) (lf 141303419248833)) (node (lf 12416393353) (lf 1564735) (lf 59930162520101) (lf 3260721)) (node (lf 56628003282983) (lf 127008023109831) (lf 68726792429613) (lf 3178845))) (node (node (node (lf 2617434119) (lf 116557896908816) (lf 2617434119) (lf 2617434119)) (lf 26941189333009) (lf 132506252353737) (lf 17249018089)) (node (node (lf 1220629) (lf 125357748158536) (lf 1220629) (lf 1220629)) (lf 106115288604825) (lf 8255152219) (lf 3482023)) (node (lf 1288063580436119574) (lf 1441187619047604256) (lf 56631493189671) (lf 3408193)) (node (lf 1333088032240467976) (lf 14027399365) (lf 7584211047) (lf 3309923))) (node (node (node (lf 40134925950981) (lf 125354526933016) (lf 40134925950981) (lf 40134925950981)) (lf 97318524493969) (lf 1744981) (lf 68726792364093)) (node (node (lf 12147957909) (lf 136353804124246) (lf 12147957909) (lf 12147957909)) (lf 12819325083) (lf 12839492372788973043788) (lf 3408153)) (node (lf 15100813465) (lf 55531042054213) (lf 136904835916005) (lf 3375433)) (node (lf 8560118005452542083208) (lf 7315529805) (lf 62129856946257) (lf 3309933))) (node (node (node (lf 110512261177481) (lf 1474612) (lf 110512261177481) (lf 110512261177481)) (lf 3557187603) (lf 188022327492630) (lf 1139548160517701820)) (node (node (lf 118207768879251) (lf 138555109113976) (lf 118207768879251) (lf 118207768879251)) (lf 12953559227) (lf 1585320401323032608) (lf 3309863)) (node (lf 55528894275589) (lf 1026937276964839556) (lf 136905372803241) (lf 3162451)) (node (lf 7315234853) (lf 5436465167) (lf 9445818464107209818288) (lf 3391859))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 155653) (lf 155653)) (lf 15906250925) (lf 14027448519) (lf 1007667)) (node (node (lf 1207006484530069517) (lf 123157382692916) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 102266662445202) (lf 14430036119) (lf 25636487230)) (node (lf 13745439023113) (lf 106115557138605) (lf 17248821469) (lf 3457321)) (node (lf 99517145063557) (lf 47833655336967) (lf 9150634525732254580904) (lf 3473749))) (node (node (node (lf 11074117765) (lf 3408255) (lf 11074117765) (lf 11074117765)) (lf 12819243183) (lf 53331750363153) (lf 16712130775)) (node (node (lf 7674638256168252833928) (lf 116561118134336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 846777897163571364) (lf 14295834777) (lf 3187075)) (node (lf 119859250946194) (lf 532543) (lf 1603336999258325028) (lf 3424565)) (node (lf 127005338443943) (lf 40136939708425) (lf 132507057823949) (lf 3342685))) (node (node (node (lf 13355786375) (lf 131951059927056) (lf 13355786375) (lf 13355786375)) (lf 26941055115281) (lf 5839167571) (lf 8389615707)) (node (node (lf 46730922074117) (lf 117661971955796) (lf 46730922074117) (lf 46730922074117)) (lf 1116994424494424216) (lf 9224371956933029675162) (lf 3178761)) (node (lf 4362346521) (lf 141300197695649) (lf 1612349146650951718) (lf 3547567)) (node (lf 101716705222823) (lf 647245) (lf 7449927759) (lf 3457381))) (node (node (node (lf 79790579942186610048679940) (lf 98967321215016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 106114751766697) (lf 1531274456545771540) (lf 14020088513050138345532)) (node (node (lf 14295670933) (lf 136354475212896) (lf 14295670933) (lf 14295670933)) (lf 68723839311931) (lf 15101305045) (lf 3277083)) (node (lf 123708011454617) (lf 11953868503918762827780) (lf 132506789404841) (lf 3539273)) (node (lf 483375) (lf 14832771277) (lf 13577312605488510795824) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 16040714439) (lf 1666398938913718322)) (node (node (lf 13758505101) (lf 136351522422836) (lf 13758505101) (lf 13758505101)) (lf 33538661720085) (lf 16711868629) (lf 141304224751809)) (node (lf 1261025489527685140) (lf 139101174472877) (lf 9445746397716005126304) (lf 3195179)) (node (lf 125906229502117) (lf 12027664488512367419398) (lf 68727060930661) (lf 3408215))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 101553901283135817486237712) (lf 3080313)) (node (node (lf 3422740499) (lf 126456722931776) (lf 3422740499) (lf 3422740499)) (lf 846777897163456660) (lf 16711950489) (lf 3260675)) (node (lf 990895282853200020) (lf 35738356260913) (lf 1062977070778040516) (lf 3178813)) (node (lf 1384489) (lf 12101424440460528091144) (lf 139104127590605) (lf 3440993))) (node (node (node (lf 13745036271623) (lf 98966247473176) (lf 13745036271623) (lf 13745036271623)) (lf 35737416572945) (lf 5839151123) (lf 16980599003)) (node (node (lf 10182981044251920580612) (lf 131955623329876) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 4228341811) (lf 68725718605909) (lf 3260685)) (node (lf 6510092321) (lf 9445602264933595545760) (lf 9076870068535266394310) (lf 3293509)) (node (lf 97318121808009) (lf 1695949) (lf 132507192058063) (lf 3408231))) (node (node (node (lf 92918464454791) (lf 116559507521576) (lf 92918464454791) (lf 92918464454791)) (lf 132504104607917) (lf 14295916693) (lf 139105067180253)) (node (node (lf 1677910035) (lf 136354743648356) (lf 1677910035) (lf 1677910035)) (lf 68723839311917) (lf 16980353237) (lf 3178789)) (node (lf 24741763391493) (lf 125908377215173) (lf 136905372803301) (lf 3260747)) (node (lf 1532079) (lf 13758931085) (lf 132507192107185) (lf 3408241)))) (node (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 53331750412361) (lf 2056419)) (node (node (lf 113809185431687) (lf 1753174) (lf 113809185431687) (lf 113809185431687)) (lf 11363464594523139899412) (lf 15101255833) (lf 141303956250849)) (node (lf 12416393367) (lf 16980091061) (lf 15504023779) (lf 3326251)) (node (lf 1026915284316102788) (lf 127007486189767) (lf 68727060930605) (lf 3539287))) (node (node (node (lf 2617319431) (lf 1179664) (lf 2617319431) (lf 2617319431)) (lf 8781505959783715618958) (lf 132505178579145) (lf 3080313)) (node (node (lf 12013756563) (lf 116561655005256) (lf 12013756563) (lf 12013756563)) (lf 101716973658265) (lf 1117015867253129368) (lf 3375365)) (node (lf 4228128795) (lf 1441187619047702576) (lf 1062977070777794724) (lf 3326269)) (node (lf 26940786647049) (lf 13490512069) (lf 1135039063399170220) (lf 3539297))) (node (node (node (lf 40133315338245) (lf 116558433779736) (lf 40133315338245) (lf 40133315338245)) (lf 91880723694654925561987088) (lf 14698602707) (lf 2072701)) (node (node (lf 12147925139) (lf 125358687682646) (lf 12147925139) (lf 12147925139)) (lf 12685107379) (lf 68725718556749) (lf 3178773)) (node (lf 53330676293649) (lf 1613893) (lf 9076870068535266164902) (lf 3227975)) (node (lf 128104447385737) (lf 1679437) (lf 131957436039342) (lf 3178861))) (node (node (node (lf 92919001325701) (lf 126455112319016) (lf 92919001325701) (lf 92919001325701)) (lf 132504104607889) (lf 1761367) (lf 1153060609606910172)) (node (node (lf 47830433718279) (lf 138553901154406) (lf 47830433718279) (lf 47830433718279)) (lf 11658900736126696767532) (lf 1843297) (lf 3162407)) (node (lf 55528088969221) (lf 125908377182341) (lf 136904835899561) (lf 3178833)) (node (lf 4094042157) (lf 1695823) (lf 9445818464107210014928) (lf 3506545)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3506557) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7449468967) (lf 53331750395977) (lf 1859763)) (node (node (lf 6493974569610265067656) (lf 1966192) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 103915996995749) (lf 15101239497) (lf 1157563659344281824)) (node (lf 6789122479188201341064) (lf 4362592315) (lf 55531981545509) (lf 3227955)) (node (lf 56627600613383) (lf 127008023044231) (lf 13429734148748914294828) (lf 3195229))) (node (node (node (lf 4764917767) (lf 117657408552976) (lf 4764917767) (lf 4764917767)) (lf 62125695688745) (lf 132505178546321) (lf 17249018041)) (node (node (lf 29138736029715) (lf 126457259802696) (lf 29138736029715) (lf 29138736029715)) (lf 136902151184553) (lf 12765696388745191374874) (lf 3514795)) (node (lf 1288063580436119566) (lf 1441187618913386528) (lf 61029808136231) (lf 3440961)) (node (lf 1333091880732508168) (lf 15638012101) (lf 62129856897103) (lf 3342691))) (node (node (node (lf 22541666230281) (lf 126454038577176) (lf 22541666230281) (lf 22541666230281)) (lf 132503030849705) (lf 51132995624981) (lf 1711436586065690716)) (node (node (lf 14295441557) (lf 138552827412566) (lf 14295441557) (lf 14295441557)) (lf 12550824091) (lf 139103322218715) (lf 3424537)) (node (lf 12953329809) (lf 46734143692805) (lf 128108608659657) (lf 3408201)) (node (lf 8560118009301034123400) (lf 6241755205) (lf 62129856946225) (lf 3342701))) (node (node (node (lf 110512261243017) (lf 105565196386356) (lf 110512261243017) (lf 110512261243017)) (lf 1378133375302656018) (lf 1540278906820018198) (lf 1153060608667254972)) (node (lf 118207768879239) (lf 139101174472891) (lf 193520556802080) (lf 3326247)) (node (lf 10773348923201055662084) (lf 1630279) (lf 132506789159081) (lf 3277139)) (node (lf 7315365933) (lf 7449731143) (lf 9445818464106941382832) (lf 3424627))))) (node (node (node (node (node (lf 141838207991812) (lf 3449251) (lf 141838207991812) (lf 141838207991812)) (lf 12684992677) (lf 14966989007) (lf 811091)) (node (node (lf 1207006484530044932) (lf 125356405981236) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 1482805) (lf 9076798001593970114710) (lf 210014909087806)) (node (lf 18143619768329) (lf 12953559221) (lf 15101304993) (lf 3506473)) (node (lf 125906229469349) (lf 56629748359175) (lf 9150666052579047833768) (lf 3490133))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (lf 16040468655) (lf 62127843385361) (lf 16577781975)) (node (node (lf 1543675923) (lf 117660629778496) (lf 1543675923) (lf 1543675923)) (lf 846777897163571348) (lf 16711852185) (lf 3195139)) (node (lf 12684796045) (lf 516155) (lf 1603340847750348836) (lf 3473717)) (node (lf 127004935774343) (lf 44535120453641) (lf 132507057823917) (lf 3318163))) (node (node (node (lf 13355901063) (lf 136349106503696) (lf 13355901063) (lf 13355901063)) (lf 62125695672361) (lf 6107603027) (lf 8389615675)) (node (node (lf 46732801155093) (lf 123159530176596) (lf 46732801155093) (lf 46732801155093)) (lf 1116998273120665752) (lf 1810525) (lf 3211529)) (node (lf 6509830169) (lf 141300197630113) (lf 128108608413863) (lf 3178821)) (node (lf 97318121824393) (lf 745549) (lf 7449927727) (lf 3506533))) (node (node (node (lf 79791760533807327459983364) (lf 1376296) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 97318390276241) (lf 1531270608053633044) (lf 1711436585126035516)) (node (node (lf 117110136283269) (lf 138553498501216) (lf 117110136283269) (lf 117110136283269)) (lf 68723570860085) (lf 139103322218701) (lf 3326235)) (node (lf 123708011454609) (lf 11953940561512800755716) (lf 136904835915977) (lf 3162443)) (node (lf 163831125229612) (lf 15906513101) (lf 1657386792661942320) (lf 3309935)))) (node (node (node (node (lf 9798992004) (lf 3187075) (lf 9798992004) (lf 9798992004)) (lf 15906218125) (lf 13893165199) (lf 2056439)) (node (node (lf 918828891648401540) (lf 1572928) (lf 918828891648401540) (lf 918828891648401540)) (lf 1387141674136125476) (lf 14430150809) (lf 141304224686305)) (node (lf 1261021641035644936) (lf 16980123837) (lf 1859683) (lf 3244331)) (node (lf 125906229436549) (lf 12027736546106405347334) (lf 62129722662989) (lf 3424599))) (node (node (node (lf 7231862348606289805445) (lf 83572547584016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819226767) (lf 101553901350691461298487312) (lf 3080313)) (node (node (lf 5570224147) (lf 131954281152576) (lf 5570224147) (lf 5570224147)) (lf 106115288703145) (lf 16711753881) (lf 3293443)) (node (lf 990895282853200012) (lf 35738356260897) (lf 1062977070778040484) (lf 3244349)) (node (lf 26940786663461) (lf 1477220814650114056) (lf 139104127590573) (lf 3473761))) (node (node (node (lf 22541666164743) (lf 1245208) (lf 22541666164743) (lf 22541666164743)) (lf 62126769446953) (lf 12470404365078758055954) (lf 16980598971)) (node (node (lf 10182981059645083369476) (lf 136353669906516) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 4228341787) (lf 53332555767885) (lf 3293453)) (node (lf 35736342700049) (lf 9445602264933595480224) (lf 9076870068535266394278) (lf 3342661)) (node (lf 128104984289445) (lf 1794253) (lf 132507192058031) (lf 3424615))) (node (node (node (lf 92919001325703) (lf 117659019165736) (lf 92919001325703) (lf 92919001325703)) (lf 106114751733905) (lf 14832804037) (lf 139105067180221)) (node (node (lf 47830433718291) (lf 138553766936676) (lf 47830433718291) (lf 47830433718291)) (lf 68723570810925) (lf 16980353229) (lf 3227941)) (node (lf 55528357437477) (lf 125907571875973) (lf 132506789388489) (lf 3293515)) (node (lf 12483674284) (lf 15906611405) (lf 141303419363505) (lf 3441009)))) (node (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (lf 4228259887) (lf 62127843434569) (lf 2056403)) (node (node (lf 113811198713999) (lf 1835104) (lf 113811198713999) (lf 113811198713999)) (lf 1387141674136010772) (lf 16711868617) (lf 141303956250817)) (node (lf 12416393365) (lf 16980091053) (lf 1876069) (lf 3522861)) (node (lf 1368103) (lf 127008023060679) (lf 62129722466349) (lf 3359067))) (node (node (node (lf 4764803079) (lf 105562780467216) (lf 4764803079) (lf 4764803079)) (lf 1450033) (lf 132506252353741) (lf 17249018103)) (node (node (lf 14161240211) (lf 117661166649416) (lf 14161240211) (lf 14161240211)) (lf 136901614280873) (lf 1794139) (lf 3416479)) (node (lf 4228128791) (lf 1441187619047702560) (lf 1892455) (lf 3350935)) (node (lf 10920688686960707141640) (lf 14027399367) (lf 1135037413527748780) (lf 3162467))) (node (node (node (lf 22541666164741) (lf 117657945423896) (lf 22541666164741) (lf 22541666164741)) (lf 91882494649641645491191824) (lf 14430134419) (lf 68727732019293)) (node (node (lf 117110136283283) (lf 126458199326806) (lf 117110136283283) (lf 117110136283283)) (lf 12685107355) (lf 12839366271999406669900) (lf 3277077)) (node (lf 10805780625) (lf 46734412161093) (lf 9076870067985174806694) (lf 3293511)) (node (lf 8560118009301034123428) (lf 5436448837) (lf 131407076245678) (lf 3195245))) (node (node (node (lf 110512261111941) (lf 131952670539816) (lf 110512261111941) (lf 110512261111941)) (lf 1466419) (lf 47834326425623) (lf 1153060609606910140)) (node (node (lf 5838659603) (lf 136355548954736) (lf 5838659603) (lf 5838659603)) (lf 11658900734477227950124) (lf 53332555735073) (lf 3211559)) (node (lf 55528894341157) (lf 954875284611965060) (lf 128108474212521) (lf 3211601)) (node (lf 7315267629) (lf 5436465223) (lf 9445818464107210014896) (lf 3539313)))) (node (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (lf 7449600047) (lf 62127843418185) (lf 1728691)) (node (node (lf 7674638247921714299016) (lf 2031736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 103916265447589) (lf 16711950549) (lf 1157563658807279808)) (node (lf 1270064576834265106) (lf 4362592315) (lf 59930162274341) (lf 3277107)) (node (lf 1324083581899038726) (lf 963883583378350214) (lf 13429788193594314162220) (lf 3244381))) (node (node (node (lf 4765048839) (lf 123154966773776) (lf 4765048839) (lf 4765048839)) (lf 35737416622097) (lf 132506252353681) (lf 1153058410315186360)) (node (node (lf 46730922074131) (lf 131954818023496) (lf 46730922074131) (lf 46730922074131)) (lf 136902151184537) (lf 14832853147) (lf 3522821)) (node (lf 1288063580436086798) (lf 141300197744829) (lf 1612349146651181126) (lf 3473729)) (node (lf 1333091880732491784) (lf 13490495625) (lf 62129856897071) (lf 3375461))) (node (node (node (lf 40133852274697) (lf 131951596797976) (lf 40133852274697) (lf 40133852274697)) (lf 106114751783057) (lf 46734814781461) (lf 1711436586065690684)) (node (node (lf 99516071190661) (lf 125359358771296) (lf 99516071190661) (lf 99516071190661)) (lf 16845856923) (lf 15101305051) (lf 3473689)) (node (lf 15100813457) (lf 55530236715013) (lf 128108608659625) (lf 3424585)) (node (lf 8560118009301034107016) (lf 7315497029) (lf 62129856716849) (lf 3162479))) (node (node (node (lf 7379382255801213173892) (lf 109963242962996) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12550840499) (lf 188022327394326) (lf 25636585582)) (node (lf 117657878806662) (lf 12685107381) (lf 193520556703776) (lf 3375401)) (node (lf 10773348927599370608644) (lf 47834058006599) (lf 136904835670185) (lf 3375445)) (node (lf 90673421238059478307602444) (lf 5302181903) (lf 9445818463007429755056) (lf 3252619))))) (node (node (node (node (node (lf 1106053) (lf 3473785) (lf 1106053) (lf 1106053)) (lf 11611185293) (lf 16040730831) (lf 811059)) (node (node (lf 9731940485) (lf 126455917625396) (lf 9731940485) (lf 9731940485)) (lf 33538661834773) (lf 15101255893) (lf 141304224751857)) (node (lf 18143619751945) (lf 139101174472885) (lf 15101206689) (lf 3522857)) (node (lf 125905424130181) (lf 56630687948871) (lf 9150666052578913616040) (lf 3539285))) (node (node (node (lf 11074183301) (lf 3473791) (lf 11074183301) (lf 11074183301)) (lf 12819226791) (lf 62128917192721) (lf 2039929)) (node (node (lf 5570207763) (lf 123158187999296) (lf 5570207763) (lf 5570207763)) (lf 828761849185206420) (lf 16711950537) (lf 3227907)) (node (lf 846764701211852940) (lf 516143) (lf 130307766132901) (lf 3506485)) (node (lf 127005338427527) (lf 44535120437257) (lf 139104396091597) (lf 3375457))) (node (node (node (lf 13356032135) (lf 138548129792016) (lf 13356032135) (lf 13356032135)) (lf 35737416605713) (lf 5704933395) (lf 1007707)) (node (node (lf 46732801122309) (lf 125358553464916) (lf 46732801122309) (lf 46732801122309)) (lf 4228358203) (lf 53332555817045) (lf 3178765)) (node (lf 4362346513) (lf 7121298999747529801888) (lf 127008828350631) (lf 3227973)) (node (lf 128105521160359) (lf 745551) (lf 7449731119) (lf 3539301))) (node (node (node (lf 79791760605864921497911300) (lf 105564391079976) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132503030833321) (lf 1531274456545656852) (lf 141304224768237)) (node (node (lf 7822230218758660702340) (lf 126459138850916) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 35738221977645) (lf 15101305037) (lf 3359007)) (node (lf 1351717) (lf 11953940565911115702276) (lf 136904835915945) (lf 3195211)) (node (lf 1433773) (lf 14832738501) (lf 1657386792527724592) (lf 3342703)))) (node (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (lf 8707709976289488437388) (lf 16040714383) (lf 2023651)) (node (node (lf 1171471) (lf 1638472) (lf 1171471) (lf 1171471)) (lf 1387141674136125460) (lf 15101255881) (lf 141304224686273)) (node (lf 1261025489527685128) (lf 12685058221) (lf 6913040483) (lf 3260715)) (node (lf 810742502202318980) (lf 12027736550504854511622) (lf 62129722662957) (lf 3473751))) (node (node (node (lf 1105927) (lf 92368640737296) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 132505178595529) (lf 3080313)) (node (node (lf 10403094675) (lf 136352327729216) (lf 10403094675) (lf 10403094675)) (lf 106115288703129) (lf 1117015867253227720) (lf 3326211)) (node (lf 990895282450497676) (lf 35738356162593) (lf 1044961022799544484) (lf 3277117)) (node (lf 22542605918217) (lf 1477224663142154248) (lf 139104127393965) (lf 3490145))) (node (node (node (lf 40133852209159) (lf 105563317338136) (lf 40133852209159) (lf 40133852209159)) (lf 62125695639569) (lf 14430150867) (lf 16846119099)) (node (node (lf 10268876947) (lf 138552693194836) (lf 10268876947) (lf 10268876947)) (lf 8254906427) (lf 68725987057749) (lf 3326221)) (node (lf 53328528744465) (lf 9445602264933327044768) (lf 8781695141208057757862) (lf 3162439)) (node (lf 101716168319113) (lf 1794255) (lf 132507191861423) (lf 3457383))) (node (node (node (lf 110512261111943) (lf 123156577386536) (lf 110512261111943) (lf 110512261111943)) (lf 132504104607913) (lf 14295802005) (lf 141304224653533)) (node (node (lf 1677910023) (lf 131956831289446) (lf 1677910023) (lf 1677910023)) (lf 11658630518499585720364) (lf 123710025195735) (lf 3309861)) (node (lf 29139809902597) (lf 125908377247941) (lf 132506789388457) (lf 3342667)) (node (lf 1417261) (lf 14832738445) (lf 141303419347121) (lf 3457393)))) (node (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (lf 7449485359) (lf 62128917192783) (lf 2056371)) (node (node (lf 44533509398543) (lf 1867876) (lf 44533509398543) (lf 44533509398543)) (lf 103916265447603) (lf 14430052505) (lf 141303956119745)) (node (lf 12416458905) (lf 9298023808194401697964) (lf 59930162520133) (lf 3178801)) (node (lf 25841275035655) (lf 127007083520135) (lf 68726792429645) (lf 3391835))) (node (node (node (lf 1543626759) (lf 109960827043856) (lf 1543626759) (lf 1543626759)) (lf 35737416622121) (lf 132505178579089) (lf 16712130745)) (node (node (lf 7748434236364146507923) (lf 123158724870216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136901614280857) (lf 6241869907) (lf 3449251)) (node (lf 4228079639) (lf 11806208975238779502624) (lf 61029808365639) (lf 3375425)) (node (lf 1333091880732508196) (lf 13490512009) (lf 1957999) (lf 3228003))) (node (node (node (lf 40133852209157) (lf 123155503644696) (lf 40133852209157) (lf 40133852209157)) (lf 106114751783081) (lf 981902380739747986) (lf 68727731888189)) (node (node (lf 10268876933) (lf 131955757547606) (lf 10268876933) (lf 10268876933)) (lf 16845873339) (lf 12839492374438441861196) (lf 3375385)) (node (lf 12953329817) (lf 55530505183301) (lf 132506789404901) (lf 3342663)) (node (lf 8560081976655523119240) (lf 6241787981) (lf 1974385) (lf 3244397))) (node (node (node (lf 92919001391241) (lf 136350717116456) (lf 92919001391241) (lf 92919001391241)) (lf 3959857203) (lf 188022327492678) (lf 1153060609606779068)) (node (node (lf 5838659591) (lf 138554572243056) (lf 5838659591) (lf 5838659591)) (lf 106115557187765) (lf 193520556802128) (lf 3227943)) (node (lf 55528357404677) (lf 1026932878649892996) (lf 136905372803273) (lf 3293521)) (node (lf 4094009381) (lf 7449747535) (lf 8892402629997261095088) (lf 3359091)))) (node (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (lf 7449468943) (lf 62128917192781) (lf 1126035161941164210)) (node (node (lf 7674638256168252850316) (lf 2064508) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 101716973625493) (lf 15101239449) (lf 1157561459784024256)) (node (lf 12550627475) (lf 4362592303) (lf 1603340847750594628) (lf 3375413)) (node (lf 1324114368627269638) (lf 1646665) (lf 13429788191944442740780) (lf 3277149))) (node (node (node (lf 9597689991) (lf 125353990062096) (lf 9597689991) (lf 9597689991)) (lf 62126769446959) (lf 8855446076609906966728) (lf 2056315)) (node (node (lf 46732801122323) (lf 136352864600136) (lf 46732801122323) (lf 46732801122323)) (lf 136901614182553) (lf 14698569883) (lf 3547567)) (node (lf 1318945) (lf 106115557105825) (lf 1612349146651181094) (lf 3506497)) (node (lf 97318121824421) (lf 14027399305) (lf 7584211023) (lf 3391845))) (node (node (node (lf 40134926016521) (lf 136349643374616) (lf 40134926016521) (lf 40134926016521)) (lf 132504104607919) (lf 51132995510293) (lf 1711436586065559612)) (node (node (lf 117110136316053) (lf 126458870415456) (lf 117110136316053) (lf 117110136316053)) (lf 1548349) (lf 16980353243) (lf 3490073)) (node (lf 15101075617) (lf 55531042086981) (lf 136905372803303) (lf 3457353)) (node (lf 385069) (lf 7315628109) (lf 1657386792662171728) (lf 3211631))) (node (node (node (lf 7379454317793297612932) (lf 116560312827956) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12148170899) (lf 14430134471) (lf 210014909087806)) (node (lf 1253401) (lf 139100906021045) (lf 1585320401323032608) (lf 3408169)) (node (lf 99517413531813) (lf 56630151028807) (lf 9150666052579048063176) (lf 3391829)) (node (lf 11879686309) (lf 7449731087) (lf 1007715) (lf 3375481))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11da47dc38108ed 0x13ac33c48fd870e 0x240640287aa91ff 0xc3c15549038db6) (w 0xaaa482c0e10312 0x1a02483c0e10306 0x110c23c49098c82 0x196c30084609217)) (q (w 0x1ae440b8783121b 0x14943e087c30d6e 0x1a02487c58b06b2 0x15a41e049118c02) (w 0x245640a87be9227 0x179c29289178fd6 0x1b043c4847c9233 0x2476087891b8dae))) (q (q (w 0xa3a48fc3eb0119 0xabc1524921818a 0x1e22492c3051247 0x24a63ac89279042) (w 0x1ea4495c8151025 0x13ec497c65b125b 0x24ce2cb84d11263 0x24d602680550009)) (q (w 0x24de308861b0a99 0x1b5a49cc5b90cfd 0x24f623c893b924e 0x118a49fc60908f1) (w 0x37400649418886 0x208440f494381a2 0x1a044a3c811128b 0x1faa4a4c6410cbe)))) (q (q (q (w 0x3c423e494b9256 0x1a162ff8684929b 0x253e45782bf10cd 0x2546360881f0d05) (w 0x254e3458689114d 0x219a4aac60d0ce5 0x22ca4abc2b3055e 0x23324acc4a5095a)) (q (w 0x25664ac88bf0946 0x217c42884a110a5 0x12ac45b495b92b2 0x12a445f495d895a) (w 0x215a4afc95d11c6 0x257c42f8851094e 0x207c41087fe92bf 0x200c31749618c5a))) (q (q (w 0x25963d589638d6e 0x259e3c488210ef9 0x1ce2342c6850a79 0xaf44a74969902a) (w 0x25b6407876692d7 0x253c4b582b910ed 0x25ae41087a6929f 0x25c627e896f903e)) (q (w 0x182a4b9c96708c9 0x1a023fbc6c10fee 0x1cdc4bac6c1103e 0x1f3c3f8878e92ef) (w 0x25ee302852292f3 0x25f6360881f0cf9 0x1ea44bfc8150efd 0x228425188a29303))))) (q (q (q (q (w 0x261615c88649307 0x26264268987911a 0x11dc4b5c96b0f11 0x25464a887a69317) (w 0x1cfc4c6c7b10f5d 0x1c824c8c4fd131f 0xaec42f499392d2 0x253e4a78849109e)) (q (w 0x1e024cac6410cf9 0x1c9c1484997900a 0x19f24ccc7850d76 0x267623b899b8c02) (w 0x20a24cfc80d0e55 0x1ea427f49a18d76 0x1a024d1c77f0d6a 0x20543d449a592e2))) (q (q (w 0x1ad4400862e934f 0x229a4d4c4650efe 0xcea4d5c8a10952 0x128c44849ad8e72) (w 0x1cda4d8c88f135f 0x258c39d49b39042 0xce24dac33912c7 0x26de40f86c10e6e)) (q (w 0x7b24dcc6110549 0x9bc1a8426384c6 0x26f61f886789377 0x148a4dfc8210fd1) (w 0x168433d49c18bfe 0x271630b86749387 0x255c43d82b910c5 0x271e4b284fc92af)))) (q (q (q (w 0xf2438887a50ed9 0x9fc15249c983ca 0x324e6c0d51397 0xffc4ce49cf81aa) (w 0xc1c33b43fd87fa 0x267616f867687ff 0x1ac438949d1898a 0x2444232471383ca)) (q (w 0x1b0435a881f0efe 0x274e27e87a70f52 0x275639088151001 0x19da4ebc6070a45) (w 0xdec23b49d98626 0x277632681ec93b7 0x1a0a4c8c9910671 0xacc43249df8b72))) (q (q (w 0x7fc0f649e190f2 0x279640a872093c7 0x13b44f3c5a70cf5 0x1e143d8872693d3) (w 0x27b64cc846493d7 0x27be24b84ad11b1 0x27bc45f84991169 0x1f0c3f8878293df)) (q (w 0x27ce291846513e3 0x1a0a4d9c9b3103d 0x264c19d49b7936e 0x268e4d1846693eb) (w 0x21824fbc7b10f09 0xad431e49f9899e 0x27f613781dc93f7 0x27fe0ac8157114d)))))) (q (q (q (q (q (w 0x200a500c5890cf5 0x2002501c73b100a 0x20843e44a0592fe 0x28263238680940f) (w 0x130a505c6030d01 0x131433b4a0d8c96 0x284626f83d0941f 0x792509c60908c9)) (q (w 0x26fc40f47118e22 0x285634185e5137f 0x15a450bc1a503b5 0x18ac35c88069433) (w 0x13a44ec46b98fde 0x1a0430182909437 0x1b0435a881f0e42 0x17d250ec7370e72))) (q (q (w 0x287e2bd81dd0412 0x28862bd826f03b5 0x288e0ab830d06a1 0x28961cc83931169) (w 0x6a4513c1eb0505 0x205a514c2bb0562 0x3944e74a2b900a 0x9344fa8294939f)) (q (w 0x190432e4a2d82e2 0x28c62da85f6945f 0x2134519c2b710f1 0x28de39b8334946b) (w 0x231c34a858b1195 0x197c32e84cf1146 0x89c11083469473 0x25a64b488129477)))) (q (q (q (w 0x28f638088050e75 0xfa42d94a3f8676 0x290e1b5852e9483 0x11da522c64f0c3d) (w 0xa3a523c6c10f12 0x7ac3284a498c12 0x13ea526c1a91497 0x25b43ef4a4f8296)) (q (w 0xc844b6c5c90792 0x294e402878c94a3 0x295e23b8a55904a 0x52c52cc3230671) (w 0x2976402875c94b7 0x29861d78a5f8f56 0x17c4164a6389fa 0x299e3fe86a694cb))) (q (q (w 0x6a2534c0050e1a 0x8242d94a6b8356 0x772536c52b0a5e 0x29be2d982030412) (w 0x11c2538c8050e01 0x299c3b44a73898a 0x13da533c3c9000a 0x24b432f492f925e)) (q (w 0x197253bc4ff14eb 0x1ff43b44a799022 0x29f62ff852094f7 0x1d6a53fca470ef9) (w 0x14b2540c77f102a 0x193430f4a838b56 0x7b4543c281150b 0x14b41b88181001a))))) (q (q (q (q (w 0x7b21b8c5ab0a56 0x2842544c301062a 0x5c42914a1189da 0x2a364b786809517) (w 0x2a3e191814b1349 0x1aba4d2c3231349 0x17bc52046af8d62 0x14b40ee852f0406)) (q (w 0xa8a358c2b5030a 0x7b413e861f05ae 0x147a16bc1dd04ce 0x1efc2308a418c0a) (w 0x6a2548c6b50efe 0x263427b4a93808e 0x13ea54bc829152b 0x19f254cc6b50f52))) (q (q (w 0x13dc54dc65b0bb2 0x1adc3d38811104a 0x11dc3c4878d0d82 0x2a7e3d88790953b) (w 0x272a550c2990581 0x241c00689cb81a6 0x2a9631f86809547 0x5c40db4aa78632)) (q (w 0x197c19689089553 0x1e9c408882509f6 0x1e243c686c10d6e 0x133c320844308ee) (w 0x2ab611081a89557 0x187a557c6410cb5 0x16bc0f64ab18c96 0x19dc325864d07a2)))) (q (q (q (w 0x2ace5088a890cf6 0x14924d3c9a70e41 0x24b427f4ab582e2 0xcd255cc65b156f) (w 0x13ea55dc4fb131e 0xd64450498b9316 0x28441a4abd9152 0x1e9c27d813f029e)) (q (w 0x110c23b87890d82 0x226a55fc4cf114a 0xcd2560c8970b16 0x13fa4c9c28f1326) (w 0x29d427d4ac38842 0x25344b584fa94eb 0x17ec4654ac5828a 0x6a2563c4a1076a))) (q (q (w 0x2532564c2210386 0x2b363608acb8f12 0x108403083af0eb2 0x12844474acf86f6) (w 0x2b3c569c89115a3 0x17ec44d4acf90ca 0x2b1e563839d0806 0x11c0d48221159e)) (q (w 0x19742ec84fc95ab 0x207c40987af0cfa 0x1cfc36086b50d76 0x1ebe32087370e72) (w 0x269256bc5930cb9 0x3c448e49a58842 0x224a56dc14515b3 0x2b762a2854915aa))))))) (q (q (q (q (q (q (w 0x1c1456fc7b10ec1 0x93421081bb075e 0x19f42ed865c95c3 0x1b0435a881f1026) (w 0x13f419d87a70f52 0x223c17484210f5e 0x1ebe320815110f2 0x1ebc571c4a11121)) (q (w 0xaec0e18ac7111a 0x15240238add056a 0x1afc37047af8a8a 0x2b7640e81110dc3) (w 0x1ebc572c48b1121 0x1841d747af909a 0x2ba621384fc95cf 0x1514575c6210c79))) (q (q (w 0xe5444747af8f5e 0x110c1ac889315db 0x1182577c46308ce 0xad443c4af186b2) (w 0x265e4cb881695e7 0x16241a9865b08ce 0x118a57ac52d0a5e 0x205c3c2865f0c02)) (q (w 0x1c8c39386b70d76 0x206c4fb8aee95ef 0xba457a865f112e 0xaec0e0888d0c82) (w 0x31426785470c7a 0x18842a289fb10f2 0x2bbe577889695f3 0x2bee35486a70009)))) (q (q (q (w 0x182435b878108c5 0x2bdc32f828f102e 0x119c54083aa95fb 0x2c0636c811095ff) (w 0x2c0e0238aad0be9 0x1b043c484771125 0xdec30484630efa 0x11dc4694b05899e)) (q (w 0x16242c581670a66 0x205c393865b0522 0x1b0435b86bb0f12 0x118c3be87810f0a) (w 0x234a583c641099e 0x2c262c4858b0a56 0x59c0b88af511a5 0x1adc39182911617))) (q (q (w 0x110c584865b102e 0x2c1e32084cf160e 0x2c262218a7f08c5 0xd4c5818b0711ad) (w 0x1e1432d84670b12 0x1c9c35b86bb102e 0x2c1458582910e46 0x151c2a48545072a)) (q (w 0x133c320837b1612 0x196c09f8adc8e47 0x17d41608589069a 0xd2256ec2270442) (w 0x118a581c2270442 0x2c1e1488b058c12 0x6e2585c7210efe 0x8841a64b0d832a))))) (q (q (q (q (w 0x56c0d48b0f844e 0x16c03088a1106e 0x2c2c35a86ff161a 0x2bf417482df008e) (w 0x31439184cf0c82 0x2c2e3d7884d15f2 0x1624210853311d1 0x119c32d84ff06a6)) (q (w 0x1adc3bf88130f56 0x44436c86db0d6a 0x4fc267806115ba 0x22a40d48b03161e) (w 0x59c0b88af51172 0xb7c17487231616 0x15242a2804715fa 0xa1457c84cf0a8e))) (q (q (w 0x19043d7884d018a 0x2b7620885f28e47 0x1ebc57c872310c9 0x130405b4723909a) (w 0x63430f800d0ca2 0x21e40f58299053e 0x2c0e31e86530352 0x17d42fd83e50b69)) (q (w 0x2c360308ae09617 0x2c4643888a911d2 0x2c440f382211615 0x65444282b10352) (w 0x10842c58ab89627 0x8840a88b0b10ea 0x19040d4886703ce 0x2ae632988630562)))) (q (q (q (w 0x16242c585f51135 0x6ec30282350a3e 0x1dfc3df870508c2 0x1d6c3b086b50d76) (w 0xd6455c8061075a 0x133c32981951626 0x1624581852c9573 0x133c40986410cb6)) (q (w 0x2c5620885fa9627 0xd4c1f483ab0b66 0x79c110852d0a5e 0x11c1bd81a91606) (w 0x1ad43ad80610ca6 0x12c423f84831626 0xdec55c84f308b2 0x213457c8723073e))) (q (q (w 0x15142a485470f5e 0x2be44328621008e 0x188431e884d0f5e 0x2b1444044838a8a) (w 0x133c1bd887d072a 0x22e42c588bc9573 0x8845858ac09607 0x1ebc57c81a903ce)) (q (w 0x15243298047109a 0x54427d4b138a8a 0xe541db83b5157e 0x204c35a87a9111e) (w 0x8a41108b130cb6 0x190455c82b10352 0x18f4267804706f6 0x1ebc57c87230906)))))) (q (q (q (q (q (w 0x2c4e2a28621109a 0x204a58bc05b021d 0x2afc32d81511532 0xedc1da852b0b12) (w 0x13cc1bd84b10766 0x2bb432084cf08b2 0xac40d482290442 0x120c31e8b131572)) (q (w 0x18843d78af90e46 0x21342a38545008e 0xac1f08374876f 0x2912241c52d0bee) (w 0x168c0f683d108a6 0xac0c747238b4a 0x291603083ac8f5f 0x2a6643e83591109))) (q (q (w 0x2ae606282e915f9 0x17da55fc7130fcd 0x196c576c4110b12 0x1adc3d4881709fe) (w 0x133c3bf87810d6a 0x225c1ac888e95f3 0x2c6631d83b69627 0x219258dc3dd0cb5)) (q (w 0x223c0c283a70372 0x1bfc3d484ff10f2 0x59c32d88130d6a 0x654295852f0b12) (w 0x133c1ca85470a8a 0x190455c8b1306a6 0x2c760a884cf072a 0x2c7e434835910e1)))) (q (q (q (w 0x9f4590c0c510f1 0x1c8c57c81ed08ce 0x1c8e26785ef0b4a 0x14ac29681bf0905) (w 0x116431081a30e46 0x120e241852a8e47 0x88424185891261 0x151402387230352)) (q (w 0xe5432085470a92 0x54426784590732 0x13cc32983290d3a 0x24043804483963a) (w 0x1afc383470189fe 0x133c55c88788e0f 0x71416b47238c82 0x9fc00641c5837e))) (q (q (w 0x2406152890705af 0x1ad4409865f05be 0x104405c84ff0f52 0x71457c85f708ce) (w 0x54432081a3099e 0x223c03083aa838b 0x21943d586b70eba 0x8842fb841109fe)) (q (w 0x1c8c23f81c50352 0x1514023862106f6 0x133c1ca85470a92 0x194c194869d02a2) (w 0x7b20e2cb1d09e6 0x147c44b47238346 0x118435b86050f82 0x17bc32d8af9102e))))) (q (q (q (q (w 0x2c7424181c50b12 0xca40a8869d1632 0x21342a4854509e6 0x133c32083b70ca6) (w 0x162c34a8888838b 0x21d2241c88510f6 0x219c43886950b16 0x2c6618c867e95f3)) (q (w 0x4fc11a85db068e 0x1eac38284ff0376 0x1b0435b86bb103e 0xebc3ac875d0ec2) (w 0x162c45c80610842 0x22f235dc4cf0c82 0x1a7435d88e906b2 0xeba35dc65309e6))) (q (q (w 0x207e03087618842 0x226c210814509fd 0x1ea4446888f0d2a 0x162432d88130d6a) (w 0x2c7626786410a56 0x28a35fc6bf0e51 0xfac419886504da 0x53c024806107c2)) (q (w 0x268c57f8375027e 0x226c57a84210056 0x21e44478695018a 0xdec58e8353111a) (w 0x1ca626784590c82 0x2b0435b88170cb5 0x223457786950f02 0xd841ad88b895df)))) (q (q (q (w 0x29a653481e495eb 0x133c32080c515dd 0x1ad43ad83a895df 0x196c44488130842) (w 0x21ec2418a990d2a 0xdec3948aef10fa 0xe5432085470a8a 0xedc42681c5099e)) (q (w 0xfac04e88428907 0x1fc20884210846 0x4fc01584ff06ea 0x162451d852b0a5a) (w 0x205c32f865b05be 0x1fe11082290f56 0xaac152818d05ad 0xd0408880b905af))) (q (q (w 0xc1451d4341827e 0x18415880470682 0x1fc35b86db10ca 0x1a5426784590c82) (w 0x1fe02381a90562 0x841a0c3e906e9 0x1ac4296852f0e53 0x293430f4aef830a)) (q (w 0xdd422a827f079a 0x14ac296802b001a 0x88404e4a4d808e 0x1fc0d488350452) (w 0x10442118021004a 0xd4c1f483ab06ea 0x6ac22c804706f6 0x204c35a875b00c2)))))))) (q (q (q (q (q (q (q (w 0x190426785890cb6 0xeae34a888c80ff 0x7ac32883cd14da 0x9fc30f86530352) (w 0x14bc0c6800d08aa 0x1fc4334b1d8c42 0x79c2d986951142 0x2bbc58e83e90352)) (q (w 0x21342a38545008e 0xedc329839508b2 0x293203fc483038a 0x120c03f852d030a) (w 0x11642a385450c42 0x13fa03fc653072a 0x1c040da4a4d94be 0x2b84421824b0846))) (q (q (w 0x2222380c15100c2 0x2bbe030887b15c2 0x2c763018af7051d 0x2ae655c82e9018a) (w 0x792591c4210751 0x265c231470d8e1a 0x180432d4b258cb6 0x2ca62ff851e964f)) (q (w 0x29143b0835911d1 0x196c57c8b0300c2 0x1ad435b875b102e 0x1e06267877f0f02) (w 0x28e432d82df0d75 0x1d843ad86b51026 0x1164030835911d2 0x1a741588641099e)))) (q (q (q (w 0x44235dc4f30ca6 0xc140d48a3b027e 0x2be63b483c89473 0x178435385bf0d52) (w 0x148451c81b3126a 0x1adc36c87eb0f82 0x196c40988170d6a 0x22e445e8b0306be)) (q (w 0x1a7415881950d76 0x181423384f30ca6 0x1e042318447088a 0x119c58f84cf0c82) (w 0x1aee32084cf0f02 0x7b23c0c3051545 0x1e0435d493585ee 0x120c1d5869d0562))) (q (q (w 0x11c279837b038a 0xedc3298395109a 0x243c44b46bb80fe 0xaac0b3889b111e) (w 0x13cc34e82b1060a 0x7b23c0c4cf0ca6 0x2404187c30f05fa 0x1e0251cc1a3056a)) (q (w 0xe540e284830756 0x1aec05c807f076e 0x7164b4866480ff 0x1184241c6010cbd) (w 0x1aee35a877f1026 0x1eb43c0c7f10fdd 0x2c7e27f85e70fdf 0x2cae27f8a5f0751))))) (q (q (q (q (w 0xaa2596c3590751 0x2cc64ec8b2f8c2e 0x340f68455150d 0x1b62543c1870302) (w 0x63a599c721102a 0x19ec14e8b35840a 0x14ac015837507ce 0x2a860e08aa0966f)) (q (w 0x13141f1809d0e01 0x1d6a1f1c67b0bea 0x2ce62928701922a 0x23a41ac8b3b948a) (w 0x8c1f185890b4e 0x2c340b38193003e 0x2cf62d58b3687c7 0x21d412884271231))) (q (q (w 0xd6404e83e3105e 0x2c441148221003e 0xfc41f281ed0326 0x16242d785a70cda) (w 0x19341948167032a 0xa74102819087c7 0x2cfe508867b1233 0x192c1e88b3d07c6)) (q (w 0xdec1948aa10c3e 0xf8e31e81c108b2 0xac40c881e70351 0x2cdc59f41918382) (w 0x219a59bc1c108b2 0x6444548abd1676 0x28a20c8c1c102ce 0xa64550818f0012)))) (q (q (q (w 0x16ac1e8864b0c3e 0x2cdc2c482090322 0x704023837b07c6 0x188423f888f0c7a) (w 0xe542a385490a8a 0x2aa20c8c84d0732 0x1c1c0dc4299849a 0x1d8e52283e38ec6)) (q (w 0x22b403083e30ec1 0xa421f1c8a110ce 0x1ad4390877f1426 0x31408886d91453) (w 0xea2577c06115de 0x2c3444d4b3795be 0xdec0b383e3111e 0x2cec4d288749677))) (q (q (w 0x188430f863f111e 0xf8c0a88aa10a8e 0x64434586870382 0xdec0ca839502ce) (w 0x284433c49a5909a 0xac29589191677 0x269430a8455001a 0xe642a38545008e)) (q (w 0x245437f49198382 0x1841ac81b90a4a 0x269645e887511d2 0x10841ac8b391659) (w 0x16ac4d2888f1622 0x199c30f845307a2 0x70455089190b12 0x151c0ca862106f6)))))) (q (q (q (q (q (w 0x59c4268399072a 0x24660c886870d16 0x21924d2c3530a55 0xdec1f18aa1961a) (w 0x1a1c3458167032a 0x21341ca8191111e 0x2ce610282a487c7 0x18458883590ec5)) (q (w 0x6a4513861e8ec7 0xac295818d0cce 0x2692513c6210012 0x1d8c0c78aef0412) (w 0x34c1524aef82ce 0x2bbc13f861f0cd2 0x5443b18a27001a 0xf8c45e88ad10ea))) (q (q (w 0x151c023819506f6 0x1a2c0b38395109a 0x246423f81910d0e 0x7b21f1c5450c42) (w 0x1d8e0bf827f150a 0x148c3028b2108c9 0x1d6c35a877f0f7e 0x10845898897165a)) (q (w 0x2a1c3b187bf911e 0x18841bd800d1136 0x59c1ca8547008e 0x1efc44d47638346) (w 0xf8c3b18183030e 0x59c0c8868708fe 0x646426839506f6 0x2aca1f1c0c50521)))) (q (q (q (w 0xe640d1889b0d0e 0x1a2c15d863c8ec7 0x2466343889a8f7f 0x289e15186690c3d) (w 0x9f4006890503d9 0x24160238a2704fe 0x1b743afc7f10ebd 0x2ce0598282944f)) (q (w 0x9945448089041d 0x187c1698b3a841f 0x83e10781ed0c9a 0x2c4c210832313a5) (w 0x1c401680b9111e 0x16c400683f107d2 0xb62eb81e90502 0x2cc2d784c307a1))) (q (q (w 0x199c30f802d03da 0x68c2a3820f0cde 0xb6c0f6402d808e 0x199c2d684c30c3e) (w 0xdc429683d10cde 0x83c0168832841f 0x24140238145111a 0xb62a285470346)) (q (w 0x2cb4132ca270221 0x21e444b805d018a 0xb4213820f111e 0x120423f8905028a) (w 0xe542a3804706f6 0x15143df81a30732 0x2a04232402d8c42 0x10842138836841f))))) (q (q (q (q (w 0x64431d802c86e3 0x68c559884d0ec6 0x21c098402d8732 0xdec550888c8323) (w 0x1d8e016884d032a 0x1eac482c14509f9 0x1843b0875d0d6e 0x1d824e9c42110c6)) (q (w 0x2194132c06104ca 0xc345874a81818a 0x6a44e98a81027e 0x1d8c345863d0562) (w 0x1514023862106f6 0x13fa3b1c02d109a 0x16b429649d39206 0x14bc1a984649503))) (q (q (w 0xe543b1888e950b 0x188448c863c8ec7 0x2cc50884c29233 0x11c0d481eb0562) (w 0x284433b44c38c96 0x187c26182c1052e 0x17d42d383d10c96 0x1884240863b1136)) (q (w 0x6a411083990a92 0xb43b18919008e 0xb623f85450a8e 0x118223fc97f0db1) (w 0x1a8400244c3899a 0xad455147638d46 0x1fc016889e9233 0x1ad43bf8462805b)))) (q (q (q (w 0x2a1e51d81a880ff 0x1b74381c7f10e05 0x2a8e078810a9543 0x26863c889a10cf9) (w 0x13f4301847707ee 0xd941e4817107c6 0x1a8c35487450ed2 0x3b400286a10d4e)) (q (w 0x42c232804d00aa 0x1c7c3be87a70222 0x54406284430dae 0x11da577c4c7099a) (w 0x3145844b118886 0x2aac43d4b21899e 0x2cf635f83e29677 0x2cfe231847f0215))) (q (q (w 0x1724177899f0fb9 0xb1c10e83f70bb2 0x196c484867d03f6 0x204441284f70cbe) (w 0x1e3436086b70f4e 0x190455584770f12 0x110c267853506f6 0x227c449837b1642)) (q (w 0x118235bc84d005a 0x43a4cfc52b06a6 0x1a2c4464b21828a 0x224a5a1c6b71683) (w 0x2d16062837b1612 0x2bbc03384190791 0x1a8c35486c30ed2 0xe9c00286a10d4e))))))) (q (q (q (q (q (q (w 0x13f407680f30026 0x1e9c085811108ca 0x1e2436086d70efa 0x5441bd844308ee) (w 0x2d1426384cd018a 0x1a8640286da80cf 0x1a9e08586a38e76 0x2962033c0671125)) (q (w 0x1cdc44d8865049a 0x5444a687890d82 0xdec18989190d53 0x2d0c0338879008e) (w 0x213401686b70d0e 0x1aa2033c02d1126 0x224c2fd8ab30346 0x1514023837b1592))) (q (q (w 0xe4c1da863d0a92 0x188435b80670962 0x13cc22c802d0a8a 0x4fc55143b5909a) (w 0x3141868b0f0d53 0x1efc15881a910f2 0x1e2436086d7111a 0x151431e88931622)) (q (w 0xed41bd8621008e 0x213401686b700ce 0x122c56a88a4805b 0x12841ce40679146) (w 0x235a35bc8c3076b 0x28942fd886d161a 0x1b6e1bd84030732 0x65436d8ae50d6d)))) (q (q (q (w 0x15140168549008e 0x11cc56a46b7909a 0x68c03386b70ed3 0xb442685490442) (w 0xc7455f46b78a8a 0x19f4340821d0b92 0x44459982909233 0x30402b8110944b)) (q (w 0x2b5635b8a9294b3 0x1e9a577c473158d 0x2cce21084fd159a 0xdec4468151111e) (w 0x2b540e18aef15c6 0xb44268549008e 0x70e2a286210c7a 0x2b561ca84a11185))) (q (q (w 0x13cc25883991565 0xb40e18ad50d6e 0x2ace24588928d6f 0x224a0e1c1c30d6e) (w 0x22442458ac7159e 0x18f40e187bf1592 0x15242a280470c42 0x22420e1c02d109a)) (q (w 0x2c3445a46b7805a 0x1efe45288d710da 0x224c4478b331135 0x22340a88ac786f6) (w 0x1a2c426848b0942 0x70e35b81c30d0e 0x28e602389cf1471 0xe741e781c30ca1))))) (q (q (q (q (w 0xdcc2974acf808e 0x1a743b487be86e7 0x341b985b50bee 0xa74567861f08a2) (w 0x18841bd82b1052e 0x151c2a48545032a 0x70c51c802d109a 0x8840f581e709e6)) (q (w 0x12841ce84030796 0xc1434e4297808e 0xdcc2dac5b50bee 0x13cc153827f001a) (w 0xe7420183cb139e 0x6342da47bf8c7a 0xf2c30f8451001a 0xa6c31e839d0806))) (q (q (w 0x88425082970f7e 0x151c0e184f303ce 0x188402385450a92 0xf3c0f581c30ca2) (w 0x122c02384a1073a 0x19c3b486da852f 0x15242a281950c76 0x2134023839d005a)) (q (w 0xa6e015800c80cf 0x3434e818d1461 0x18f415282ab04fe 0x15242a2862100ce) (w 0x13cc0e18a39139e 0xf2c14b822103ce 0x1284245839d0806 0xdec5624067808e)))) (q (q (q (w 0xac23884c51126 0xaac30e827f001a 0x122c03382b1054a 0x11c4e7884d052e) (w 0xa5e030810e80cf 0x11c51c80670351 0x442016c02d1122 0x8d457640678182)) (q (w 0x204419d84fd0cba 0x6e2228c7370f4e 0x122c35b45b582e2 0x223c1a98b228db7) (w 0xdec1e5839314da 0x11c1da87590bae 0x1adc0e185470a8a 0x224c1bd8aca8ed3))) (q (q (w 0x273e02383b48f7f 0x20cc11a80490141 0x4fc0a785e7075e 0xe4c4478ac70842) (w 0x2b044e7840d0806 0x1b043ac87e90ed2 0x227c35b85d70f7e 0x1b6c1bd884d0386)) (q (w 0xba456684508d6f 0x226c34a888d02a2 0x227c32088930d6e 0x15242a2837b0db6) (w 0x27a228c1c3109a 0x180c32f46b78112 0x1ad43908813051e 0x1b064b584fc8d6b)))))) (q (q (q (q (q (w 0xc8c19a46db88fa 0x1da603085b48e43 0x1efe26484491315 0xb6016845110f1) (w 0x70c01683b7113d 0x70e24583b4805b 0xa3a1dac6410cc1 0x22c21f43b78c06)) (q (w 0xb2228c09b0142 0x55405046619466 0x2c4421086c09027 0x273e448888f1136) (w 0x1492519c7591659 0x2b8251cc7b10f8a 0x235c452883b00be 0x14aa436c86d13de))) (q (q (w 0x208437e48d78f5e 0x2b1624c802c93df 0x273e1bd814b139d 0x224a563c0770141) (w 0x18f434384a5139e 0xb42a28621057e 0x204c41949cf958a 0x223c570804900be)) (q (w 0x1034201837b1136 0x2b2e34385fa9027 0x6a443282211026 0x15242a28195139e) (w 0x2b141ce8403005a 0xaf44464813808e 0x18844098b410c7a 0xb4256802d0a8a)))) (q (q (q (w 0x27c42314813913e 0x162c32d49cf8a42 0x2afe55f85c8959b 0x176417283f7043a) (w 0x13dc33e890903f6 0x1e9c412865b0cbe 0x1e3441088051022 0x133c3208b110f12)) (q (w 0xb7416d861e8f1b 0x224c3c6889085bb 0xb41bd8535094a 0xbb432e4acf9026) (w 0x12645674ad58b26 0x25ac27b4acf805a 0xb5616a831695c3 0x2b3218bcacf0cc1))) (q (q (w 0xdec55546619036 0xb4252887f1026 0x2bb65678ac51102 0x1a5444486411539) (w 0x133c2218aed10f6 0x204c1bd888110fe 0xb42528ac5159e 0x14ac5438abc9103)) (q (w 0xb7c2c483531202 0x1df432f865b08c2 0x1e2409f88211022 0x110c32084771316) (w 0x12b4023894306f6 0xc0c49a4901899e 0x151c4808892926b 0xb42a28881062e))))) (q (q (q (q (w 0x12944488813158a 0x12944484317805a 0x224a440c02d0a8f 0xc5c440837b1556) (w 0x2b1a18bc813158a 0xc240f6488184e2 0xafc31e430985f2 0x151402386210352)) (q (w 0x1782480c317005a 0x8ec4a1c67d137e 0x1e3459d4a878b82 0x45c08c80a110da) (w 0x126431382b7057a 0xe7420185fb0c7a 0x188429a8499095a 0x151c114819506f6))) (q (q (w 0x240411081a3008e 0x15142a4802d062e 0x265c230402d9026 0x4661ac81178cca) (w 0xcea114c707036d 0x20843de43178d4e 0x152619186808a8b 0xa44353c6070a41)) (q (w 0x204e4cb865e8f1b 0x1840dd8aa10221 0xe641c984b090db 0x2a7603081ba9203) (w 0x14f255ec38108f9 0x2b1e23d8ac58c0a 0x2b3e33a85270545 0x19d430b81ff0545)))) (q (q (q (w 0x204c2314aed8406 0x2bbe2dc867c9027 0x18f2586c8051049 0x18842af8b238d26) (w 0x156428985509667 0x28ac3e04b3b8c42 0x2d162ff865a9687 0x27bc3c44b478a3e)) (q (w 0x242c4b384629693 0x18402d88369697 0x150c3d887d0969b 0xd4c29847918f22) (w 0x9f40c982a2969f 0x57c1a841e983d2 0xebc513810896a3 0x2d4e40a87ca944f))) (q (q (w 0x174a5aac1670555 0x17144e44b578816 0x18142a04b598b86 0x2d7649483ac96b7) (w 0x17925afc8050fd9 0x245c2f04b618fd2 0x2d962dc853c96c7 0x11da5b3c5b90bc1)) (q (w 0x14f23c8c5b90f22 0x20143e04b698bfe 0x2dae4f8851e8f83 0x1f325b6c5890ce9) (w 0x1fc43e74b0d961a 0x1dfe5a9877e8f9f 0x19723e4c9ef0f91 0xdec2aa49ef8b16))))))))) (q (q (q (q (q (q (q (q (w 0x1e1651c878496a7 0x198e2928b430cc5 0xaaa3e1c7f10f85 0x1142aa47f181b2) (w 0x1d765af875c808b 0x19dc51cc6170549 0x118423284c50172 0x185c5b6852496bf)) (q (w 0x2db615582a502ce 0x18a432f8a2b1005 0x1ffa515c6411007 0x18a423e8b6f924e) (w 0x2dbc23c4b718702 0x2dd62218b738c52 0x24225bbc4e90ced 0xd4c2914b7992c2))) (q (q (w 0x7400f82aa96f7 0x2df62db854a803b 0x118a5bfc0b916a9 0x110c502c629140a) (w 0x2e0e2d086749703 0x2e1646585b91191 0x11ec29185450f11 0x1516287838106b2)) (q (w 0x278a3c4c6911435 0x10c2a849e38446 0xaac13e89e2970f 0x18a25c4c351054a) (w 0x252c2f34b6f96de 0x186c151494b8cb6 0x2e361a983b09717 0xa9a5c7c4250761)))) (q (q (q (w 0x1abc0024b918c36 0x2e4e320894a8d5f 0x144c2ab86250aa1 0x2e5e02f83b0972b) (w 0x25225ccc31916f1 0x143c29f49498646 0x2ce659c82a69737 0x2d525cec20f0759)) (q (w 0x1d0c3a04b5585be 0x2e7e21285e68e83 0x15025d0c0230261 0x19e25d1c3810a1e) (w 0x11e25d2c5890c7e 0x2956320854914aa 0x7b23e6c8050f99 0x152a17dc30b05f6))) (q (q (w 0x110c5a54ba78a26 0x1ba63a186e89697 0x15223c2c78508c1 0xc8c4da4ba98c82) (w 0xf2453d87469757 0x184c2984a7b86ca 0x2e241a54bad8ce6 0xd644764b89860e)) (q (w 0x81c0c94baf9182 0x9448f4bb18046 0x2ce16d80b2923f 0x286216dc0d91249) (w 0x3c455e492580de 0x2af61888aec9433 0x1250fc267143d 0x1a9400246ad8d5a))))) (q (q (q (q (w 0x1635580048d4b 0x6a355c6b30035 0x1c240f2401b8d7a 0x1af638581e48d67) (w 0x7f20f2c70f03c9 0x1c6c13d41fd8e2a 0x9ee38e827a8e13 0xf22385c7650791)) (q (w 0x1dac1e4470f8ece 0x1c6e3b683c88e2b 0x10021e4c76f0791 0x1dec22644018ee2) (w 0x11363bc844c8e3b 0x12ea3b2c7950975 0x1edc28844bb8f2e 0x1dae3dd85108ecf))) (q (q (w 0x14423b6c7b90a21 0x1fe430545118f6a 0x182e3fd860a8edf 0x1002373c8210dcd) (w 0x20843b244019042 0x12ee40a84ba8ecb 0x182a3b7c8150edd 0x1ec436f460b900a)) (q (w 0x1b463a186d08dbf 0x7f200dc7430035 0x203437941fd8e86 0x1d0e406874e8de7) (w 0x1aca3a7c80d0fb9 0x203438546b3901a 0x1136406844c8e17 0x1b22288c80d0a21)))) (q (q (q (w 0x203c3cd46c9901e 0x1de640787d48ee3 0x1af2352c80f0d49 0x203c38746bd901e) (w 0x1bb63fe86ec8e1f 0x1d1a37bc7fd0ded 0x1ff43a947478ffa 0x1c263fe87088ea7)) (q (w 0x1d223b3c7fd0ecd 0x1f8c36547498fc6 0x1c663f187188d97 0x792002c7e30009) (w 0x1f8c38a41e58fc6 0x1b363d286cc8e2b 0x1d523a5c7a50e95 0x1e943bb47558f4a))) (q (q (w 0x1dee3d287a08eef 0x1c6a356c7a50d59 0x1cd4378471b8f4a 0x1b9639a86e48de3) (w 0x1cca37dc7350df5 0x1cd436747338e6a 0x1ac62b986b08d9f 0xcea39ac1710f19)) (q (w 0x275c146478d92c6 0x9dc534479582e2 0xa3c0b7879784f2 0x24543ca479b852a) (w 0x1a9c146479593ca 0x205c35f87c10d4f 0x5c42c5865d103a 0x16c410586768f43)))))) (q (q (q (q (q (w 0x18ac4ea828e8f4b 0x61413f82a68f63 0x18b450183348f6b 0x2e7a3dcc3230f6f) (w 0x2bea3ddc2510b16 0x11e423e844b0706 0x22242dc88868fab 0x1e963d286728fbb)) (q (w 0x17fc39287c30a41 0x162c0b887a1051a 0x1fe626284fa8fc7 0x1f8a3fdc35308e1) (w 0x26a3d0c7a10c06 0xa8a04dc223045a 0x7a60f4827d004e 0xd2c55e822303da))) (q (q (w 0xd8a3f1cb8906a2 0x147c38581730e8a 0x108420b87fd8a42 0x17fc32184cf09a2) (w 0x1e044f786650bce 0x1ce439e89151256 0x1cf6126858b0676 0xaac402cbb10261)) (q (w 0x1482407c0e3101b 0x205648a892b168a 0x2086223844514cd 0x119a4b1c4210761) (w 0x2756088847f88fe 0x6f2501ca4d0761 0x59c2914a4d8e0e 0x118405c86050556)))) (q (q (q (w 0x8242d84aed88ce 0x25fc48a8aec968b 0x2d161f68b4495db 0x184433a86770546) (w 0x284c1474b9f8c1a 0x2772509c9e512fe 0x277633d86770406 0x29a257ecb1d15f9)) (q (w 0x1f8a58ec1990336 0x8240c947e3860e 0x185c15182a5004e 0xa925d9c67b0cee) (w 0x7b20f4c27d03d2 0xd1a134c26904ba 0x107c1e44bb58632 0x191c33e4bb7882e))) (q (q (w 0x16c430b86789773 0x2ec4044808b0552 0x2ee45db4bbb8262 0x19243894bbd8bba) (w 0x28242ee8bb70cfe 0x1acc39582f4977f 0x2f06134883285eb 0x5b402a808103f9)) (q (w 0x1c4c08882f10b1e 0x2edc05c87330d9e 0x13ec26284c71776 0x6ac1428327064a) (w 0x202c37086530bae 0x263427e841f084e 0x20cc19488971012 0x20244c684fd084e))))) (q (q (q (q (w 0x1b3e0ad883285e3 0x263427e842705e2 0x51444e86331012 0x1f642cf42f19122) (w 0x2edc27e4bc38e36 0x2f1e4b784fa978b 0x1aba5e4c4c71412 0x30c05e8bcb81de)) (q (w 0x1b845e6c111021e 0x2f4075810a979f 0x15402686af17a3 0x1b844c68bc5179e) (w 0x18cc40588091792 0x22441788145113a 0x2f4e381880685e3 0x13ea5eac4c708c1))) (q (q (w 0x67c0db4bd7898e 0x1dbc2dc851b17b3 0x162431f85e1150e 0x13141b2867b0cee) (w 0x42c23184650156 0x1344108afb017a 0x1bec5e7874700aa 0x1c1c3708bc515f2)) (q (w 0x107c20b842112fe 0x1314500451b97ae 0x2f7627f85e717b7 0x25fc4a2891108c5) (w 0x2f7e27d87a90f4e 0x1540268bd115f5 0x2f5c57c8bb7179e 0x2f3e20f84170dc2)))) (q (q (q (w 0x2f74400851b1015 0x20244c688070f02 0x13cc34f81450c66 0x146e17888910bae) (w 0x19da319c0490379 0x2f5c5e24bdd8c9a 0x1fe4552867697c3 0x1cfc4a2898d02a2)) (q (w 0x1a7c19183390e6e 0x22bc0a885d709e6 0x247a178c2f10a36 0x4c42388bbb041a) (w 0x185c27580e30cf2 0x4fc2eb81ab0a37 0x2ec4154491f889e 0x2a9627580e30262))) (q (q (w 0x247e09f81ab123e 0x20ec27580e31775 0x4fc0a7891f1777 0x2a9248fc5d70356) (w 0x1436a451b8a36 0x14840b98362954b 0x113c28d4be38a3e 0xbc40d585d70a37)) (q (w 0x1c2c3cc84d897cb 0x2fa64c684fc97cf 0x1b3c5f24beb9012 0x247c3188beb084e) (w 0xac1bb491f85e2 0x185c24483e90552 0x38c33b867b08e2 0x13cc34f844f09d6))))))) (q (q (q (q (q (q (w 0x224c48f82f10bae 0x247e3ae83b085e3 0x2d92178c2f11139 0x14742f34b658a1e) (w 0x18421083b1037a 0xbc618982f097cb 0x177c5d2cba50cf9 0x1841ac83b097d7)) (q (w 0x19243898be097db 0x2f8627e85dd0cfa 0x2f825f7c41f09fd 0x1ffc4a282450476) (w 0x2f863188809131a 0x2fc632483250d01 0x2fce02680ef021d 0x5144488be105e1))) (q (q (w 0x4fc28d8bba97c3 0xbc412785d70356 0xb3c389451b97c2 0x17745de8bbf0cfa) (w 0x2e453942cf89fa 0xec408884ff06a6 0x177a539c0610842 0x8ec1674bbb8b72)) (q (w 0x26343ff8945048a 0xbc428d86311012 0x2aba167c89d0626 0x224444f8ac1099e) (w 0x146e2c5851e85e3 0x18c4400892b05e1 0x19044f742f18bae 0x2efe39582ee977b)))) (q (q (q (w 0x2fd61648be18d66 0x190c1648713176d 0x2fde332865b09fe 0x2fe62c584cf1029) (w 0x2efa178c2cf05e1 0x107c32182c90e16 0x179c332865b082e 0x24ac5fc858b02da)) (q (w 0x2f3c27e42c9899e 0x18c44058809131a 0x190c3fe4bbf828a 0xb1c5bc47fd8bfe) (w 0xce410e8bf6979f 0x162c164816d0bc2 0x2fe6267892b17f2 0x2fd63328bf50cb5))) (q (q (w 0x14940d983b1111d 0x38c238848906a6 0xd325fdc58b089e 0x941bb4bfd8632) (w 0x4c42388bff87d6 0xb144074c0181c6 0x131427a8bfa901f 0x2b7c495828517ea)) (q (w 0x91411d824d1012 0x200448a889f0b16 0x2f3c4f74bfb8c62 0x11645db87fd0e26) (w 0x105c2c582450476 0x2fdc26484d1138e 0x8ec122889f0b16 0x29cc400892b122a))))) (q (q (q (q (w 0x1b8456f844f17f6 0x18c4404898d1016 0x29cc24488b897ef 0x202c3708bf7028a) (w 0x18c4404898d15be 0x29ce178844f059e 0x6f4292805506c5 0x2f3e5e7871297ef)) (q (w 0x78c10e833905dd 0x1d145fb816d179e 0x13d45e2870b0e66 0x1ff44f7865b0992) (w 0x179c2f08417083e 0x24543a0858b17ca 0x263456f88011256 0x1e0440587071012))) (q (q (w 0xce2177c631100e 0x191432f47fd863e 0x227c1778896979f 0xb3c178845914e6) (w 0x24405042f1850a 0x7b400683b9077a 0x9f413f8c0108e2 0x21c04482a90c3a)) (q (w 0xc140ad81311762 0x131426788c301c6 0x91441d88a517ea 0x8d4127824d0476) (w 0x234c2c581ab050a 0x2fe40a882c88123 0x234c46d809105de 0x24ac4c6878105e2)))) (q (q (q (w 0x200440488070e82 0xb3c14286311016 0x263427d4091913a 0xb3e4958aae8593) (w 0x19fa177c58b155d 0x1a0a178c215042e 0xaaa41dc215042e 0xe40dc48d3858a)) (q (w 0x1c1c370804d021e 0x2f960a284fa94e7 0x2fd63188809131a 0x2fe638587d30b39) (w 0x20225fdc1f507b2 0x2fe2164c6310592 0x172433e4c0383ea 0x9543598716980b))) (q (q (w 0x302600b8524980f 0x10ac605c70b0ee5 0x303e0fa859c981b 0xd8c608c6af0e99) (w 0x5c0884c13802e 0xb2c384870c982b 0x30662e4867e982f 0x199260dc50f0edd)) (q (w 0xd7c5484c1d83e6 0xb8c5e74c1f8b2e 0x165c1ea8b469843 0x2a9655280cc968f) (w 0x2e6a611c03b0a81 0x442612c2170426 0x201a613c0550186 0x18bc2908c298f86)))))) (q (q (q (q (q (w 0xd7c4104c2b8a1e 0x3052616c46308ce 0xe46114c1580aa 0x30be370880a9847) (w 0xd8a618c62f021e 0xf64607436387aa 0x1d341b185251867 0x30d657d86af0fae)) (q (w 0x302261bc50f0a3d 0x3ac3524c0982e6 0x226a61ccbf3021e 0x227c61dc88d0d1e) (w 0xf6c1ef8524987b 0x1e7c05e84d8987f 0x310657c871515f6 0x116c25b80a70899))) (q (q (w 0x310e0488c3c814f 0x2f8e5f1845f0a3d 0x1a0418c86cf0699 0x223418386770c7e) (w 0x25142628235113e 0x2cc2622c6310ffe 0x227c4468c47860e 0x312602d81110172)) (q (w 0x3024292845f1869 0x282419286b2986b 0x30d46198bfb0fa6 0x1314624816714e6) (w 0x29420c84230486 0x1b8402d810f0222 0x24441d84fd188a 0x200448a880b17ea)))) (q (q (q (w 0x20244c687ff128a 0x2fee0a28c430c62 0x3062601c3df1805 0x2724387831d0fbe) (w 0x30fc2908c2b0bfe 0x1ffc4a28801122a 0x1c4c3ed47df8c62 0x332607cc0f1833)) (q (w 0x17fc33e4c33898e 0x272420983f717c6 0x1c4c36a874d1866 0xcd418e8c0f03ca) (w 0x2e405288d305be 0x6cc0b9810f0222 0x6ac14280ff02ce 0x245440586e10e82))) (q (q (w 0x90411b83291002 0x20244c684fd07ae 0x18c43ff894502a2 0x300c18e8a0883cb) (w 0x17fc48c4be3981e 0x24545f185211856 0x18c43ff89451002 0x17fc607852097c7)) (q (w 0xfdc341867d063a 0x2514400891517c6 0x7941eb86310ffe 0x26345fa809109fa) (w 0x8dc0a886311012 0x1a020f2cbfb0482 0xaaa5f1c31d0c92 0xf7c28f4bfb860a))))) (q (q (q (q (w 0x30d661786309867 0x308a1cac3950a95 0x113c2384c438a1e 0x31262c48672988b) (w 0x113405380ad0219 0xb1c32e85190ede 0x2de438b8c070596 0x1324267814f04aa)) (q (w 0x2004495880b0dc2 0x1ffc4a2864105e2 0x3012053c1f10c62 0x21412a80990832) (w 0x1b543a786cb0e32 0x33401b8c430da6 0x43c08880a5154a 0x7c40d98173014e))) (q (q (w 0x1b4437084d1099e 0x19041788a071016 0x21631887ff128a 0x1bd435e832516f1) (w 0x148c0fa850f033e 0x2945528c151812 0x1b840dc810f0222 0xbc440089150e0e)) (q (w 0x29cc3ff89450c82 0x19f204cc6311016 0x1972053c4fd07ee 0x262056c59903e6) (w 0x1c2c38b825500b6 0xa140428145014e 0x263426484d1099e 0x1ffc4a282f11012)))) (q (q (q (w 0x20044958641015a 0x1c2c36940858c62 0x43c08880a5019a 0xcd204cc1b302e6) (w 0x272432c80cd863a 0x54405380990fbe 0x13442678285010a 0x202c37087410992)) (q (w 0x25141788809131a 0x24ac32080ad0ffe 0x1fda042c6311002 0x197204cc6550a32) (w 0x29455241b39652 0x106628787f684ab 0x2244226c489111d 0x33617180cc8a33))) (q (q (w 0x2b2365c4230761 0x792368c59914fa 0x225c0488bf5010a 0x79600a81b8810b) (w 0x272236ac1f51839 0x26343ff8945014e 0xcec19c82c71012 0xc84318880b0e82)) (q (w 0x18c440587410672 0x202c3a0833b05d6 0x134426486570c62 0x18c440587410676) (w 0x67c37d874c8caf 0x1540de471997ee 0x18438c474f82e6 0x6dc0de8c3f1856)))))))) (q (q (q (q (q (q (q (w 0x2fcc17a816d03f6 0xb1c40089150dc2 0x1c1c3a0833b0672 0x1ff238cc6311016) (w 0x1f7e318880b0e82 0x195e14286570e32 0x67c37a80a70e1d 0x30ac29085ff14e6)) (q (w 0xbd40b681fb036e 0x1ffc4a28801122a 0x1c1c1638809131a 0x133426786311016) (w 0xce41908285098e 0x18c440587410676 0x95232bc0850cae 0x6ec08781110072))) (q (q (w 0x1c6403085188e33 0x202c37087070e9e 0x42a28cc2850c62 0x30d408547198dbe) (w 0x18c45e981bc94e7 0x6f25e9c16714fb 0x20225fbc1111542 0x21428c4c0595be)) (q (w 0xd3411681ec8a33 0x9cc32685a90142 0x1b3c4ec867b0876 0x30f444f888f1066) (w 0x18402d83051136 0x2cc444f4c158092 0x2e45e98305187a 0x30d42628c150222)))) (q (q (q (w 0x195c0428091111a 0x11c2042c519099e 0x212048c44f01c6 0x20144694085828a) (w 0x14660b38524889f 0x20ca042c0850591 0x172232bc89b04e6 0x51404247e18fc2)) (q (w 0x2016324867e810b 0x2f5c5f98bd114cd 0x1f642cd4bd3984e 0x1d4c57c4c158e36) (w 0x21444b4c1d871e 0x2fcc5e88a68810b 0x1b840668c35984e 0x312e12082370e82))) (q (q (w 0x133c62587b309f5 0x31361758a689897 0x309c5f98bd1063e 0x1b8419c833b019a) (w 0x133c27d87b30e82 0x8dc1208710989f 0x2274042889298a3 0x13f452f83b0810b)) (q (w 0x314e3a080cc94bf 0x13fa62ac7410669 0x66c2a04a6194c2 0x25de4bb833498af) (w 0x118262ccbe31391 0x1a8c0884c5b888a 0x317632686788d47 0x148262fc64b07a1))))) (q (q (q (q (w 0x2bb43d44c6183ea 0x31962db867c98c7 0x15442a5822b03d9 0x19dc2d486130c9a) (w 0x172c1e84c678cf6 0xb7c18c834898d3 0x10bc21983d098d7 0x312e6258c4e8867)) (q (w 0x223a627c64d0ce9 0x2f1c4844c6d80c2 0x31be2e68552978f 0x1eac1c78a5d0759) (w 0x309c61c8bd30ea2 0x8d45654c3997e6 0x1cec34183390b6e 0x30e436b86a1128a))) (q (q (w 0x104c20885350abe 0x2bea61cca5f0836 0x2fce5f98bd1184e 0x147c19c8c0309f5) (w 0x1a8448a873b0f56 0x2f2457c8bf30db2 0x106c61c88990a1e 0x312c52f889f0826)) (q (w 0x122c4488b130646 0x31b444788970bae 0xd4c1d646a1810a 0xbac2cc86629807) (w 0x190453a466382da 0x1a86350888c9873 0x13ea5eac44517a9 0xc4c4f44c4b931e)))) (q (q (q (w 0x2a840874c6d8d0e 0x10844c84aa18376 0x223c191889b049a 0x297a350c88d0d42) (w 0x133c27d49918842 0x9ac12f81ec98e3 0x1b3c2118a5e84d7 0xc140f4826b06a2)) (q (w 0x1a5403083590356 0x223c57288970562 0xd42639c0850d42 0x133c4984c7582b6) (w 0x22cc46086411606 0x44448184fc9607 0x31e6267889e98ef 0x13ea63dcae50109))) (q (q (w 0xd6418284cf18c6 0x2a92631c8cb11ee 0x43c08880a50076 0xd641ae87b30dc2) (w 0x108452f84fd14c6 0x1a2c158828518c6 0x122c5818061112e 0xd644c84b038d16)) (q (w 0x9d4305499198c6 0x117435782a50ed6 0x444052803b0172 0x1eac16f86e1021e) (w 0x298c53a8af50f66 0x19042678a5f09fa 0x264447488ed0842 0x185c5a2867488bb)))))) (q (q (q (q (q (w 0x2e415282ab0c17 0x13ec3d986e10222 0x11741838bb3098a 0x16040308c7b0a6a) (w 0x2c0c245863d111e 0x6ac35082b118e6 0x1aea22ec0850c46 0x2a42350caed05be)) (q (w 0xd424c8c4cf0b16 0x51422e4af584e6 0xe461c883d088bb 0xcea581c6430cb5) (w 0x25a419d41c5838a 0x152c11581a892d3 0xc8c4db41a98aa2 0x13ec4c08462968b))) (q (q (w 0x2e6c0d685e098c7 0x25bc33e41ad8a42 0x1254042496f89f6 0xc3c152408588ba) (w 0x214449445d81c6 0x31ce2bb84b0810b 0x6b628785b90359 0x243a63dc4070ba5)) (q (w 0x1743654c7d899e 0x8f611e87fc8d97 0x31fe1b2874b0fb1 0x32063e289f708c1) (w 0x13f41fb83f50a79 0xd8406184669907 0x321e174865c990b 0x13f2644c98d1011)))) (q (q (q (w 0xa92645c14f0846 0x19044a14c8d81b2 0x1a343394c8f8b72 0x324e2d086729923) (w 0x1eea64ac3190d09 0x2e1a3ddc425123e 0xe04531491f8082 0x325e4938478970f)) (q (w 0x180423c4c998f4e 0x326664c84fa9937 0x271a64ec5890a3d 0x249c47d4c9f8842) (w 0x16ec1bf853c9943 0x329619189de9947 0x13fa653c7a7128a 0x268a654c5e50fde))) (q (q (w 0x329c27f4cab86b2 0x29d43008c98994f 0x32be5c8852e995b 0x32c63b1874506c9) (w 0x272255bcab70cc9 0x1a041fd85c10c92 0x249c4a284770d06 0x2d6e5ad88fa9967)) (q (w 0x32d62d2818b0a59 0x32de310855f0c79 0x15323c2c3590f09 0x13f2016c54b005a) (w 0x259c5784cb98296 0x144c2964cbb91f6 0x32fe2b5863c997b 0x33062ac85130a55))))) (q (q (q (q (w 0x34c0064cc38b12 0x331e3438cbe998b 0x2a3c3d38601192d 0x10442fc4c9789fa) (w 0x2a3427d4cc98b12 0x1564289802c951b 0x156431e4ccb8c42 0x16fc33e4ccd8c42)) (q (w 0x3b407986ae999f 0x2be41e487d519a3 0xff61fe840099a7 0x251449385bf06fa) (w 0x25e64bc853c8803 0x25546634cd588fa 0x143c28d49558b42 0x335e3768af88a37))) (q (q (w 0x27ca4dfc9bf0bbd 0x2e3a66cc50f06b2 0x281c5634cdb80ba 0x3c45ba4ac7924e) (w 0x337e3ac83ae99bb 0x1192670c4e10cf5 0xd642334ce396d6 0x339e287852099cb)) (q (w 0x3262674c0e11989 0xcea675c4c90892 0x19fa36ac2eb0daa 0x33be3208ced92c2) (w 0x26ea614cc290c51 0xb644f149bb855a 0x187a678c3510696 0x1c643934cf38a26)))) (q (q (q (w 0x33d617487a08e33 0x118223fc47f0215 0x9fc14d4cf792fe 0xa6e23882ab054a) (w 0x2ba267cc68b07fd 0x6141554cfb8292 0x18941ca4cfd8566 0x18b460283ac872b)) (q (w 0x291e523875899ff 0x288a680c30d0cf5 0x33c41554d0384de 0x61415682aa99e3) (w 0x341e29484709a0b 0x286a114c2290f8d 0x1afc3e34d098d12 0x343609f81309a17))) (q (q (w 0xa92687c2b70549 0x50c19c4d118562 0x34562d0852c9a27 0x342268bc29d0a59) (w 0xae40ed4d198c1a 0x53c5744d1b80da 0x131409f84fa9a3b 0x34862dc8cee9a3f)) (q (w 0x17f2691c1430669 0x89c1a74d2584de 0x16846274d2783aa 0x34a610685b2989f) (w 0x2832695c5130a5d 0x1a441ff44ef89de 0x2b5e1758ad69a5b 0x34be12884250bc9))))))) (q (q (q (q (q (q (w 0x1792698c20b0b65 0xba41464d33849a 0x19c401482aa9a6b 0x14bc2968a8306ea) (w 0x34de15a81850916 0xa9269cc9710d05 0x18f231bc6110c6e 0xc4c4e14d3b8562)) (q (w 0x17f420385f49a7b 0x35060b385329a7f 0x4aa6a1c5cf0be9 0x6ea6a2c15701b2) (w 0x1a344e14d47832a 0x147c2628c489a93 0x3536144876e9a97 0x15226a7c6870c79))) (q (q (w 0x18a43ff8d51928a 0x353a6aac6411aa7 0x131433c4d578abe 0x61406882a69ab3) (w 0x357637b819e9ab7 0xcd26afc46f0a5d 0x8942e94d6185d2 0x61413e82a29ac7)) (q (w 0x359e1c38b109acb 0x17d2131c25704c5 0x19ec54485cd04b6 0x68c12d81da9ad3) (w 0xe040d783ac9ad7 0x19044984d6d9746 0x8143d74d6f899e 0x35c629687af8a56)))) (q (q (q (w 0x16844e186730c26 0x86c0ce4d738d0e 0x25ba6bac53d0a82 0x19ea6bbc4cf0c82) (w 0x31726bcc30d0d1e 0x1aba62ec1ed1512 0x1aea6bdc0bf018e 0x114c2774d7d899e)) (q (w 0x1e5c14744ef89b6 0x35fe3458b888f2f 0x13f26c0c2ed0cbd 0xe326c1c4230292) (w 0x25844884d8587ea 0x2dbe1918b6f08f2 0x2b6a2a2c4430a89 0x298256dc0610702))) (q (q (w 0xd642914d878842 0x18b461781109b13 0x2dbe0788b6e985f 0x14825bdcb7b08e1) (w 0x266c23c4d8b8b12 0x36360ad83469337 0x19d202dc05b0221 0xdd26c7c4e50b62)) (q (w 0x62c5404d91831a 0x365609f84fe9b27 0x1c726cbc3dd0751 0x1904577471d8e2a) (w 0x366e26789409b33 0x3592637c1a318dd 0xe726cec2ad05ee 0x46a6cfc54d0816))))) (q (q (q (q (w 0x16dc4ca4da180da 0x36961b584709b47 0x16c2500c2df1401 0x12ba6d3c3f1041a) (w 0x2fba6d4c11b00f6 0x1d243974dab899a 0x19da397c2f306ca 0x36b616f874989d6)) (q (w 0x11c26d7c46d1981 0xf5c26c4db18c2a 0xfd430084769b67 0x54419d4db5814e) (w 0x36e60b083509b6f 0x17526ddc2df17b5 0x17562fa85fd080e 0x17f26dec02b06e9))) (q (q (w 0x27a26dfc5a7086a 0x1241d84dc1861a 0x2c365868aee9b87 0x3702694c3f11a51) (w 0x18840164dc18d1e 0x37163108cf2805b 0x35aa4aac68712a9 0xc146a24d6b8ac6)) (q (w 0x356e1598d5a9a8b 0x307a637c56318dd 0x51c11e4c1f89a6 0x35fe1588d7e847b) (w 0x349a5a2c14b1689 0x7c43684d2784ae 0x34de2b98d368da3 0x154a6b4c5631ad1)))) (q (q (q (w 0x356a2a7c54f0c1e 0x15ac6b9455384fe 0x2d1e1eb8b469ab7 0x32200c4150801) (w 0xfac0964d7380de 0x13341e4412d87ce 0x143c5454dc7898e 0x34f62748d3c9517)) (q (w 0x19ec59886151a0d 0xc4c2758dc98cee 0x173c1e84dcb81c6 0x7440e483b90bf6) (w 0xfa40c985b106ee 0x11c415281ed0056 0x185c326864b0412 0x2764598867b0c2a))) (q (q (w 0x72627580e30626 0x7465a68a6510a1 0x2ad2532cc291515 0x24543ca8af11b76) (w 0x2d36317880112fe 0x19ec614cda70261 0x18bc50988009b4f 0x373e0bc82909b9b)) (q (w 0x37460cd804d0371 0x118c6e9c9eb0529 0x19cc33a84c505be 0x375e2e5802c9bab) (w 0x276632584df13b1 0x2e8a6ecc5791a9d 0x35b42914ddb8efe 0x281c3af87c31bbb)))))) (q (q (q (q (w 0x110c578877d0f06 0xfa433d4ddf8a1e 0x2c562db8b149bc3 0x14b46f1c3e71b79) (w 0x16844aa852b1bcb 0x11946bd8dc69bcf 0x3b423d4de995e2 0x148a6f5c3810896)) (q (w 0x242a685c2911a16 0x14f249dc10b1276 0x37be2878ded8702 0x11dc1d484410ff5) (w 0x202456f87ff124e 0x16a4188867a9be3 0x32361598c8c8623 0x13fa6f9c0ed08f1))) (q (q (w 0x299a644c6291912 0x11dc0768df5870e 0xe0423d4df79216 0xd5c2c6851e9bf3) (w 0x132c2304dfb8c0a 0x37f63578cb10792 0x25fc2698b1b08c1 0x5c6264dff9256)) (q (w 0x25fc23184610cbe 0x1b4c0644c4d9256 0xacc6d440c98ec6 0x380e0f8817c9c03) (w 0xabc06f818317f5 0x236c5b888f297f7 0x11e247cc8f91182 0x346c0064b718c0a)))) (q (q (q (w 0xabc06f82a504fe 0x6840064e0584ae 0x37c15782a504fe 0x3826164889c9c0f) (w 0xd1c07e822f0089 0x19e434d40458236 0x1314238837707d2 0x15fc022813f1c12)) (q (w 0x95c7038e0503a6 0x129424684a317f6 0x186c30b86111a0a 0xaac152827f0c3a) (w 0x7b415780df060a 0xaac0bf82a504fa 0x11606f8305055e 0x9f40ab826306a1))) (q (q (w 0x37c18282af054a 0x55c4dd4045808a 0x22042f881da83a7 0x2de447c457f80ee) (w 0x17c615783470632 0xe0421181490db5 0x256446c88f1108a 0x35ac08d80e90be2)) (q (w 0x8b42bf800d00da 0x128c22c83471476 0x37c15782a504fe 0x1234347826f094a) (w 0x9f40f68bfb02ae 0xaac0bf8045054a 0x74c157830501be 0x11644a8305008a)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(13,130868728892618215167950853),(14,846777897163235461),(22,9187550532977523703905),(34,8265100717857529208985),(45,10330361346455935025169),(51,10330415389651463372805),(63,1878051627853299732),(66,8412530502476195242009),(72,990910129817288885),(76,1022576255403432186992226877477),(77,7047444454062500708488),(83,14094897806459651350560),(86,14020088513049668231213),(89,12081062043),(100,1918569481602930360324),(102,1441220604597854240),(139,37782916774054983438467132),(140,309517654545131344502293340220),(150,923346238124064922),(200,8117414157133011886213),(212,74357498236005667501834374),(214,911232080909486138256526188585),(217,114861087508179586625601596),(225,1121513419029667974),(226,37782916774043986845630496),(228,1153060608130326709),(232,900803498021822473),(242,10920657160112907026437),(244,8412562077158187901096),(254,130870204740245898366582796),(263,1481731012152557588),(276,1607811458002108452),(286,175926222905361),(298,3099287204209620992004),(305,106115355779241),(306,279803768023161506162335227924),(308,106115355779217),(309,132504104681649),(317,1801471740275482642),(331,10330505466592283009046),(332,89464680070542517336350758),(333,544758000333941088814342766726),(356,66526963793952),(359,229256563884124),(362,9298023808193998979227),(363,8449455563656137965702),(365,106115020243097),(366,1108009767241474203),(375,1711436585461653596),(376,210014908588079),(378,4575067281746565644332),(381,139101174472878),(388,12953559214),(391,12685058222),(392,9445872508950931742893),(395,19647258394216945212899348),(416,1067469673342738564),(433,11953868506667541897220),(440,900799097895395409),(441,8560320698775009263749),(456,981902929958609095),(458,8781695141208057897161),(469,141303956250688),(474,1711436585126035516),(475,1387176309222187028),(484,224306412503116),(497,11363577184513824161817),(510,1022653937483565694363330273350),(511,9445872513898734166197),(512,1860048774350102601),(524,15237560100670256332850),(537,132505782591689),(550,14430150728),(551,41210692803473677302574517615045312660),(552,4868332964281059952614886513688712),(558,959367887847833774),(575,27808430103891370167156756),(577,1711436584052219964),(605,15385134047211947704346),(609,12544222866021097775172),(631,1139534415481462938),(648,213861857525859),(652,1603372184301772868),(653,13134644792563942072388),(674,31133566489239492302766102),(675,16711360596),(676,25636585537),(679,1071984270166769830),(681,1031423831812808851),(730,10920927384338228887560),(746,77380144848956866029813934),(773,633901773527669423647929819301),(793,1333140809469730852),(795,1121532109519233172),(811,106114751266832),(816,15790975944126590918748),(817,309521885785499986357414895657),(834,14094924821460748386366),(848,1032497610029993782375696998468),(849,1445673074249859080),(850,216055242866692),(851,107605761626495690752827428),(852,1261096412188450836),(853,124521868339641412000743429),(854,222652312633348),(855,224851335888900),(856,636377351706831180215142916232),(857,213858904293420),(858,15385147558008749203476),(859,7674638263316085088398),(860,3022969),(861,15385147558010427047996),(862,216057927548972),(863,3547445),(864,188572754378784),(868,3219725),(869,12101501001654058819601),(870,3318029),(871,12953329680),(872,14021128846212858257453),(874,114859759342597481028755488),(877,3579060207452397240342),(879,3514649),(880,3547417),(882,3350811),(883,3383583),(884,3547423),(886,3252517),(888,3350821),(889,3186983),(891,3252519),(893,3350823),(896,2924873),(897,3481897),(899,3547433),(900,1787960941393371154),(901,213861052039244),(902,217707194990636),(903,216060075294796),(904,222105241501740),(905,224854020571180),(906,220458121805900),(908,1391629878721429524),(909,222657145061452),(910,27204004159657838140555282),(912,175926223011872),(913,1040433780048076967),(916,1067469673342738569),(919,20605062363815210379121215356352692228),(921,3350845),(922,107605761626495690282967060),(926,309519165702428369790305640480),(928,3547457),(929,3187015),(931,3252549),(932,1153060609606721724),(933,3318085),(935,10920927381589449711621),(937,3252551),(938,3318087),(942,3023177),(943,3481929),(944,12101573072442572193800),(945,213856219611140),(946,15237560094622271291418),(947,218259904036963),(948,89464237222577360865640473),(949,224307217989731),(950,222108194734179),(951,1878068121400131634),(952,3219805),(955,3318097),(956,3219821),(957,3318109),(959,2941269),(960,3481969),(962,32644723786275777512284196),(964,1139548159779283125),(966,544971293066657824),(968,4169428079254237134886),(970,15385039458423552778281),(971,762589200042650530362150666244),(973,762589200042650530363560067078),(976,4612194980714644938793),(978,77380587633869427754893516),(983,584377824689863841435209760933),(984,544968543817842708),(986,8449437547607555735699),(987,544971293200973856),(988,66524816048160),(989,309519165702320285048851537928),(991,4612122917624860950560),(992,3449189),(993,3481957),(996,2941225),(998,3449191),(999,3481959),(1002,14648255073431599628292),(1006,1080990366486618164),(1007,544971292261343264),(1008,14610325770565971460142),(1009,633901773084789919550507647136),(1015,3023201),(1016,846777897163456665),(1019,1860053722890649650),(1020,193528878342176),(1021,990909030103941189),(1022,1441187618108071968),(1025,563017031751532604),(1026,210014103388219),(1030,564567155771016743521914978452),(1031,41210692803480024310732979352643043480),(1033,37783433282889047305846804),(1034,15385147566807594008612),(1039,99136086609449551411879961),(1040,3136320334185749331972),(1053,25635987503),(1078,22064667280066536146149396),(1129,614076294861681134167680811156),(1131,584377824689863836486870565029),(1149,1540287703248683081),(1150,1540287703248683087),(1151,1139548160517644476),(1152,8523404684932469547160),(1153,2892057),(1154,193520556703769),(1155,846777897163497605),(1156,25636610110),(1157,188022327517206),(1158,114860497212369227316109380),(1159,37783101282031965672382500),(1160,25636266046),(1161,69823140833611887920095368),(1162,3416421),(1163,3023205),(1164,115456917283210309908570156),(1165,154487222747158),(1166,3210048738393241862152),(1167,9076843046387410083975),(1168,11363577188362316300313),(1169,7121289988699581522068),(1170,8523301086745796616327),(1171,3383639),(1172,2810185),(1173,3416445),(1174,3121505),(1175,4612235516962065317968),(1176,4612235516962065317920),(1177,4612235513113774497824),(1178,106115557138606),(1179,1071984270166614182),(1180,1720442135448969278),(1181,3210116292387652419604),(1182,154487222845462),(1183,188022327238678),(1184,1531274456680013844),(1185,549501284329029680),(1186,3383679),(1187,3137917),(1188,68725651284028),(1189,37783433377477284535599152),(1190,188022327394329),(1191,833231906056503320),(1192,23690330174),(1193,1157564209166024768),(1194,9335174030110769250488),(1195,833250047998459944),(1197,65976335400984),(1198,136899466100808),(1199,65977140707352),(1200,3137657),(1201,12101573072442572177416),(1202,2891897),(1203,2810197),(1204,1715907196182986784),(1205,2892119),(1206,33854018585810625662386222),(1207,549499634189041696),(1208,210562986934304),(1209,1544781406935744532),(1210,27716960318),(1211,549474892828344352),(1212,1544795152240623686),(1213,1603336998251692068),(1214,27716960366),(1215,3416405),(1216,2892117),(1217,864775246732394560),(1218,106115288473640),(1219,101715093749800),(1220,101709120864280),(1221,3579082729299630407712),(1222,3514721),(1223,2892097),(1224,126035128889805808591347780),(1225,19647332235247982129446932),(1226,25636610158),(1227,3121493),(1228,1535756613347213332),(1229,1720563081526566934),(1230,1153060609606778941),(1231,841870561897736548819600580690),(1232,23019339886),(1233,29319845709414273399390228),(1234,1062977070778040389),(1235,2892085),(1236,544982289659494420),(1237,864775247537700928),(1238,1873533183140954144),(1239,13490135124),(1240,10268344392),(1241,3137857),(1242,544971293200875552),(1243,495431697299800096),(1244,1112492474403037332),(1245,77380144655277889508679840),(1246,9335178522163913654413),(1247,1724940787072729168),(1248,1603349094087557156),(1249,9445872508951536042172),(1250,1153060608666992819),(1251,66526963695648),(1252,3320765255823988736044),(1253,103366442524819),(1254,959370087072440467),(1255,267425577478563625112409767956),(1256,1153060609605738557),(1257,1265564827779727392),(1258,27808430103891370167140360),(1259,1603336997244919844),(1260,140754468692149),(1261,188029843726418),(1262,9445872497403912134830),(1263,210014305050686),(1264,101715093651496),(1265,105015844151461),(1266,3416373),(1267,9445872508950931939516),(1268,1153060609002676412),(1269,2793781),(1270,25692699239112873404039188),(1271,14020088513050473963580),(1272,2924885),(1273,30528992889958886600376340),(1274,1391648023012311072),(1275,3514709),(1276,9297843613625530097688),(1277,9445854497302006636713),(1278,72846340790327503502999688),(1279,88520954478656),(1280,1153060607592603709),(1281,29319845686892426971840520),(1282,544986138151632916),(1283,3383655),(1284,25636331582),(1285,25636094003),(1286,9335052421375286984858),(1287,1153060609606516829),(1288,16980353230),(1289,15384967400829514850324),(1290,508967236401610800),(1291,70126220762169645747732615),(1292,1540287703248609305),(1293,1153060609606820021),(1294,1445689568803454996),(1295,633898146676301985933656662152),(1296,72845197092194933510815880),(1297,9445872482560236716185),(1298,16020111946448387969286152),(1299,198092471764557110219083251720),(1300,15384967400829044949012),(1301,68727597662268),(1302,279804976653788186213557207060),(1303,208915598770236),(1304,5111763979158803083382923770331308),(1305,15200572027033648439366),(1306,136901613223960),(1307,1855518784765788192),(1308,1130506872912519316),(1309,7121289990348647751840),(1310,2629929),(1311,1337604827483865120),(1312,1603340847750471748),(1313,8560320698775009566884),(1314,12101392913613734617113),(1315,180875501912134),(1316,1387154318989631508),(1317,138555311210671),(1318,1950085029682249736),(1319,193520556802113),(1320,277332120254960645426268086335),(1321,3449175),(1322,562997787680579606),(1323,210562315862086),(1324,10330505473189352775685),(1325,175928370536496),(1326,3449161),(1327,3579028678406580731912),(1328,29319845686892427106058248),(1329,3579028678406714949640),(1330,4464575992129231691817),(1331,3320765255821304053764),(1332,2140029502323630850052),(1333,95668719894569),(1334,76171182117838041390874820),(1335,623994324093810174514053849224),(1336,3449129),(1337,544953148775776276),(1338,4612235510914415558688),(1339,37783433305410893599178784),(1340,1855551774141546556),(1341,30226466255621554296102916),(1342,544961945942654984),(1343,187472571678790),(1344,9335097462319832473764),(1345,9335097462319832735908),(1346,841869352861222924863956205588),(1347,549501284194312233),(1348,16980091054),(1349,13134545706772720951337),(1350,549492487027671072),(1351,67076719509569),(1352,15385071001765033975876),(1353,109413085282471),(1354,235851754471504),(1355,210562987032656),(1356,8412616116498780954676),(1357,115466435861710136658329681),(1358,10920801280799883444249),(1359,3514711),(1360,14508622639543973983731720),(1361,1261055726567235604),(1362,3099287203109908037636),(1363,25637642431),(1364,10920927384338698674214),(1365,4612122915425703477313),(1366,97318054715526),(1367,208915598770268),(1368,9335160511064878760114),(1369,16711852118),(1370,13134568224770857803817),(1371,37782916796576829731733536),(1372,4612100396326712680473),(1373,3579082717203660242976),(1374,9445872477612233072813),(1375,33854018585804027250196524),(1376,131956697178221),(1377,12987016787981905764384),(1378,1612349146651058246),(1379,15237506057473788264470),(1380,101716705206406),(1381,76473745654672370307825840),(1382,14020088513050473963612),(1383,5192923331761166971029948466634930),(1384,16711852104),(1385,16710795336),(1386,14020088513050473570349),(1387,14020088513050473668653),(1388,391851652635893768),(1389,3800466176181677662233),(1390,9445818464107210014801),(1391,3514697),(1392,188572754477136),(1393,16711753812),(1394,16711868500),(1395,12101424440460527869977),(1396,1585329197751205905),(1397,1153058409375654072),(1398,1032498819066746063026261762116),(1399,210014909112423),(1400,12544240884268099321929),(1401,136901614182452),(1402,77380144655277889709932689),(1403,11400650838089163833364),(1404,217709342736460),(1405,218254266122244),(1406,4612100396326377136148),(1407,227806659853984634505198206984),(1408,1873515038850056200),(1409,1711436585126035547),(1410,1531274456545517588),(1411,102770058275970783453151252),(1412,414379000178720788),(1413,633901471333153050184327233708),(1414,197370525392999),(1415,9445602263833211363488),(1416,188022327517254),(1417,125357748035653),(1418,9445818460804647608401),(1419,10330361346455935041553),(1420,210019539697774),(1421,14020088513049064480837),(1422,31131979875570177766735876),(1423,34156139337732942207516704),(1424,1261061223655587848),(1425,9187586566722412093624),(1426,37783433354950489835978772),(1427,1711436585126035539),(1428,1603349094557589572),(1429,29319845686892427106353184),(1430,12101519022650443767878),(1431,1130506872711053460),(1432,77380587498732848476881044),(1433,1121528813870391480),(1434,851279296895164548),(1435,1932088225506574404),(1436,828761849185280148),(1437,1121523316177813670),(1438,15975263202941212065817),(1439,27808430166941764950343700),(1440,141304224751680),(1441,3121509),(1442,60479649620016),(1443,14021128846212858519629),(1444,2810153),(1445,414379000178327572),(1446,42540427614359049825862208332602187817),(1447,1062975421308764229),(1448,9445746381770938843312),(1449,9076870067985174544455),(1450,828761847171096613),(1451,131957435981998),(1452,4095641104608263618604),(1453,108211478892374323743997990),(1454,1544774809060671496),(1455,6896653167013176954001666823831620),(1456,1855545176266244144),(1457,1607847196761096240),(1458,1612350795918647366),(1459,1657386792527913008),(1460,1612356293946564678),(1461,1535786853340037188),(1462,7221171720671603680784827072421956),(1463,66526292484121),(1464,188023132839958),(1465,66526292623382),(1466,66526292647958),(1467,1153060609606820028),(1468,8389599294),(1469,881479806750528373025441333284),(1470,9076843046387410583663),(1471,846777897162416149),(1472,544986138285875220),(1473,9445872513900143747260),(1474,1080990368634101844),(1475,31133418915284153847250952),(1476,77380587377133459514589332),(1477,1022420481855627428),(1478,1477288985042165768),(1479,12101573059248096681992),(1480,1022418282630906004),(1481,4612194984565083340848),(1482,8892371100950437871782),(1483,12101424440460393652241),(1484,12818817145),(1485,1612349146651205670),(1486,25692699261640218597556232),(1487,633901773785977887723682726069),(1488,8117414159882596286597),(1489,13208332683068834390054),(1490,14094452003978718593133),(1491,9076870068535266418886),(1492,25636610113),(1493,66524815949856),(1494,77380587570812985120686244),(1495,9298185943824139460677),(1496,125355601207437),(1497,633901773084911518939671339176),(1498,7121289990348714803263),(1499,1837530776884428881),(1500,25636487259),(1501,1657386792527913040),(1502,1711436585461653564),(1503,4464621025927622893593),(1504,106115355779088),(1505,37480722248671019093557292),(1506,15054128493344745799712),(1507,563003285909782560),(1508,436899197338763296),(1509,1841985993033531396),(1510,15090697706921468829704),(1511,1711436584052031547),(1512,1261054627055607827),(1513,7140101456226975225653219201122329),(1514,1531277205727518788),(1515,1585320401255964704),(1516,732949363068038787095003955206),(1517,1153060605445120093),(1518,1153060607593251003),(1519,3579082728198776291348),(1520,2361457992901419450412),(1521,25636118587),(1522,193520556802073),(1523,4575211414528975290444),(1524,235851754373152),(1525,945897420524478472483735715920),(1526,99135643833552435346219033),(1527,12987016787981905797152),(1528,3129403),(1529,14647975849153043628057),(1530,66526963793945),(1531,14508622630536774728974344),(1532,37480832969667857997201452),(1534,9445602263833278414911),(1535,125357748953229),(1536,564567156693471051244407005344),(1537,1477288984572379144),(1538,3088713),(1539,33852284393686771224117264),(1540,13134568224769045602309),(1541,185273749717068),(1542,33853243727977340482420752),(1543,307042983687456031321362907180),(1544,178671847522308),(1545,25390246441303524251942918),(1546,33853944789827131569438764),(1547,2324523968508660645906),(1548,200664764760108),(1549,15385134053259932745778),(1550,30830929201458765682499590),(1551,1878069770868924493),(1552,1711436584052072507),(1553,1612345298024325127),(1554,1612345298225864751),(1555,10330559509787811454981),(1556,72544293960510362747142292),(1557,544994935452770340),(1558,841829755485587614731245502468),(1559,544953148775759880),(1560,544953148775776264),(1561,13134536697925876686916),(1562,693272113813509267138646638617),(1563,1603340847884836932),(1564,563003285909766176),(1565,141304223629376),(1566,141295566585920),(1567,1603336998922854436),(1568,2515249074903823188992562502352900),(1569,1612345298225651719),(1570,990910129817288852),(1571,77380587498735597255950484),(1572,1153060609606778989),(1573,176478126571552),(1574,567611759686241274672854494478475385257990),(1575,9445872508951535780027),(1576,1819489987478298665),(1577,1950127362490720288),(1578,1950094376940568608),(1579,13208332681418425835527),(1580,115455736538452910642937900),(1581,1531274456948449348),(1582,1139540462862188716),(1583,139105066926284),(1584,13134536697922923634724),(1585,3579082728200118468628),(1586,25637544058),(1587,5192923330552536312854939442921660),(1588,1085498917339742412),(1589,9445602261634254364733),(1590,1139547611097309365),(1591,9076883578782177681577),(1592,1585335794821406752),(1593,75264524651116066972008600),(1594,9445602263833815416977),(1595,3579028655863706583048),(1596,138544975421525),(1597,131957436063918),(1598,37783101282034714451451940),(1599,13466573575556983988228),(1600,1607835650211070020),(1601,108211847827261846859669536),(1602,12544240884268098854917),(1603,14020088513050138124341),(1604,544988887400448032),(1605,1585320400047513617),(1606,846776247694729369),(1607,563012083076882480),(1608,9335178533710866424028),(1609,9445872513900143747292),(1610,14094924865991439343686),(1611,3579060207452061696022),(1612,3579082729299630096406),(1613,188024743452694),(1614,1603411766250586180),(1615,544997683828957216),(1616,1860043276791988297),(1617,13208377720165357969481),(1618,210014305050689),(1619,34155954870292205112139808),(1620,34156213124709237045723168),(1621,250093207781356229803358027796),(1622,37782510945686459863269398),(1623,70126147029240945290018964),(1624,30225949719762040749342724),(1625,1022572627924934011861240102956),(1626,8892375604550803300525),(1627,1153058409979633848),(1628,193520556703809),(1629,31133566511758590756929609),(1630,1062977070912282788),(1631,9445854497302611009720),(1632,1121526065091354820),(1633,1121523316177797229),(1634,99515802632324),(1635,9335174032860353700024),(1636,9445818464103182475345),(1637,1121527164602982497),(1638,1153058409308528824),(1639,210014909112399),(1640,1842020078028251140),(1641,846778190912226228570169745412),(1642,4058747620859629322262),(1643,161084493905996),(1644,31133566480230643780583444),(1645,12101573059248096747537),(1646,66526292647961),(1647,1855527031841275912),(1648,9445872506202488479932),(1649,32644723813297375276466196),(1650,12544240884268099248148),(1651,1603340847884836900),(1652,12147925126),(1653,4612122917624860639254),(1654,67078330368062),(1655,68727597809726),(1656,633883637721715640168799756436),(1657,9224480049372071608498),(1658,4612194980714980483113),(1659,1878051627853299780),(1660,9335178538107838931125),(1661,193521630584849),(1662,8449455562006065258644),(1663,544975691784421384),(1664,1153060608667254977),(1665,77380587593311189632098457),(1667,71637304411861567680061588),(1668,1139548161390158005),(1669,30528992813381748808515604),(1670,990895282047778849),(1671,9187325324955051303060),(1672,9187347846801680384148),(1673,1441187619047604249),(1674,9335137996365948010660),(1675,71335183677961894706487477),(1676,1139547611500126389),(1677,70124818773587398310961287),(1678,1585329197751148561),(1679,193528878866529),(1680,563016481458937918),(1681,1441187619047702553),(1682,77380144848956864553558185),(1683,633895424932924320242417828000),(1684,138554573168781),(1685,1044962122512498852),(1686,9335178524913699397813),(1687,13577312605486161862673),(1688,1135039063399170237),(1689,13577312605486631624745),(1690,11363757335096190189604),(1691,5213205741062439599101694346436777),(1692,495449290693918752),(1693,9445854497302006735029),(1694,9445872508951536083125),(1695,9445818463007429746864),(1696,1062977070777794597),(1697,77380144848956864486310063),(1698,990898033041555609),(1699,1333157302144147464),(1700,9335137994716412084412),(1701,881490688558824548731148017732),(1702,126035018141776923609833493),(1703,9335174032860353724600),(1704,27716960321),(1705,8188272705),(1706,8389599297),(1707,9335174032860353716408),(1708,1139548160517439581),(1709,76473745654667421699965096),(1710,1787985130246430726),(1711,8560320698775009263765),(1712,11806479192865823432736),(1713,131957436039345),(1714,8449455565305607004329),(1715,1540287703248707663),(1716,77380587593334832286630057),(1717,8892371076208741654664),(1718,7261914757906635710466344683380773),(1719,563009333559468064),(1720,71335183677961894706446504),(1721,905316443633033348),(1722,108209708004949294739423238),(1723,563010433071095840),(1724,1139543212715376833),(1725,1842018980395655174),(1726,15385147560759206117436),(1727,9335174003719268466836),(1728,14020088513049064284205),(1729,193520556646417),(1730,12027736547755672788998),(1731,34155733486834876428845064),(1732,13134536697925339783204),(1733,1603411766250586148),(1734,7121298999747529801873),(1735,5192923331761425220963724221186220),(1736,69218825511269061470101669),(1737,9335097462319832539309),(1738,1585355586030764112),(1739,12101555048698482335814),(1740,210015110439015),(1741,12544348973408069525524),(1742,1031430430090764457),(1743,4990047236500344315685013342699654),(1744,55616823422429918951276679),(1745,25637544061),(1746,8449599694789079015572),(1747,633901773527669423098173849748),(1748,41210611658986026705938331489403060372),(1749,12987016787981436035104),(1750,1153060609606721597),(1751,9187541525228378890453),(1752,1130524467044843668),(1753,12839492372788973043793),(1754,945892588104166460805685567520),(1755,11806353092076122800153),(1756,77378373745326615895941265),(1757,1153060600143388733),(1758,954875284611965093),(1759,77380587593332632860598448),(1760,139104395829441),(1761,1477255999693332548),(1762,9224493560170953719986),(1763,1837521980522930254),(1764,633901773121805020831254225044),(1765,1153060608197435573),(1766,4464494909193460293652),(1767,11363649242107861958661),(1768,10920936384940078211079),(1769,1535760461839237140),(1770,5192923331761277002917761473871892),(1771,75264524646616316440600673),(1772,9335174032860353331369),(1773,12581143384562709635110),(1774,59490174161313684644864531690544463913),(1775,255046176864326375480163336233),(1776,9445872497405053149372),(1777,995412079304810661),(1778,584377824689863859029543551173),(1779,5132066196709777689115737057722552),(1780,56494238584414953737772551930726752262),(1781,12618036865012607426579),(1782,13208364209366475923529),(1783,13208364209366677250121),(1784,933473288400235087857793441862),(1785,1540278906819649555),(1786,255042852133805447216663412740),(1787,56826586130849834032952315543447191556),(1788,12618036865013211799574),(1789,13134590742770001485897),(1790,462804790228361884578406481622531705978884),(1791,15385147574503101579341),(1792,41210611658986026595257867047145750676),(1793,10773348927599706152964)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692074,get4 s2692074 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692074 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74e21384231179 0x133c27b896b1215 0x84c10d85e4845b 0x17c63008cce8aff) (w 0x2f0a422c9150e69 0x22062ef85e503ea 0x197a46cc97115dd 0x163c4e448f985d6)) (q (w 0x2566291852107ba 0x11e24b5c0f11335 0x1d5c1c64bfb81e2 0x18b459b88089a0b) (w 0x20743a08332966f 0x248613b89209c0b 0x43a703c61908e1 0x13ea704c0f10286))) (q (q (w 0x17f2705c4fd07ae 0x104c4e44e0d8822 0x348e1918d229c1f 0x23ba708c6211131) (w 0x264a709c5bf0b86 0x38561918a0b0296 0x385e6d987150f3d 0x47409c80370275)) (q (w 0x1e646d980bf1af6 0xfdc1e4870b0dca 0x1b9c27d84fd1c16 0xde39f898d0e6e) (w 0x272209cc6f90339 0x13f47058c0d048e 0x385401b83349c33 0x242450486810c92)))) (q (q (q (w 0xde19186830296 0xc8c01b8c551055 0x48c0974c558296 0x4be00480270046) (w 0x385610481ff0bed 0x672361c7630d85 0x179270dc70d0dee 0x131c6314e1d8842)) (q (w 0x1dbc14380c89c3f 0x5c28b80a50076 0x197c32d84771216 0x24ac529846308c2) (w 0x2654411882512fe 0xea2143c4430c82 0x2d4228bc41306fa 0x56c1a64b518612))) (q (q (w 0x37861f38de09c43 0x2722711c1710521 0x7c0ea4e258b2e 0x82c098401f83b6) (w 0x1c8c2a7420d841a 0x1c2c3cc84d49c4f 0x82c101834c9c53 0x1ffc4a28cce9c57)) (q (w 0x38be1be84769c5b 0xe041c18d7b0ed5 0x50c078893a9c63 0x6941cd85509c67) (w 0x2940644e358c4a 0x38de1aa8a668193 0x2d4a71cc4cf149d 0x25fc5834b53832a))))) (q (q (q (q (w 0x2c1e40588010d7e 0x38ee3ff89451211 0x6f271ec0430739 0x11c2a54e3f82e2) (w 0x1d4c1c64e418a9a 0x16e470e4e4395f2 0x1740a081109c8b 0x3926062810c9c8f)) (q (w 0x2722725c6e10219 0x2a543f945938b26 0x8a61148520952b 0xea26efc3591bbd) (w 0x1845c64e4d8702 0x34163578d049c9f 0x1782728c1951539 0x235c2964e538b16))) (q (q (w 0x3956225876e91af 0x2eaa72bc74114b5 0x129c1ce4e598286 0xc8c6894e5b8922) (w 0x7dc0fd85209a27 0xb8417387129cbb 0x251448888fa9cbf 0x16e45a24e61924e)) (q (w 0x9dc13c8b1c9cc7 0x2ae62678ab89ccb 0x2d6a733c3591515 0x1b0c0324b5b8702) (w 0x1b0e0a8833880cb 0x39a632184cb0cb5 0x39ae59685d91bdd 0xa8a56cc14315b1)))) (q (q (q (w 0x1840de4e6d8c22 0x249c5038b5a9cdf 0x39c6145833a96b7 0x2e6e55487c91735) (w 0x37da4cfc97f133d 0x39d62328e7386c2 0x1be273bc2e918a9 0x39ee6ba8e798d5a)) (q (w 0xa5273ec4c916b1 0x18146f64e7f82ce 0x209452987cd11f6 0x51446c4e81932a) (w 0x3a1621084f69d07 0x27bc2f0832b1271 0x1f3c49587e9104e 0x16e42c587cb140e))) (q (q (w 0x1c041d449ef8c82 0xc8c3414e878a3e 0xcea745c9451d13 0x4bc0c94c4b9896) (w 0x163c2c689c8825f 0x1a8e351833a9d1b 0x196c747c99715e1 0x3a4e52b8aee9d23)) (q (w 0x179a4f7c9ef16c9 0x1f346f64e95883a 0x2bbc74988250c0a 0xa3274bc3810b72) (w 0x28f40de4e9982e2 0xd642324a3d8676 0x3a76013818e9d37 0x19f274fc0bb14cd)))))) (q (q (q (q (q (w 0x9dc1464ea196b2 0x3a962e1867c9d47 0x284a12ac01704a9 0x29a2753c0c506b2) (w 0x132c62d46d18da2 0x11da754c35918b7 0x3ab61c08eab8892 0x6f2757c53b0371)) (q (w 0x10b2758c16d0482 0xd842914c0b9816 0xf6c27f4eb382e6 0x1ff275ac41b0762) (w 0x3146e647fd98a2 0x3ade18e88049b9b 0x179275cc2850585 0x1841d84ebb8b7e))) (q (q (w 0x3afe10c81ba9d7b 0xcca760c2c71241 0x13245db4ec3849a 0x1972762c4fb09fa) (w 0x2724763c64505ca 0x3b2e2e0870c9d93 0xcca766c2df0cf5 0x16e44b54ecf8492)) (q (w 0x17940fa85de9da3 0x35860a88d609da7 0x1c5638a879f09ad 0x133427f479f87b6) (w 0xc8418e87109dab 0x3b665b489389daf 0xf2276dc4431bfd 0x13a46804edd87f6)))) (q (q (q (w 0x1bec0ce4edf8d22 0x8dc7058e0e9dc3 0x52c65c8a090482 0x3802771c32314b6) (w 0x2f5c5fc4ee581b2 0x3ba62ff853e9dcf 0x2722775c5b915de 0x1cac1794eed87ee)) (q (w 0x7ec2f34eef8d66 0x3bce1ac8aec9de3 0x2bc44bdc35912f5 0x3bde1cd85549deb) (w 0x3be602680f30219 0x11dc77dc03b0191 0x1ffc493844316ea 0x3c45394efd8c5e))) (q (q (w 0x3c063568ed69dff 0x11ea781c1f70e21 0x3c1666886af0712 0xd943a58ed70d05) (w 0x3c263468a1a9e0f 0x30ce1af8c3308c1 0x2652785c4b90fed 0x3c3e23b8f0d87f6)) (q (w 0x3c4649384431bed 0x2be2789c3c709ad 0x382c27d83f5098e 0x3c5622184fd08ee) (w 0x1fda78bc5990cb9 0x84c0cf4f198c8e 0x371a78dc1b9037a 0xc646774f1d99a2))))) (q (q (q (q (w 0x3c8601e81b89e3f 0x3c8e18386911765 0x19f2792c1950aa1 0x34f2793c6790c7e) (w 0x191432e4d3d8d1a 0x6ec0ef819e9e53 0x5f678d8e0302fa 0xfec1e486fb1e35)) (q (w 0x16e44404f2b8a76 0x1bd4377817c9e5b 0x6ea377c6a50d5a 0x6f2701c1b91c06) (w 0xe8c6584f2f83ee 0x2bbc6824f318026 0x3cd629d86829e67 0x272279bc53b1e35))) (q (q (w 0x272279cc99507f6 0x1bec79b4f3b870e 0x22060dc83c91102 0x3cde17381750529) (w 0x1a0434184b91db9 0x282a76ec6ad1dae 0x87479c4f3d865a 0xbb479cc99516f2)) (q (w 0x15244274f3f8996 0x35444d54f41928a 0x1ffc66e84b91e82 0x3b5a7a0c3590c5e) (w 0xbac78b4f439d62 0x1c541fd8e889e2f 0x11dc1ed8945111a 0x110c31787ff124e)))) (q (q (q (w 0x2ac20c838c9e8b 0xf2457c86af0ea6 0x25144ca864107f6 0x3d047a284198076) (w 0x249c23b846307b6 0xd641b08b750ffe 0x18bc400897f08ca 0x12a45d74f418886)) (q (w 0x145444a82af1e46 0x220c2548a98975f 0x145466e884d175e 0x364182880c975f) (w 0x132c20c4f23855e 0x11dc5ba8f41175e 0xf6c26287ff124e 0x11941ac836108c6))) (q (q (w 0x110c317880112fe 0xe3429b87f68833 0x25141e384b91772 0x1d0c3ce84d7078f) (w 0xd9405587450e8e 0x11dc01d83db1962 0x12e42a44743924e 0x1bac37b817c8f3b)) (q (w 0x67a5d7c70b15f2 0x5f27a0c1b70a76 0xe045d74f458df6 0x5f27a3c37d0746) (w 0x1bc453d83a30702 0x390a7a4c3c90df6 0xd6c00980191d5e 0x132c4ca83fb1e92))))))) (q (q (q (q (q (q (w 0x3d3607a8cb09e97 0x14443b586eb1e89 0x12e47a387428a23 0x11dc01d83db1aa2) (w 0x1c1c5ba888d124e 0x110c31787ff1016 0x67c1e38f3a8dd7 0x1af437a870d0e12)) (q (w 0x2f8c1208c510eaa 0x6f40dc8213111a 0xc1ad80130032 0x251440587070dd6) (w 0x249c23b803b07b6 0x2dd4221862f0ffe 0x251440587071e96 0x249c23b803b07b6))) (q (q (w 0x2dd4221862f0ffe 0x1fdc25c8bae878f 0x144637780ab0a22 0x1bae1ad837d14cd) (w 0x25fc23183c708c9 0x1064221862f1002 0x1bc429c8e02878f 0x2ac25c874d0fee)) (q (w 0xf6c6588a7b06ca 0xc1c44f45398076 0x1a6447b46ef86a2 0xabc0b186ef0d22) (w 0xc1c34789c28ddf 0x1bbc46e88e511c2 0x220412784288ddf 0x12a443e4429837a)))) (q (q (q (w 0x10a4377c6ef1106 0x14ec5dc870b0ee6 0x640de81b9046a 0x251440587070a72) (w 0xf6c26288070f02 0xe1c1c08b750076 0x18bc3ff892708ee 0x14dc5dc44298886)) (q (w 0x29ec05584b90fee 0xe1c21480131e62 0xec1ed89450702 0x18bc3ff892708ee) (w 0x5f2055cb750886 0x1d143a686f30de2 0x167c2ef417d86ca 0x36141fd86ef048a))) (q (q (w 0x1be43bc8755071a 0x6f478d82350dea 0x14420bec17d0032 0x110c0be835b06fa) (w 0x1e0440587070ffe 0xf6c262862f100e 0x3d4798417d8076 0xec1ed80ab02fa)) (q (w 0x18bc3ff892708ee 0xd42055cb750886 0xe320bec3070d22 0x1d4c1ad80191d5e) (w 0x26541fd8af91e92 0xec4a2880b0e0e 0x18bc3ff892708ee 0x132c1ed8b750886))))) (q (q (q (q (w 0x3c3453d44298156 0x132c21480130746 0x337442683c70156 0x118c23283db128a) (w 0x249c23b880112fe 0x1064221862f0ffe 0xf1e3578edc8157 0xfec27e832f0d05)) (q (w 0x2f8c11b89c907ea 0xe1c0cc89c8865f 0x10a66ae870c8833 0x1442197c241065d) (w 0x23ec1ad837d0746 0xec1ed89270886 0x1d041978a5a8a23 0xf6c2638809131a))) (q (q (w 0x2514221892708ee 0x2234317880b0ffe 0x371c07a86ae865f 0x4fc79145378076) (w 0x11dc29b83f509fa 0x14542628443124e 0x263466e884d10f2 0x2dd431787ff1012)) (q (w 0x14e60ab8f228a6f 0x14de19783610a6d 0x1bbe23b803b1e99 0x390a379c157068d) (w 0xc6434183fb0a76 0x6f40dc82350de6 0xabc37780130032 0x11dc01d884d060a)))) (q (q (q (w 0x1444493894510f2 0x2dd466e832f0a6e 0x249c23b880b0e0e 0xf6c221862f0ffe) (w 0x118c23280ab098e 0x110c317880112fe 0xcbe3578dc68157 0x144633b8aa70695)) (q (w 0x19ec59885890a31 0x79600781e48a33 0x14de00780150379 0x1bdc78d83231e69) (w 0x6e411b82410e1a 0xec00780150a6e 0x22345f186ef8192 0x202c38380ab19ba))) (q (q (w 0x249c23b803b128a 0x2dd4221862f0ffe 0x1a441578a228de7 0x3c6a384c895109a) (w 0x3cac4ca47438dea 0xec44f84d30996 0x3bf400780150372 0x249c23b82850156)) (q (w 0x1c1c3ff89450886 0x33745ba862f1016 0x3bf429b82350e12 0xa1437980ab19ba) (w 0x1bce317880b0e0e 0x1c261fa83fb0bbd 0x25fc23083a31355 0x1ffc49384771002)))))) (q (q (q (q (q (w 0x8e438647538886 0x1dae00b8efa8473 0x25fc493846108ee 0x18bc5ba88010ffe) (w 0xa140558cdd0886 0xb9c14a46f38de6 0x3d41e3477382d2 0x6f41958a0a8ef3)) (q (w 0x4c00c8291052a 0xf6c3b987791103 0x202c35f870708ca 0xec4a2880112fe) (w 0x18bc3ff892708ee 0x1de64258b750886 0xb9c0db821b0e19 0xc8c19986830516))) (q (q (w 0x2fc57d86ad18a2 0x1de423148e5818e 0x202c383874111ca 0x11dc01d880112fe) (w 0x212c5ba8443124e 0x18bc3ff894517c6 0xf6c44083c68ef3 0x213a1e3c4650ee6)) (q (w 0x1de63798cdd0ef2 0x21ec5f1803b0ddd 0x1c1c3798cdd0156 0x249c23b89451016) (w 0x2dd4221862f0ffe 0x5a40f982948ddf 0x220441d870c9103 0x2ebe32383c89357)))) (q (q (q (w 0x3576341868107f6 0x6f43038e5d1e61 0x1c340b48291052a 0x2fc44d58d5d064e) (w 0x3abe0fa81bc9357 0x202c35f87071355 0x11941ed8945122a 0x2bec400897f08c6)) (q (w 0x249c23b803b0d5e 0x2dd4221862f0ffe 0xcac3898d5c9357 0xfec38a4edd846e) (w 0x3bee34086830c8e 0xe8c1c0819f0375 0x1c343a586f706ca 0x3b7477d83211dae))) (q (q (w 0x3d44d54edd97c6 0x2bbc78d4f2396ea 0x352438688ad0dee 0x9dc16f81f30426) (w 0x6e445388a90c06 0xf1c1488295037a 0xc0b783610026 0x118c23284c51e46)) (q (w 0x25fc40586bf0e0e 0x249c23b803b1002 0x1ffc4a28b750886 0x170445640038c5e) (w 0xc9c54486831a92 0x5a4454870d0422 0xbca795c4e902e2 0x2454292879503f6))))) (q (q (q (q (w 0xa341938a0a9e6b 0x3cee39682f30e1a 0x10f434685a10bf1 0x90c1228835115a) (w 0x77c2db8f41046a 0xb7c6a488ac9e83 0xf7c1eb828d0bbe 0x2ee433e84d70c06)) (q (w 0x3cd44548f3b1e82 0x200422f8bf11e56 0x1e0440586bf0e0e 0x249c23b803b100e) (w 0x25143298b750886 0x13a4396862f0ffe 0x3cd62e685548e5b 0x3c6c1c084a91141))) (q (q (w 0x1cb43a98bf11e56 0x11dc01d880b0e0e 0x25145ba8443124e 0x2392396c62f0ffe) (w 0x1d04396875397c6 0x2bec4a2880b0e0e 0x1a9437a8d7b0f46 0x249c23b803b017e)) (q (w 0x2dd4221862f0ffe 0x3c62396c003018e 0xd641aa86eb1c62 0x229a472c0bf0886) (w 0x1bbc001872d0ea6 0x202c38387410ef2 0x249c23b803b128a 0x2dd4221862f0ffe)))) (q (q (q (w 0x1bbe37988788007 0x1cd414a81fb0b39 0x337442646f382e2 0x225c6a4889a8e5b) (w 0x1bd4577819e8ea7 0x7cc10986bd0ea6 0x6e4301827705be 0x4c1488295037a)) (q (w 0x1c1c791816f06c2 0xec4a2880b0d7e 0x2dd43ff892708ee 0x110c23184c508ca) (w 0x1af6317880112fe 0x1de628a84a91625 0x118455a8dbb0f29 0x24544bf84430ef2))) (q (q (w 0x1de6348862f1002 0x36ee18684e90ea5 0xf541ee8d051776 0x31c47283650786) (w 0x2eee6bd874d017e 0x1a0a3a9c30d0ea5 0x2fc438683270b82 0x2eec23084c50ea6)) (q (w 0x20044bf81690512 0x1de457d88070f02 0xec05f80c7128a 0x18bc3ff892708ee) (w 0x3c6a718cb750886 0x3cca78cc3a30702 0x3c641b28dbb0786 0x202c3838bbb0c06)))))))) (q (q (q (q (q (q (q (w 0x1de43a688070f02 0x31c35286f5128a 0x11dc01d8d7b017e 0x110c31787ff124e) (w 0xf7c26b4bbb96ea 0x67c29d8b671772 0x3cec0ef8245036e 0x1184262875317e2)) (q (w 0x1c1c3bc8e311776 0x20044bf880b0d7e 0x194c4038781128a 0x35ec3d18afb0652) (w 0xec06386a50dea 0x18bc3ff892708ee 0x1af405f8b750886 0x1af61ac8b4c89af))) (q (q (w 0x1bbc00184d70e59 0xa4413c89aa8007 0x202c35f817106c2 0x20044bf844308ca) (w 0xc44a44d78c5e 0x1c1c76e88b08007 0x2dd449384770076 0x110c231846507b6)) (q (w 0x1ffc4a2880112fe 0x18bc40586bf051e 0x132c1728f388ea7 0x26ac13c828f0ea6) (w 0x1afc0b7817102d2 0xf6c49384771016 0x25fc221846308ca 0x18bc3ff89451002)))) (q (q (q (w 0xf1c79f88b08ea7 0xa4414a827904ee 0x202c35f87070ea6 0x249c23b803b128a) (w 0x11941ed8b750ffe 0x20044bf844308c6 0x265417947538c5e 0x1bdc3958f1b0a76)) (q (w 0x84c440870d0d66 0xa540dc81bd04ee 0x1c1c0b780130522 0xec4a2880b0d7e) (w 0x2dd43ff892708ee 0x20044bf844308ca 0xca479187798c5e 0x132c25d47538ea6))) (q (q (w 0x37fc09b83fb15f2 0x227c3208b79132a 0x1d4c06380bf15f6 0x249c23b803b1002) (w 0x1ffc4a28b750886 0xe00186ef0c5e 0x1c3420c86f71e35 0x4d427e44198372)) (q (w 0x14ec60686830ddf 0x1bba3a9c8fd11f6 0x1c3c377cd5d07ea 0x1d4c78d86f50df6) (w 0x2fc420c82450486 0x11845ea883b099a 0x5c00a85370372 0x202c3838efd001e))))) (q (q (q (q (w 0x20244c6880112fe 0x249c23b803b128a 0x2dd422186290ffe 0x2ae0018cdd0156) (w 0x106647e88fb14f5 0x14de32482c70d01 0x6ec76b821b0d05 0x1ccc1d1883b05e6)) (q (w 0x371c721871b1392 0x14dc26784cd098e 0xdf4783872e8747 0x106429b83a307f6) (w 0x5a44d58279051e 0x202c35f870702de 0x2dd449384770076 0x135c26684c708ca))) (q (q (w 0x25fc2218463099e 0x18a43ff89451002 0xf1c3bc89aa8747 0x118c1d1829104f2) (w 0x25fc40586bf0e0e 0x11dc01d89451002 0x110c31487ff124e 0x1bbc6e343a396ea)) (q (w 0xf546ae43c7899a 0x118427d84f7026a 0x25fc1d18d7b078e 0x2514404898d1002) (w 0x1ffc49384770076 0x2ac5ba84430c52 0xfd427e40038006 0xe8e38d876c8157)))) (q (q (q (w 0x22321e3c37d0702 0x8ec3864419861a 0x132c57c44d7848a 0x90c11c46ef89a6) (w 0x90e27488dc8473 0x1cbe2d0856d0a65 0x8e410980650371 0x3a8a11ccafb0e1a)) (q (w 0xc7c386475385ca 0xf0c789476d8636 0x2c7411c81b68ef3 0xf2437d819e8473) (w 0x32c2440c37d0702 0x26ae231846507b6 0x2eb25a6c2af0555 0x1a345d6c2df1cfe))) (q (q (w 0x270a5ddc5a11a92 0x1baa5d6c5a1175a 0x3c82375c3550706 0x32c607b847b006a) (w 0x33761c180510759 0x226a6a4c6130a55 0x14aa6ddc8950d1a 0x3c1d84e318aae)) (q (w 0x3a8e2d6818e9cff 0x39fa718c5131c61 0x6ac0014e7f87ae 0x2f660fb8bd88007) (w 0x166a76ec2af1099 0x8d40db4efd83f6 0x3c4e12685e69e0f 0x24ac40a8b550cc9)))))) (q (q (q (q (q (w 0x28160628a0496ab 0x162c3148b551001 0x259e4b38df896ab 0x15bc0c085a50a59) (w 0x3c8601883ae9e33 0x27746ce864d1b1d 0x26ec12b8abd04c6 0x21326c7c30702fa)) (q (w 0x3cae43c8f23818a 0x1992799cc231ae9 0x180c146466585d2 0x9242c785e69e73) (w 0x3cfe03b88369e77 0x34aa657c575195d 0xb9c3884f418aba 0x3144414f4585c2))) (q (q (w 0x3ce432f4f4790ae 0x11ee1c1847a9e73 0x22227a4c50f0a45 0x21627a5c85d018a) (w 0x3d3e4428f4d818a 0x19e4044808b0b61 0x38044374f518262 0x3d4e2c585249c03)) (q (w 0x7b27aac1851e81 0x3d427abc25b04ce 0xa941558617030a 0x26345274f518626) (w 0x36a2527c6311012 0x263427d8f59827e 0x18a45c088090172 0x13cc313847308b2)))) (q (q (q (w 0x3c527adcb7501d2 0x2940638afb0296 0x3c5622184770076 0x32ba7aec0e916e9) (w 0x190c25d4caf830a 0x3d8600c89aa9ebf 0x1e3419a82470ed9 0x51e11e8f45028e)) (q (w 0x219211ec5bd0bc9 0xfd41e442478006 0x13f45eb8e0b19a2 0x21422dec1010186) (w 0x185c4de4f6381e2 0xa947a8817f011a 0x26f648382ab0262 0xffa6c7c6911b1d))) (q (q (w 0x273a51cc3071472 0x1fda4e7c4c50b12 0x98c0ee43c7878e 0x1fde0c28d9d0aea) (w 0x3b926cec1570e59 0x11642798b7501d2 0xd1a772c62708e6 0x46c18282ab0396)) (q (w 0x2de45ba831901d2 0x1cb400189571b3a 0x3d7470041cb848e 0xc313847308b2) (w 0x38046c7889e9c03 0x255c6ce8ee50396 0x364123872d0006 0x72e43c888d0e5a))))) (q (q (q (q (w 0x1aba4abc35b1c6d 0x19fa6cec0bd0186 0xf5c1d84e018b82 0x32473f8efa9c6f) (w 0xc8c323895708c2 0x2514400897f0a92 0x11dc01d880915be 0x38bc5ba80a51aaa)) (q (w 0x18a43ff89270886 0x12ba73fc1cb01fe 0x11cc22c8e7f09e6 0xf1a73fc39f0c4e) (w 0xf1e22186410996 0x2ea4772c3231df5 0x13cc7ac84fc9df7 0x11941ed83a11df6))) (q (q (w 0x11cc22c8e7f1702 0x2514400897f0c4e 0x110c23b8809131a 0x3a431487ff124e) (w 0x91c15981cb16ea 0x12a44474e7f81b2 0x39fc7a8c8951df7 0xb7c67e88969eb3)) (q (w 0x148c04b8f5d866e 0x47421585ff0276 0x1dd465285490646 0x371c3878e430dca) (w 0x4fc00a84fd07ea 0x131c6d480c908be 0x3d642798a4f099a 0x189c2398459014a)))) (q (q (q (w 0x245440586e90e82 0x2f8c404898d1002 0x11dc01d80e9128a 0x18a43ff89270886) (w 0xacc07f81cb16ea 0xcda04bce7f048e 0x17145ac8e191cba 0x3d72064c50f0d06)) (q (w 0x1a0c06485c51c32 0xfd47218ca50646 0x131c6d4813f09fa 0x11941ed8f5109e6) (w 0x11cc22c80971702 0x25fc40587410c4e 0x20244c68801122a 0xec074894517c6))) (q (q (w 0x1ffc493844308ee 0xacc0e58b750c52 0x25e06c8e7f048e 0x132c1e480c319a1) (w 0x72c5b7884c8193 0x143c6194097812e 0x34aa0e5c91512fe 0x191c38a4247830a)) (q (w 0x21e219bc38715de 0x7e41464097812e 0x26a679589a8994b 0x34ae34c868d1161) (w 0xf1a70cc2f10665 0xf1e1ac86eb04f2 0x1bba73fc5c10bc1 0x2fc06386ef95f6))))))) (q (q (q (q (q (q (w 0x21327acc46508c2 0x133c1e380f11ea2 0x3d643208edb0996 0xec4a2899507f6) (w 0x110c4bf892708ee 0x2fc0638a68878f 0x28ac2318d810a6e 0x265401d821d078e)) (q (w 0x24ac493894508ee 0x2dd440087ff12fe 0x110c3208b790c52 0xec479f43c7812e) (w 0x18c0ac83d70236 0x3fc19181471aba 0x1ffc4a2880b0e82 0x12a4314880915be))) (q (q (w 0xe045ae847694d3 0xfc4106808c96bb 0x223420c8edf0262 0x46c534807300ee) (w 0x38da0acc159098a 0xc8c0a38d5d00c6 0x12a44478159130e 0x1ab457d86af0d8a)) (q (w 0x2fc063803b0d4a 0x2b7c23284770172 0x1d044bf8927128a 0x20043ff880901d2) (w 0x110c3148b751016 0x227c07f80970006 0x55c6d44063878e 0x3c5405c8989111a)))) (q (q (q (w 0x25fc493898d08ca 0x20043ff880901d2 0x18c44a862916ea 0x110c239845901fe) (w 0x26a404b80030c4e 0x18e04b82850886 0x11dc4a283db1dc9 0x110c31487ff124e)) (q (w 0xe84404898d1972 0x18a43ff892708ee 0x2d6434141598886 0xb9c01b46c59dae) (w 0xf6c38a871b0d8a 0x1b163238548806f 0x340a01bc387006d 0xfd465c49a98d1e))) (q (q (w 0x144201bc0371c86 0x25140b186910832 0x5643ff8987111a 0x18c26280030c52) (w 0xe7c25783c7113e 0x566313847308b2 0x2f8c01b41639df6 0xde01d84c707b6)) (q (w 0x227c61e8d031135 0x358c2a74a69911a 0x15a449281a507e6 0xdec44788991c86) (w 0x371c10c8ee09a07 0x340c1c389df1dd6 0x33c0068a690bae 0x22340ab8da901ae))))) (q (q (q (q (w 0x11dc01d8037130e 0x249c5038945131a 0x2dd43ff880901d2 0x58c44a84c70c52) (w 0x110c239845902b2 0xf1c04b80030c4e 0xde396806307b6 0x357430181370ec9)) (q (w 0xd5471788e512ae 0x35ec4a280bf08c2 0x118c49384770076 0x1ab40a340638886) (w 0x27fc01d883d15f6 0x249c6d4847702aa 0x2e405f80c70e82 0x3d6c40587ff01d2))) (q (q (w 0x11643148b751702 0x110c04b862708e6 0x4dc5278986826f 0x18c44784a9112a) (w 0x2dd440087ff12fe 0x281442680030c52 0x21942218097006e 0xf5c1d440038006)) (q (w 0x159c6cf8550806f 0x25e5ab854c80c7 0x4de2b385511666 0x1ab20a3c7ef0bc9) (w 0x16f423b415981e6 0x110c54f898d1216 0xf1e0fd8be082c7 0x196c16385bd843a)))) (q (q (q (w 0x133c48489950cbe 0x3c452a472d8c82 0xd6402e87ba8ecb 0x23964ab84648f77) (w 0x2ea24ffc68916ed 0x1dfc5b24a0594ae 0x251440d872c8eff 0x133c231877d13ee)) (q (w 0x2dd62b38aea949f 0x22725c0c1811501 0x17342a64be18006 0x367e26e83d09a07) (w 0x76a6d4c14b1931 0x32717c25b0342 0x259c5784edb80da 0x51464c49678886))) (q (q (w 0x10041be8cde9dc3 0x2da62dc8b6899bf 0x7b23f8c3130fe1 0x2a040f64ee58b5a) (w 0x8841898d651716 0x197a540c1d903ba 0x12ac5f04d659d1e 0x19142cc8e249d1f)) (q (w 0x359408c82110c86 0x36415582df061e 0x35965948acc8233 0x389628a889b1582) (w 0x143c2cc89190e59 0x59c29185250bfe 0x1d6c28b88230232 0x206c71285d70d42)))))) (q (q (q (q (q (w 0x2bc43c187c313ee 0x2c4c44a84cf0886 0x3a3c28a889f111e 0x1a860398eda8233) (w 0xc3c0f6827d1919 0xd4c2c481168e5b 0x2254297852d099e 0x33f42558b9105be)) (q (w 0x110c44b8573030a 0x45e08c8be101b2 0xaaa67ec3410a59 0x884712c0d9061e) (w 0x154c35081dd03b2 0x45c4768573030a 0x2f842568be10232 0xe043bf8464822f))) (q (q (w 0x223c44c8b131136 0x1c0459641198886 0x76628783810a46 0x18c112806d03b5) (w 0x32340d1861b0a9a 0x22642b383130e5a 0x225444d842103b2 0x12ac239888f1626)) (q (w 0x27c45af406d9bb2 0x320429141d996da 0x59c0bf806c8e5b 0x1b65f081170fe2) (w 0x2bc23bfc5b70a99 0x1fac79d49f19302 0x2d7e3de89151966 0x2bc44c0c9811d09)))) (q (q (q (w 0x1b418989b896db 0x1b644b80d9022e 0x1a84540c1851501 0x1b42b985530d43) (w 0x2f84256811717c2 0x22344f7889a80db 0x22641c0889f1132 0x1a4c34b8117911e)) (q (w 0xaac182811693df 0x45c05c8118822f 0x2f844f789fb0af2 0x9640ea4117912e) (w 0x69400641198346 0x2e2c48380d3026e 0x20cc08c830f0556 0x226c426888d0f76))) (q (q (w 0x1a5c599889f111e 0x45c036856715d6 0x2c8a069c89717c2 0x16e474041178af2) (w 0x223c44d88990233 0x34c2584137913e 0x34e036847308b2 0x37bc1d485b715b9)) (q (w 0x6cc2c488990702 0x227c1ac82df0c42 0x281c3af87c31036 0x11943be878313ee) (w 0x1a4c447844306b2 0xa9c05c8e6d0af2 0x2b040d942598c22 0x27dc40d87830f86))))) (q (q (q (q (w 0x227c221835908ca 0x39b416f8259111e 0x34c30882a70172 0x116444b84b117c2) (w 0x11ea069c06d08e6 0xf242328d9d01e6 0x1f14493840113ee 0x149426984cb0f7a)) (q (w 0x2134560889b121e 0x1b41ac8443113e 0x96644780d302ce 0x225a23dce4b0f25) (w 0x9665f0811704b2 0x1ef426984cb1e21 0x148c39680f30186 0x2264287854519b2))) (q (q (w 0x59c1ac8443109a 0x1b4447889f0c42 0x225c5f0825901a6 0x1b422c84730962) (w 0x96668c8dd881a7 0x2e42a2c31303b1 0x281c3af8e6a8f77 0x338c232877d0f06)) (q (w 0xe0412c889b0f76 0x1a245ba88990a1e 0x116425883590886 0x34c0368be108e6) (w 0x14b2069c897111e 0x91c5ba86b10e52 0x91e0c285730a26 0x82c1f481170b65)))) (q (q (q (w 0xaac297852d0c22 0x6142b98b91054e 0x14b4014834084b3 0x46444d43418a5e) (w 0x4da08cc899113e 0x9641a0860f022e 0x116412381850ae6 0x18441a082a6822f)) (q (w 0x1a2408b42478c1e 0x61412389fb0962 0x11cc22c80d30ae6 0x129c069c06d17c2) (w 0xde4489411797c2 0x8946b18c7b0796 0x69449283970a9e 0x1b4426425980de))) (q (q (w 0x2c940b1881a8e53 0x226c56087bb959a 0x190426788970886 0x31341908908921f) (w 0x3cc07682e3128a 0x326453a87a90f4e 0x133c221815118e2 0xc144dc49138c82)) (q (w 0x1a5469d8a4f0172 0x22544878913111a 0x7b2487c443113e 0xa94155827d02fe) (w 0x243a4f7c30f124b 0x45c5f080d30afa 0x4e4775490f8e52 0x96444d86ad1132))))))))) (q (q (q (q (q (q (q (q (w 0x341088dd9005e 0x241c4e589ef1372 0x15f40d584590626 0x58c41487d10172) (w 0x2f406188950273 0x18846ec8258949f 0xdec6ba42598afa 0x10446e383c10df6)) (q (w 0x119427e8c8306a6 0x249c4bf87cf0f4e 0x32ca56ec78b0f1e 0x1df40bb8bf91dae) (w 0xd8423289f319c6 0x2b746b38df70e36 0x5442218e1f099a 0x226463181778a1e))) (q (q (w 0x34017806f04b2 0x225c18989071396 0x15f40d5844308b2 0x293c44a81510ca6) (w 0x59c05c89ce84b3 0x26e4287867519f2 0xc1c46f860d1cda 0x254c4538b750c7a)) (q (w 0x30c09c495391ba 0xc645ef4139817a 0x26ec2628349027e 0x18345cf867704de) (w 0x2234183868b0c7a 0x9644a9857d0272 0x110c08b8729121e 0x45e5f080d30afa)))) (q (q (q (w 0x2e4409cc3bd0d61 0x15f44fd8185195e 0x164e2c8859284b3 0x614153861104b1) (w 0x2254489889e84b3 0x3312358c84d094e 0x1ca63fb806f00ea 0x229a487c259109e)) (q (w 0x272c6b947298e52 0x22c418287f7120e 0x53c6384913899e 0x1e44bf88330f52) (w 0x227c44687f708c6 0x1ca448980b90886 0x1ac448784a704b2 0x45c5f080d300da))) (q (q (w 0x3467487b480db 0x1b4540806f00ea 0x2f84069857d022e 0x137427383d080db) (w 0x34e5b5846080f3 0x34c4fb85ff0cc1 0x21e208bc58b08c2 0x17fc4ac406d80da)) (q (w 0x10043ac851684b3 0x19866a5846089bb 0x2272358c30d10f5 0x1b6001806d056a) (w 0x21e2377c37d0ddd 0xdd4536406d80da 0x1ed63af83ae8e53 0x154e2a9856f0d41))))) (q (q (q (q (w 0x12c22a2c0d90a89 0x1c8c68146a18afa 0x184c32687f783da 0x11941448522921f) (w 0x244e4bf89150ede 0x39fa4a9c3211c31 0x13c0864959847e 0x16dc2a749bb81e6)) (q (w 0x293e1c38cd4939f 0x1d92540ccd10791 0xe0c5334add8886 0x2dae00c8a129647) (w 0x110c25587651099 0x10aa626c89f17c2 0x39dc0364c8182a6 0x32be2218cba991b))) (q (q (w 0x371c28b89291215 0x25cc47d49299af6 0x39d265dc44306b2 0x1b6436b897f124e) (w 0x13340bb80490222 0x3cc2218e1f0356 0x54403680c51276 0x110c502417798c6)) (q (w 0xcc2a04a058702 0x313444a4cc5875a 0x33dc4114c4d991a 0x313444f4c8d86a6) (w 0x225434b888c989b 0x272266acc4d17c2 0x19f45f883270b7e 0x20a4671cad51212)))) (q (q (q (w 0x2a7c26984cb1256 0x3144858b4b0f16 0x132c4e44cf78c82 0x3c467b4d1989a6) (w 0x2ed616f8bb499ef 0x166a08bc359022d 0x31344464c199832 0x108457088fa989b)) (q (w 0x20a43208a9a95c3 0x8b43c58a9f1256 0x2a6e26780e91216 0x352e08d84ad1e7d) (w 0x23646b3c5bf1a09 0x52407b898b1aee 0x110c2568d4b03a6 0x31c0ab8641099e))) (q (q (w 0x2c926b9c0b9017e 0x110c32089950bb2 0x25143d484f7099e 0x37de231877d12fe) (w 0x313434a8a9b1135 0x352a70cccd517c2 0x2e409f8421084e 0x110c5a58c99045a)) (q (w 0x25146d1422d899e 0x4dc44b87a71996 0x110c1cf81171d0a 0x110c6fb4137899e) (w 0x4dc6b98427899e 0x330a09bc2bb045a 0x1b2116c5df06a6 0x2f846268695026e)))))) (q (q (q (q (q (w 0x226c70c884d19aa 0x227c5f08c4d0d2a 0x23ec2ff89789987 0x25e62dc8e970702) (w 0x25fc6a5c7a917c9 0x31422184cf08c6 0x1b4661889f1ae7 0x1bac7ac4cc399aa)) (q (w 0x25fc529847706fa 0x3dc41188250996 0x29545d4894901ea 0x10d621a83748dd7) (w 0x53402e82510d45 0x13dc2db8cc88d47 0x252632089950cb6 0x213252ac1430215))) (q (q (w 0x15cc31e4cc9895a 0x314221817699ab 0x21320bbc15100da 0x8bc5854df78956) (w 0x392e6fb88949c33 0x2f82735c1751391 0x133c08b4e759c96 0x3a3e13789489cff)) (q (w 0x3a3a706c5891c19 0x25fc3d489f71036 0x133c578877d128a 0x3134661889b0886) (w 0x3a3e2218e751cfe 0x16dc143c4cf050d 0x12b45ba88ba9db7 0x2dd442d4efb8576)))) (q (q (q (w 0x223a77dc2bb1df6 0x16e41434f11895a 0x2c2c1df8a1e850f 0x14541378edb0bf6) (w 0x39d478888510afa 0x330c62682bb1d1e 0xa1c42e457d97c2 0x3a3c77d8f110afa)) (q (w 0x2f846268cc31cea 0xd3c0f38e18850f 0x12c42bec15f16a2 0x11cc22c857904de) (w 0xe7c07f85150576 0x386667b889a943f 0x3862031c62100c5 0x2f846268cc3143e))) (q (q (w 0x22da50fc06d050e 0xaec2bc826f0afa 0x3a3e25388948afb 0x2f846268cc30afa) (w 0x223a2beca1f0a2a 0x33dc4704a1f943e 0x2f842be8a1f094e 0xa1c6b9806d050e)) (q (w 0x10443da428780da 0x76c2fd878f0092 0x1ed60b382928afb 0x24ac3d388291291) (w 0x25263c58927153e 0x287e22188fb1131 0x287c67bccc9111d 0xaec2678b751292))))) (q (q (q (q (w 0x31346618e4b04de 0x2dd408c494997c2 0x2f8462689490576 0x466001895f1986) (w 0x226c4268a9b026d 0x25245f08c4d00da 0x15f450c41198232 0x2d441a78227045e)) (q (w 0x22641c0826f02be 0x15cc5ba84b11c32 0x11cc22c839f112e 0x2f8462682bb1986) (w 0x1b408c80ff050e 0xa1e253888e826f 0x2f8409b857d912a 0x227c03681191ae6))) (q (q (w 0x4de0a2893a8233 0x273a4a4c3891be9 0x87c62c49cf86f6 0x20a409e868307f2) (w 0xf5c3c98a9f0dd2 0x110c64b8da91216 0xfe6191814b1792 0x118a50fc5d70d3d)) (q (w 0x3c723cfc4650f3e 0x110c232846306c2 0x3136124833a9537 0x334423b8bb70d81) (w 0x3cc07680131e62 0x27cc30382928d83 0x35ce274850a9987 0xfe662a82e707f1)))) (q (q (q (w 0x24a41d880350751 0x1cdc373813a9253 0x3d5c6a146e7823a 0x34fa180c3011512) (w 0x16841808c4f1eae 0x31471943018ade 0x284c7b082949a7f 0x1ce4509c9e512fe)) (q (w 0x35243394d438676 0x3bba6a4c5ab06d2 0x22526d4c2c703ee 0x4645f08df58d12) (w 0x392e03683f91c33 0x1084742845f1251 0x213c45684ad1142 0x249c3af87a71c96))) (q (q (w 0x1a1c345890b0f1e 0x1b470c811917c2 0xb9c5ac86849253 0xc8c5eb8bf11c16) (w 0x1e9c414814b18aa 0x1e3c4938a9f0f9e 0x170411f8b449db7 0xb9c17086ad0e22)) (q (w 0x226c77dcc5501ee 0x386408c8be10d0e 0x24a403680c7017e 0x4645f0868b111a) (w 0x1a2c725888c9253 0x2562725c11917c2 0x1abc38983611786 0x119427e8bb7082e))))))) (q (q (q (q (q (q (w 0x32cc3be87a70fd2 0x2f7c17382e1099a 0xc8c07b80f51c3e 0x1b4221814b18aa) (w 0x226c70c81190ca6 0x24a408c8be10d0e 0x2f84345888d1c96 0x24a60368d3f0232)) (q (w 0x1e9c4bf840111c9 0x387c21084fd0f52 0x24a444648e58886 0x24a65f081190d16) (w 0x25666378a8918cd 0xea4230841d0e29 0x39d270cc77d0eb2 0x2262725c06d018a))) (q (q (w 0x3c7615f8f1596ea 0x22641c08edb11f5 0x2f8415f8b750886 0x2134725806d1252) (w 0x2f82725c06d018a 0x3144268e4b1e22 0x13145dd4e4b80da 0x119423183531626)) (q (w 0x39d25ddc9e512fe 0x324a73ace4b1c66 0x32ec5848897098a 0x18f444c860d0702) (w 0x32ee44d857916ea 0x116465d82bf0961 0x2f84725892908e6 0xe7c73a84f30232)))) (q (q (q (w 0x29c16f83b69977 0x1e9c41486771536 0x2a7c32586bf12fe 0xf443c9878b124e) (w 0x25641bd839308ee 0x35a42d085a7112e 0x318c262893b0c42 0x324a1dbc5790886)) (q (w 0x225c1808d4918be 0x223c1db889902ee 0x318c26286530af2 0x24a465d8cf702a2) (w 0x392c73a811917c2 0x46644d844300da 0x25e47198f1d1099 0x392c4948be10886))) (q (q (w 0x1b5c08541198232 0x5de0798389158e 0x46467b8e4b1c65 0x18fc330411997c2) (w 0xc064bf89151226 0x13f21dbc0f114a9 0x2252330c5df0fde 0xd6418047ef8956)) (q (w 0x25e453443018a1e 0x2dd444c86530886 0x189c0d5894f109a 0x18f2489ccf71252) (w 0x131433b860d0d42 0x116418680f11696 0x13cc06280ff08e6 0x319401646a1911a))))) (q (q (q (q (w 0x295615d888c929f 0x16e464a46a18d42 0x335413188e90692 0x19dc306864d1bb2) (w 0x20a423184c5061a 0x2a7c4bf83010f9e 0x110c23b878b0f1e 0x1a842be8381018a)) (q (w 0x2234494891300da 0x2a12350c9291e2a 0x2954350491382ce 0x295611189dc8d43) (w 0x27b60b8835913d9 0x2ad24ccc99908c5 0x117c534c67b0b12 0x100c2854a85898a))) (q (q (w 0x2bac44c44098812 0x325601d8d6698bf 0x13144f8c9f109ed 0x55c44d8da70842) (w 0x317c44c84190abe 0x3c4405c8515057a 0x156444b4cbb8886 0x317c65d8d499132)) (q (w 0x12ac44a884d057a 0x17c5c74cbb909a 0x392e2118b969acf 0x392c4198bc11b71) (w 0x162416f86750c9a 0xaf40b88ab51986 0x1f0c3af87870d7e 0x330e1ac84650f06)))) (q (q (q (w 0x131409f830d0a21 0x21d42108e8509fa 0x1ea466188730abe 0x11943be897f128a) (w 0xaf462f844306b2 0x26042314cc39e22 0x352462f49818886 0x15ac4734d49857a)) (q (w 0x330c6a44db98abe 0x1a844268cbb0fde 0x23ec180878a9977 0x226a180c4431e22) (w 0x183420c88971706 0x225c2b5889a9987 0x25e4661863d1a93 0xaf422183011e22))) (q (q (w 0x27fa180ccbb109a 0x27fe30688950832 0x32ee4478571112d 0x2522180c3011119) (w 0x12c2661c4771772 0xac45c48a390a0a 0x110c5b64e4b9096 0x13140ab8da696db)) (q (w 0x220c442888916da 0xaac3058d0e9ceb 0x182e15e8e751472 0x221c0ecc35903b1) (w 0x377273ac55f1b72 0x1e3c48a875f0f9e 0x2a6423b850f0f16 0xe7c2218863110a)))))) (q (q (q (q (q (w 0x76444b48858702 0x110c3058e75110a 0x76615e84ab0c7a 0xaac68785271389) (w 0x221c4bc88888c17 0x76466385590c16 0xc3415e863d0886 0xaf44dc887883b3)) (q (w 0xc1c43c41d983b2 0x11cc22c8e4b03b2 0x14145d941d9873e 0x2b3a305c3070fc6) (w 0x2af40f6864d04fa 0x36606c8878910b 0x1a8467b81d9109a 0x7665a0888d0602))) (q (q (w 0x2c5a180c7811c39 0x3c409b49b9829e 0x7644e2c0c5026f 0x159469d88791533) (w 0x11cc22c84b10d16 0x2af627981d901fe 0x2b3e4f289150de5 0x34ea58bc14f00b5)) (q (w 0x11cc22c887918e6 0x330a5a0c4f301fe 0x16e42878eb31866 0x25fc48a8927128a) (w 0x1e9c44c889b1976 0x326427d80ed0f52 0x1f8c5d9813f098a 0x34ec258839f0ae2)))) (q (q (q (w 0x116443c82b1060e 0x13cc07f844308e6 0x2a64432868b1682 0x2af60ec86a1157a) (w 0x27b64f6860713e5 0x225c589888f02e2 0x36f25a0c0c50886 0x356c660852d09ca)) (q (w 0x12c45a085130b42 0x3fc23984591d1e 0x31ce432855f050a 0x242a65dce8f1681) (w 0x65459d4cc388f6 0x11dc0dc8cf786f6 0x1c7c39289270e06 0x6f437b84d69a1f))) (q (q (w 0x16dc2f14ddd9e36 0x2bec2a5858909ae 0xd6c1bd83a10cf6 0x25042328477098a) (w 0x1c1c4bf89270fea 0xb7c6ee86ff0dfa 0x343c1f1829504ee 0x3cc28985350886)) (q (w 0x3140308cc301da 0x6a449389da8bc7 0xdd423280070efa 0x59c2978a8306a6) (w 0x129c447889b0bc6 0x116465d8513112a 0x1a2c63980c50886 0x15942ac8b408bc7))))) (q (q (q (q (w 0x27b22f1c8650bc6 0x135a3fac17106b2 0x1afc0de83e304ee 0x1fd444749db8e0e) (w 0x37b4286852e93db 0x226c4ed85b902ce 0x3b45dd87cf15f6 0x1e3c1a9835b01e6)) (q (w 0x2d7466187930f16 0xe04062844308ee 0x37e25a0c88f00c2 0x3b0458e447b88f6) (w 0x16e40b485430d0a 0x1afc4ed87cf1052 0x1e4c3c78a9f1a92 0x2bec44b84771682))) (q (q (w 0x3cc1c08b9d06b6 0x223c030847b01da 0x27b444c8443018a 0x31422188951d1e) (w 0x330a2f1c8650bc6 0xac443c468581e2 0x35fc2828a3893b7 0x1a2c05c88790562)) (q (w 0x5f412e888493db 0x1a120bec30702ca 0x34ec305817d03a2 0x12c44f688790562) (w 0x3fc23984591d1e 0x2af443285e30d16 0x4da0bec1d90d42 0x21e41838d110172)))) (q (q (q (w 0x2a640be81d90c22 0x7444ff817c83a3 0x1afc3e1873482fb 0x1cd20e8c7870f06) (w 0x19ec35f89150b12 0x11e426287930f16 0x118a0ecc4431696 0x41436045e383a2)) (q (w 0x1e4c35f82948c17 0x5c40ec890b05be 0xa54500873483b3 0x1934104812e8d0b) (w 0x3102097cb310cf6 0x36ac5eb804d082e 0x110c0878c9909fa 0x1e9c3c986e10186))) (q (q (w 0x2232350c90b124e 0x172c2a7417d82fa 0x22161bc83c08d83 0x238a4f6c5cb0bf5) (w 0x5f45f049ff8952 0x28e63848e4282fb 0x1a042e085bf04b1 0x14ba12ccbf10d06)) (q (w 0x17f254cc52b1d46 0x9ac1b483d1085e 0x76a1b4c52b0c96 0x184c1b44abd84c6) (w 0xda62d08b83189e 0x3baa5a0c7a909ed 0x1cd25ddca07128a 0x25fc48a846317b6)))))))) (q (q (q (q (q (q (w 0x25c2a84bdb93ca 0x31060d58eb8812f 0x2cfa639c00b0351 0x15b41b44cbb81e2) (w 0x17d42e682fa86d3 0x35fe627826a9a1f 0x27b2360c3930d81 0x169c2fe49ed885e)) (q (w 0x1c8c2e8854c9c97 0x192c32683d103da 0xb045754e758c1a 0x217a751c4ad15d7) (w 0x28445ee49ff93fe 0x3ace2e685cb03da 0x27b438381951e0d 0x148450887c70d82))) (q (q (w 0xb4309850d0cee 0x3ace2c485a91d66 0x19d450886131bad 0x212c0b88eb30cf6) (w 0xe4c6334dd7895a 0xe4e325866b07a2 0x19ae4af8dd71139 0xe4a633c4df0ced)) (q (w 0x17340f643938c1a 0x16a4309864d005a 0x13140788c989baf 0x5442218dd70cee) (w 0x16dc4b74eb382fa 0x1314309863f005a 0x544759867b0cea 0x3d1c7194eb382fa)))) (q (q (q (w 0x5f407f84a71d66 0x19ec1c986769d73 0x54463184c513d2 0x27a6062817d0886) (w 0xe4e2d3839316ed 0x17cc27284db18d1 0x238c21c83930cf6 0x19ac75c888b13d2)) (q (w 0x10e62d481ec8727 0x22fa1c9c393111d 0x237226dc55f0ac2 0x12b425388591d66) (w 0xe4e26d839311d6 0x263423b80ab1535 0x1c7c393892713ee 0x5c406282951276))) (q (q (w 0x38cc0be466b8886 0x5f41948ea293d3 0x54433544db89b6 0x1c9c36f83b68cd7) (w 0x5c40be80c5052a 0x2dde62a817c9537 0x31544ff4c6985be 0x5f426d888b1536)) (q (w 0x38cc42c44db85be 0x23ac2568f4f13ff 0x223c0be839309b6 0x296c10f86e68727) (w 0x314438886e3168a 0x2f2407b86ad000a 0x52c1fc82e705c2 0x2fc063832318aa))))) (q (q (q (q (w 0xe4c3438be0843f 0x136e16f8c548727 0xb02110c2210be9 0x54463146e392ba) (w 0x87c23146e7818a 0x257622187c513ee 0x1bca4e2c9c510b1 0x1afc3e18f050fb6)) (q (w 0x26643c3878304f2 0x27cc1af836108c6 0x31422181710a1e 0x143c4ae85208de7) (w 0x131444b81711132 0x1a1c33a86770b12 0x12b4160495d82fa 0xca44ae860d0c7a))) (q (q (w 0x22524aec68702fa 0x2a6e062884d0952 0x19dc2c484c50bc6 0x18f25f0c6870cea) (w 0x2f8412146e38dc6 0x2574371860d0cee 0xca4221888f0aee 0x90e343839302fa)) (q (w 0x1c1c4a28f431ab9 0x3cc66881030d5a 0xd7c3d987a7017a 0x318c64c898b06c2) (w 0x162426280d309f6 0x54422186750cee 0xb2c13d40d382fa 0x1dbc4a280051aba)))) (q (q (q (w 0x30c0798cd10396 0x262c3d487a7017a 0x110c27d8c631932 0x90c43c40058a1e) (w 0x16243e18ce68397 0x5c414a8dd50e4a 0x9ee2e785f28487 0x90a110c22b0441)) (q (w 0x225c22188991536 0x15dc63486e30c1a 0xe4c0be8329111e 0x72e0e582df0d0e) (w 0x21e2121c9b31415 0x1e2c73941cb8396 0x27cc70f80f3099a 0x54449d86e717b6))) (q (q (w 0x5c40be8443018a 0x2fe467342cb8a1e 0x266439284c70f86 0xb8411c82790522) (w 0x27cc1af836105ce 0x2ddc11cc50f02e2 0x1e2c3e58c2311fa 0x110c5ed81d90dfe)) (q (w 0x5f4165850f0ca6 0x175c0be821f0597 0x2c74628822892bb 0xf8c17082790d5a) (w 0x1f1c35f82950ee6 0x131433d858919ce 0x27cc1b086530de6 0x5c43c58cb10a1e)))))) (q (q (q (q (q (w 0x110c0be8bdb0dfe 0x1bce254885e8453 0x238c45f85d70452 0x2a6e06286f28453) (w 0x22fc4ae88e30452 0x1ab46288b9a8453 0x3cc0768b59163a 0x24ec70f82e705c2)) (q (w 0xd7c1b081510cd6 0x143c221817113e6 0x118c2638bf892bb 0x27944bf89150e6a) (w 0x23f401d82390dfe 0x27cc1af865308ee 0xb9c287844302e2 0x9e43b1423982fa))) (q (q (w 0x1f3c14887d31846 0x1e2c3c786bf159e 0x2b3e28781710f26 0x194c567823918a9) (w 0x5c44f9835f06c2 0x5f44ae850f0886 0x2d645278bf88473 0xa543b9873505c2)) (q (w 0x1e2c26386bf122a 0x8e44858b4b0f26 0x194c22189f306be 0x87c287817102fa) (w 0x175c0be868d11c6 0x22fc4f486f28473 0x8e41148c6911c6 0x222c475839311e2)))) (q (q (q (w 0x31a44718a9b0396 0x22fc44582390452 0xe4c0e588f111d6 0x8a60ff85fc8397) (w 0x8e646b852d0772 0x37942b585131982 0xe4e2b585131982 0x18343078d711705)) (q (w 0xee62b586870b42 0x8e62b582390a55 0x5f41948f110581 0x1bce0e583b9198e) (w 0x8a646b82290a59 0x19d426f86130866 0x25762b685a10cf6 0x7fe46b81ff0a59))) (q (q (w 0x137c219827b07a1 0x235c3098c9309da 0x16844ae83151512 0x1bcc45f81cb0ada) (w 0x192c26f867884f7 0x13140a58c6292bb 0x1df2527c68d11c6 0x11944bec5b712fa)) (q (w 0x14ac29683531c2a 0x19e4309863f11ae 0x16844ae8433149e 0x5f422184db0ada) (w 0x87c445868d11c6 0x222c34688e302fa 0x238e0ca89ce8867 0x1bcc45f843304f5))))) (q (q (q (w 0x2d620e5c8650396 0x9ee340867d063a 0x17fc3248b591bd9 0x1f3c414877304f6) (w 0x2a7c26684c70d7e 0x23ec58487930f1e 0x1fd46dc84338702 0x5c43c246f38886)) (q (w 0x2a7c41485488f0b 0x375c507878492bb 0xa324e7c6870b12 0x371c35f872d0c0e) (w 0x33746f486af0f0e 0xd643ca875b0a2e 0x2fc063844302e2 0x2bc44be802c8e5b))) (q (q (w 0x19d426286130c7e 0x25f634389cf0cf6 0x18fc47d85171231 0x19dc493894515be) (w 0x149426287bd0f8a 0x5c40be84430f0a 0x32bc44c451786b2 0x145c2c4867b098a)) (q (w 0x1cb4173897d0a2f 0x1a1c2eb84430fea 0x145a3c2c89702fa 0x35240be872d05ce) (w 0x5f43c2855f0de6 0x5f426d86870bae 0xa2f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,20272816274002350965201963986140266521),(13,130868728892618215167950853),(14,846777897163235461),(15,8560118009301034123397),(22,9187550532977523703905),(27,12101482989454908506180),(34,8265100717857529208985),(45,10330361346455935025169),(49,616563963369094323334083297414),(50,21761550277852453192908804),(51,10330415389651463372805),(54,92914571714612),(60,15101305038),(63,1878051627853299732),(66,8412530502476195242009),(72,990910129817288885),(75,74357793388417197140197542),(76,1022576255403432186992226877477),(77,7047444454062500708488),(83,14094897806459651350560),(85,1585320400450543648),(86,14020088513049668231213),(89,12081062043),(100,2535531483601038758157806876155925),(102,1441220604597854240),(105,348491185633475581447658033883418955423769),(108,10268876852),(139,37783101282031965672456265),(140,92914571714625),(150,923346238124064922),(151,42540427936261848416067296963075571860),(155,436896998315204628),(156,5213203265182361028333447765467305),(163,1589832798251384880),(172,14942254526617757040644),(177,15827743312241110491157),(187,33249260460512247917215751),(190,139094060081216),(200,8117414157133011886213),(212,74357498236005667501834374),(214,911232080909486138256526188585),(217,114861087508179586625601596),(225,1121513419029667974),(226,37782916774043986845630496),(228,1153060608130326709),(229,626470504300618737756106563656),(232,12581165902558564524052),(233,1080973868241920017),(236,5192923286723293092522915545661460),(242,1333088032240345093),(244,8412562077158187901096),(254,130870204740245898366582796),(255,71335183677961894102442152),(262,1067474069577007252),(263,1481731012152557588),(271,29319661241965288960106517),(272,9445818463007429484711),(276,5192893616968946859784893688610984),(278,911199133069738041490151178309),(284,5192913425520880274340167749632168),(286,13577312601638340788271),(289,21542453299),(291,611612505554079163135789801636),(298,3099363781346339233798),(300,115465550363939856655564836),(305,106115355779241),(306,279803768023161506162335227924),(308,106115355779217),(309,132504104681649),(317,115456917242671316058251308),(323,16711950408),(331,10330505466592283009046),(332,89464680070542517336350758),(333,544758000333941088814342766726),(356,66526963793952),(357,23386847497473012020911357322219318870992803405844),(359,229256563884124),(362,9298023808193998979227),(363,8449455563656137965702),(365,106115020243097),(366,1108009767241474203),(375,1711436585461653596),(376,210014908588079),(378,4575067281746565644332),(381,139101174472878),(384,15680241429890661425200),(388,12953559214),(391,12685058222),(392,9445872508950931742893),(395,19647258394216945212899348),(407,29319882602901317951209476),(411,7748187511880635742045180684501063),(416,70126147164364328548991125),(433,11953868506667541897220),(436,77380587593330981982445756),(440,900799097895395409),(441,8560320698775009263749),(456,981902929958609095),(457,42540346781867051281195152295970898088),(458,8781695141208057897161),(465,3763586205431351590988),(469,141303956250688),(474,1711436585126035516),(475,1261055728781828116),(476,76473745681695617137934504),(483,4021678471983831351342),(484,224306412503116),(497,11363577184513824161817),(508,3579060210200840937494),(510,1022653937483565694363330273350),(511,9445872513898734166197),(512,1860048774350102601),(516,9445746396615621009568),(524,16980090944),(531,4612194978517433884692),(532,3763397025106856566790),(537,17115778054889605610585444085743820820),(538,72846082621492610465308804),(540,1139543212782207150),(550,14430150728),(551,41210692803473677302574517615045312660),(552,4868332964281059952614886513688712),(558,959367887847833774),(573,255041945254959759420305866760),(575,27808430103891370167156756),(577,1711436584052219964),(605,15385134047211947704346),(609,12544222866021097775172),(619,1783487578738401321),(621,103910358917173),(622,4169401057656271609924),(631,1139534415481462938),(648,945863570601529265620656783520),(651,42041886283445285032849997712650051625),(652,7221171720672784290419942993207364),(653,13134644792563942072388),(667,25636085819),(668,8412706195644597207193),(674,5192923311811972143683494210060356),(675,16711360596),(676,25636585537),(679,1071984270166769830),(681,76473450452694305189732505),(702,16710893640),(703,1657386790648406055),(713,37783101318059662709833774),(730,10920927384338228887560),(734,33551713172779043142451252),(746,77380144848956866029813934),(753,267425577257171169379289997332),(760,210014304886863),(773,153824247165828083992302204677557378539529),(793,1333140809469730852),(795,1121532109519233172),(811,106114751266832),(816,4169459615997507534880),(817,309521885785499986357414895657),(818,14020088505352482988085),(821,2048763556633712892469682668642329),(834,59156893428488453847937601113900220436),(848,20605326087138073562838464697930530837),(849,34154847921514998585786385),(850,216055242866692),(851,107605761626495690752827428),(852,1261096412188450836),(853,124521868339641412000743429),(854,222652312633348),(855,224851335888900),(856,1139514621653680180),(857,213858904293420),(858,15385147558008749203476),(859,7674638263316085088398),(860,3022969),(861,15385147558010427047996),(862,5192923292768438699446070352977961),(863,3547445),(864,8892375605649040023718),(865,11806353092076257017881),(866,25636331585),(868,3219725),(869,12101501001654058819601),(870,3318029),(871,12953329680),(872,63145550647117941295935112918241165316),(874,114859759342597481028755488),(877,3579060207452397240342),(879,3514649),(880,3547417),(881,5192913427031889808247387346174024),(882,3350811),(883,29319845709415372709863449),(884,3547423),(885,309511307094237514745936052277),(886,3252517),(887,2535531483601038735637059490332676),(888,3350821),(891,3252519),(893,3350823),(896,2924873),(897,3481897),(899,3547433),(900,1657386792527716423),(901,213861052039244),(902,217707194990636),(903,216060075294796),(904,222105241501740),(905,224854020571180),(906,4575224926977527496780),(908,1391629878721429524),(909,222657145061452),(910,27204004159657838140555282),(912,175926223011872),(913,1040433780048076967),(916,5111761501465225093730987721425028),(919,9335137994714801275044),(921,3350845),(922,107605761626495690282967060),(926,309519165702428369790305640480),(928,3547457),(929,118485651254114999571906566),(931,3252549),(932,1153060609606721724),(933,3318085),(935,10920927381589449711621),(937,1387177408666705956),(938,3318087),(942,3023177),(943,3481929),(944,12101573072442572193800),(945,213856219611140),(946,562997787680579609),(947,218259904036963),(948,89464237222577360865640473),(949,2619748435429958017045),(950,217707664891948),(951,1878068121400131634),(952,3219805),(953,11363487112520941248532),(955,3318097),(956,1567320846489067599),(957,3318109),(959,9076843046387410321519),(960,3481969),(964,1139548159779283125),(966,544971293066657824),(968,4169428079254237134886),(970,15385039458423552778281),(971,762589200042650530362150666244),(973,762589200042650530363560067078),(974,210012962775105),(975,841836706956646873289265365012),(976,4612194980714644938793),(978,77380587633869427754893516),(983,584377824689863841435209760933),(984,544968543817842708),(986,11363937476332505939988),(987,544971293200973856),(988,66524816048160),(989,170161456479584662488829514817657480298521),(991,4612122917624860950560),(992,3449189),(993,3481957),(996,2941225),(998,3449191),(999,3481959),(1002,14648255073431599628292),(1006,1080990366486618164),(1007,544971292261343264),(1008,14610325770565971460142),(1009,633901773084789919550507647136),(1015,16711360608),(1016,1139511872942538905),(1018,30528513261097222461005844),(1019,609139345669368582630597296297),(1020,193528878342176),(1021,990909030103941189),(1022,122113313990050585529098272),(1025,563017031751532604),(1026,210014103388219),(1030,564567155771016743521914978452),(1031,41210692803480024310732979352643043480),(1033,37783433282889047305846804),(1034,15385147566807594008612),(1039,99136086609449551411879961),(1040,3136320334185749331972),(1053,25635987503),(1058,126041880375618785197236244),(1078,22064667280066536146149396),(1088,222855504012178968678792224774),(1090,4706083592785844875715963922743428),(1129,614076294861681134167680811156),(1131,71335183677961894102401192),(1132,4501514517374382506016),(1137,1044962114592628775),(1138,2292152471877532973570451325468678),(1148,14020088513049064382509),(1149,1540287703248683081),(1150,1540287703248683087),(1151,1139548160517644476),(1152,8523404684932469547160),(1153,2892057),(1154,193520556703769),(1155,846777897163497605),(1156,25636610110),(1157,188022327517206),(1158,114860497212369227316109380),(1159,626473529050466816413817733289),(1160,25636266046),(1161,841869352861222881433045213204),(1162,3416421),(1163,3023205),(1164,115456917283210309908570156),(1165,154487222747158),(1166,3210048738393241862152),(1167,9076843046387410083975),(1168,11363577188362718978073),(1169,7121289988699581522068),(1170,6936804533563708219540),(1171,3383639),(1172,141298586280021),(1173,3416445),(1174,3121505),(1175,4612235516962065317968),(1176,4612235516962065317920),(1177,4612235513113774497824),(1178,106115557138606),(1179,1071984270166614182),(1180,1720442135448969278),(1181,3210116292387652419604),(1182,154487222845462),(1183,188022327238678),(1184,1531274456680013844),(1185,549501284329029680),(1186,3383679),(1187,3137917),(1188,31133160660864922755940356),(1189,37783433377477284535599152),(1190,188022327394329),(1191,115461603296707915851710561),(1192,23690330174),(1193,14094753691269427855407),(1194,9335174030110769250488),(1195,27203967239142594794635270),(1196,5192923330552536312854939442921641),(1197,65976335400984),(1198,23019339841),(1199,65977140707352),(1200,3137657),(1201,12101573072442572177416),(1202,2891897),(1203,31133566511758590756855830),(1204,1715907196182986784),(1205,1720563081526566937),(1206,33854018585810625662386222),(1207,549499634189041696),(1208,210562986934304),(1209,1544781406935744532),(1210,27716960318),(1211,549474892828344352),(1212,508963388580839497),(1213,13134536690778379984932),(1215,3416405),(1216,34155733486842574017208340),(1217,864775246732394560),(1218,106115288473640),(1219,101715093749800),(1220,101709120864280),(1221,3579082729299630407712),(1222,3514721),(1223,2892097),(1224,126035128889805808591347780),(1225,19647332235247982129446932),(1226,25636610158),(1227,3121493),(1228,27808430166953311500271636),(1229,1720563081526566934),(1230,1153060609606778941),(1231,1032513327947685111154065711186),(1232,23019339886),(1233,29319845709414273399390228),(1234,1062977070778040389),(1235,2892085),(1236,9335137974922450903193),(1237,6896266878942124277306173086023684),(1238,1873533183140954144),(1239,13490135124),(1240,10268344392),(1241,3137857),(1242,544971293200875552),(1243,495431697299800096),(1244,10330613552982870114321),(1245,10330568534578782437383),(1246,5132043907440586483128774136430740),(1247,1724940787072729168),(1248,1603349094087557156),(1249,9445872508951536042172),(1250,68914379978645565552107573),(1251,66526963695648),(1252,3320765255823988736044),(1253,103366442524819),(1254,959370087072440467),(1256,1153060609605738557),(1257,1265564827779727392),(1258,27808430103891370167140360),(1259,1603336997244919844),(1260,140754468692149),(1261,136902151184436),(1262,9445872497403912134830),(1263,210014305050686),(1264,101715093651496),(1265,105015844151461),(1266,3416373),(1267,9445872508950931939516),(1268,1139458540185002004),(1269,2793781),(1270,77380144830941916221218992),(1271,828761848916811924),(1272,30528956027997586780192841),(1273,30528992889958886600376340),(1274,1391648023012311072),(1275,3514709),(1276,9297843613625530097688),(1277,9445854497302006636713),(1278,72846340790327503502999688),(1279,68914379978640067859587092),(1280,1153060607592603709),(1281,29319845686892426971840520),(1282,4612149937023467724865),(1283,3383655),(1284,25636331582),(1285,25636094003),(1286,9335052421375286984858),(1288,16980353230),(1289,69288037731723697356571476103392280582),(1290,508967236401610800),(1291,70126220762169645747732615),(1292,1540287703248609305),(1293,1153060609606820021),(1294,1445689568803454996),(1295,1157561458710020209),(1296,72845197092194933510815880),(1297,9445872482560236716185),(1298,16020111946448387969286152),(1299,198092471764557110219083251720),(1300,15384967400829044949012),(1301,68727597662268),(1302,279804976653788186213557207060),(1303,208915598770236),(1304,5111763979158803083382923770331308),(1305,15200572027033648439366),(1306,136901613223960),(1307,1855518784765788192),(1308,7464206541237453882706492878544902),(1309,7121289990348647751840),(1310,19647258394221893753503752),(1311,1337604827483865120),(1312,1603340847750471748),(1313,8560320698775009566884),(1314,12101392913613734617113),(1315,180875501912134),(1316,1387154318989631508),(1317,138555311210671),(1318,1950085029682249736),(1320,277332120254960645426268086335),(1321,3449175),(1322,9445872497404113551537),(1323,210562315862086),(1324,10330505473189352775685),(1325,175928370536496),(1326,3449161),(1327,3579028678406580731912),(1328,29319845686892427106058248),(1329,3579028678406714949640),(1330,4464575992129231691817),(1331,3320765255821304053764),(1332,7221171720672784290375957158993961),(1333,95668719894569),(1334,76171182117838041390874820),(1335,623994324093810174514053849224),(1336,3449129),(1337,544953148775776276),(1338,4612235510914415558688),(1339,37783433305410893599178784),(1340,1855551774141546556),(1341,30226466255621554296102916),(1342,544961945942654984),(1343,187472571678790),(1344,27204041026120535947534340),(1345,9335097462319832735908),(1346,59155838735741774290433435736448770069),(1347,549501284194312233),(1348,16980091054),(1349,13134545706772720951337),(1350,549492487027671072),(1351,67076719509569),(1352,15385071001765033975876),(1353,109413085282471),(1354,202866405638224),(1355,210562987032656),(1356,626467786025566774630070681732),(1358,10920801280799883444249),(1359,3514711),(1360,14508622639543973983731720),(1361,1261055726567235604),(1362,3099287203109908037636),(1363,25637642431),(1364,10920927384338698674214),(1365,4612122915425703477313),(1366,97318054715526),(1367,208915598770268),(1368,9335160511064878760114),(1369,16711852118),(1370,13134568224770857803817),(1371,37782916796576829731733536),(1372,4612122914324849532953),(1373,3579082717203660242976),(1374,70124818818631641123307656),(1375,33854018585804027250196524),(1376,131956697178221),(1377,12987016787981905764384),(1378,1612349146651058246),(1379,15237506057473788264470),(1380,101716705206406),(1381,76473745654672370307825840),(1382,14020088513050473963612),(1384,16711852104),(1385,16710795336),(1386,14020088513050473570349),(1387,14020088513050473668653),(1388,391851654850486280),(1389,3800466176181677662233),(1390,562997787881906201),(1391,3514697),(1392,34155954870292205582041161),(1393,16711753812),(1394,16711868500),(1395,12101424440460527869977),(1396,1585329197751205905),(1397,633900564306715398694828834968),(1398,1032498819066746063026261762116),(1399,210014909112423),(1400,12544240884268099321929),(1401,136901614182452),(1402,77380144655277889709932689),(1403,11400650838089163833364),(1404,217709342736460),(1405,218254266122244),(1406,4612100396326377136148),(1407,227806659853984634505198206984),(1408,1873515038850056200),(1409,1711436585126035547),(1410,1531274456545517588),(1411,13909259409475521249300),(1412,414379000178720788),(1413,633901471333153050184327233708),(1414,197370525392999),(1415,9445602263833211363488),(1416,188022327517254),(1417,125357748035653),(1418,9445818460804647608401),(1419,10330613552982870097937),(1420,210019539697774),(1421,14020088513049064480837),(1422,31131979875570177766735876),(1423,34156139337732942207516704),(1424,1261061223655587848),(1425,222855504085979456873701720068),(1426,37783433354950489835978772),(1427,1711436585126035539),(1428,1603349094557589572),(1429,29319845686892427106353184),(1430,12101519022650443767878),(1431,1130506872711053460),(1432,77380587498732848476881044),(1433,1121528813870391480),(1434,851279296895164548),(1435,544979540276461636),(1436,828761849185280148),(1437,1121523316177813670),(1438,15975263202941212065817),(1439,27808430166941764950343700),(1440,228704928890960),(1441,3121509),(1442,60479649620016),(1443,14021128846212858519629),(1444,2810153),(1445,414379000178327572),(1446,7121289988698641997972),(1447,1062975421308764229),(1448,9445746381770670342318),(1449,9076870067985173766183),(1450,455616643811156765432519368796),(1451,131957435981998),(1452,4095641104608263618604),(1453,1860043276791914534),(1454,3800421137436625109000),(1455,59319091474278175443781248770931957822),(1456,1855545176266244144),(1457,1607847196761096240),(1458,1612350795918647366),(1459,1657386792527913008),(1460,1612356294147891270),(1461,126033652911562739270451205),(1462,34155881083315910743859273),(1463,66526292484121),(1464,188023132839958),(1465,66526292623382),(1466,1153058409308160169),(1468,8389599294),(1469,881479806750528373025441333284),(1470,9076843046387410583663),(1471,846777897162416149),(1472,9335097462319832473769),(1473,9445872513900143747260),(1474,1080990368634101844),(1475,31133418915284153847250952),(1476,77380587377133459514589332),(1477,1022420481855627428),(1478,1477288985042165768),(1479,12101573059248096681992),(1480,1022418282630906004),(1481,4612194984565083340848),(1482,8892371100950437871782),(1483,12101424440460393652241),(1484,12818817145),(1485,33249260523574189116170278),(1486,25692699261640218597556232),(1487,633901773785977887723682726069),(1488,8117414159882596286597),(1489,13208332683068834390054),(1490,14094452003978718593133),(1491,9076870068535266418886),(1492,25636610113),(1493,66524815949856),(1494,6247616059698279057990599152410644),(1495,224308627095628),(1496,125355601207437),(1497,633901773084911518939671339176),(1498,7121271971551084273725),(1499,1837530776884428881),(1500,25636487259),(1501,227056735281190),(1502,1711436585461653564),(1503,4464621025927622893593),(1504,106115355779088),(1505,37480722248671019093557292),(1506,15054128493344745799712),(1507,563003285909782560),(1508,436899197338763296),(1509,1841985993033531396),(1510,15090697706921468829704),(1511,1711436584052031547),(1512,1261054627055607827),(1513,7140101456226975225653219201122329),(1514,1531277205727518788),(1515,1585320401255964704),(1516,6004321182253853368238137487466502),(1517,69291202203601757821288934124799991828),(1518,1153060607593251003),(1519,3579082728198776291348),(1521,25636118587),(1522,193520556802073),(1523,4575211414528975290444),(1524,235851754373152),(1525,945897420524478472483735715920),(1526,99135643833552435346219033),(1527,12987016787981905797152),(1528,3129403),(1529,14647975849153043628057),(1530,66526963793945),(1531,14508622630536774728974344),(1532,37480832969667857997201452),(1533,188022327492633),(1534,9445602263833278414911),(1535,125357748953229),(1536,564567156693471051244407005344),(1537,1477288984572379144),(1538,3088713),(1539,33852284393686771224117264),(1540,13134568224769045602309),(1541,33853465129440271045066768),(1542,33853243727977340482420752),(1543,307042983687456031321362907180),(1544,178671847522308),(1545,25390246441303524251942918),(1546,33853944789827131569438764),(1547,2324523968508660645906),(1548,33853944789819433645621292),(1549,15385134053259932745778),(1550,30830929201458765682499590),(1551,1878069770868924493),(1552,1711436584052072507),(1553,1612345298024325127),(1554,1612345298225864751),(1555,10330559509787811454981),(1556,72544293960510362747142292),(1557,544994935452770340),(1558,841829755485587614731245502468),(1559,544953148775759880),(1560,544953148775776264),(1561,107606942186589563183054925),(1562,693272113813509267138646638617),(1563,1603340847884836932),(1564,563003285909766176),(1565,141304223629376),(1566,141295566585920),(1567,1603336998922854436),(1568,1116994422614433833),(1569,1612345298225651719),(1570,990910129817288852),(1571,77380587498735597255950484),(1572,1153060609606778989),(1573,3579082717203525926944),(1574,11806425149670160703520),(1575,9445872508951535780027),(1576,1819489987478298665),(1577,1950127362490720288),(1578,53330676514869),(1579,13208332681418425835527),(1580,115455736538452910642937900),(1581,1531292598890307652),(1582,1139540462862188716),(1583,1153058409375268966),(1584,13134536697922923634724),(1585,3579082728200118468628),(1586,25637544058),(1587,1153060609606770876),(1588,9334903734958759256117),(1589,9445602261634254364733),(1590,1139547611097309365),(1591,9076883578782177681577),(1592,1585335794821406752),(1593,74357498236005667501834387),(1594,9445602263833815416977),(1595,3579028655863706583048),(1596,138544975421525),(1597,131957436063918),(1598,37783101282034714451451940),(1599,13466573575556983988228),(1600,6815166954715201037145109479039009),(1601,108211847827261846859669536),(1602,12544240884268098854917),(1603,14020088513050138124341),(1604,544988887400448032),(1605,1585320400047513617),(1606,1724986965352947794),(1607,563012083076882480),(1608,9335178533710866424028),(1609,9445872513900143747292),(1610,279808000333450337330925813764),(1611,3579060207452061696022),(1612,3579082729299630096406),(1613,188024743452694),(1614,1603411766250586180),(1615,544997683828957216),(1616,1860043276791988297),(1617,13208377720165357969481),(1618,11363685274753373192237),(1619,34155954870292205112139808),(1620,34156213124709237045723168),(1621,250093207781356229803358027796),(1622,37782510945686459863269398),(1623,3800484193329906098249),(1624,103374078441400680801665031),(1625,1022572627924934011861240102956),(1626,8892375604550803300525),(1627,1153058409979633848),(1628,193520556703809),(1629,27808503967456346931142676),(1630,1062977070912282788),(1631,9445854497302611009720),(1632,1121526065091354820),(1633,3210116288539160379400),(1634,886464203846011348504621383687),(1635,9335174032860353700024),(1636,16711753752),(1637,1121527164602982497),(1638,1153058409308528824),(1639,210014909112399),(1640,1842020078028251140),(1641,846778190912226228570169745412),(1642,9445854497301805334697),(1643,161084493905996),(1644,31133566480230643780583444),(1645,12101573059248096747537),(1646,12101455965657785245703),(1647,4169356017811707207688),(1648,9445872506202488479932),(1649,945901042579129439504902488117),(1650,12544240884268099248148),(1651,1603340847884836900),(1652,12147925126),(1653,4612122917624860639254),(1654,67078330368062),(1655,68727597809726),(1656,633883637721715640168799756436),(1657,9224480049372071608498),(1658,4612194980714980483113),(1659,1121523316176773159),(1660,9335178538107838931125),(1661,193521630584849),(1662,574473397570472579475550011524),(1663,544975691784421384),(1664,1153060608667254977),(1665,74357830281905344559308966),(1666,30830486416546749686530052),(1667,71637304411861567680061588),(1668,1139548161390158005),(1669,30528992813381748808515604),(1670,990895282047778849),(1671,5192923329041194570895914067009712),(1672,9187347846801680384148),(1673,175926222913561),(1674,9335137996365948010660),(1675,71335183677961894706487477),(1676,37782363340203724858834988),(1677,70124818773587398310961287),(1678,1585329197751148561),(1679,193528878866529),(1680,563016481458937918),(1681,175926223011865),(1682,77380144848956864553558185),(1683,633895424932924320242417828000),(1684,138554573168781),(1685,1157557610485874752),(1686,9335178524913699397813),(1687,13577312605486161862673),(1688,1135039063399170237),(1689,13577312605486631624745),(1690,11363757335096190189604),(1691,5213205741062439599101694346436777),(1692,495449290693918752),(1693,9445854497302006735029),(1694,1139543212245655733),(1695,391859901187923993),(1696,1062977070777794597),(1697,1115152969557331727391555028498208809818406918),(1698,990898033041555609),(1699,1333157302144147464),(1701,228704928890905),(1702,126035018141776923609833493),(1703,9335174032860353724600),(1704,27716960321),(1705,8188272705),(1706,8389599297),(1707,9335174032860353716408),(1708,1139548160517439581),(1709,76473745654667421699965096),(1710,1837678659788922942),(1711,8560320698775009263765),(1712,96718677692073663508422681),(1713,131957436039345),(1714,940942028867029695485570678852),(1715,12101573059248096878609),(1716,77380587593334832286630057),(1717,8892371076208741654664),(1718,7261914757906635710466344683380773),(1719,563009333559468064),(1721,9445872500154973159584),(1722,108209708004949294739423238),(1723,563010433071095840),(1724,1139543212715376833),(1725,1842018980395655174),(1726,15385147560759206117436),(1727,77380587593330981445533873),(1728,14020088513049064284205),(1729,193520556646417),(1730,12027736547755672788998),(1731,34155733486834876428845064),(1732,13134536697925339783204),(1733,1603411766250586148),(1734,7121298999747529801873),(1735,76472859994754359898742944),(1736,69218825511269061470101669),(1737,9335097462319832539309),(1738,1585355586030764112),(1739,12101555048698482335814),(1740,210015110439015),(1741,12544348973408069525524),(1742,1842018978516606982),(1743,123709890871500),(1744,55616823422429918951276679),(1745,25637544061),(1746,8449599694789079015572),(1747,633901773527669423098173849748),(1748,4575080795294830805029),(1749,12987016787981436035104),(1750,1153060609606721597),(1751,9187541525228378890453),(1752,1130524467044843668),(1753,12839492372788973043793),(1754,945892588104166460805685567520),(1755,11806353092076122800153),(1757,141304223629408),(1758,954875284611965093),(1759,77380587593332632860598448),(1760,139104395829441),(1761,1477255999693332548),(1762,9224493560170953719986),(1763,1837521980522930254),(1764,633901773121805020831254225044),(1765,1153060608197435573),(1766,4464494909193460293657),(1767,11363649242107861958661),(1768,10920936384940078211079),(1769,1535760461839237140),(1771,626473529161147283604921704545),(1772,9335174032860353331369),(1773,12581143384562709635110),(1774,732894659174746258372007362566),(1775,31133566511758590756855849),(1776,1153060606586691772),(1777,995412079304810661),(1779,5132066196709777689115737057722552),(1781,12618036865012607426579),(1783,13208364209366677250121),(1784,933473288400235087857793441862),(1785,1540278906819649555),(1786,141304224751712),(1787,16711950360),(1788,12618036865013211799574),(1789,13134590742770001485897),(1790,462804790228361884578406481622531705978884),(1791,15385147574503101579341),(1792,1720442135448633391),(1793,732948758531360015135107252228),(1794,1715907196317302832),(1795,1022438075987951764),(1796,1261055728781828104),(1797,193520556679200),(1798,9445818460804647592017),(1799,240187571441019956135555612716),(1800,16712130662),(1801,131956831281231),(1802,8892402627796626940069),(1803,37480131907821365780660300),(1804,560805946011791250887820170135550737039428),(1805,2140029502325107515398),(1806,13577312605487772540976),(1807,3579078224600491098132),(1808,9445602264933595480209),(1809,11363649242107862130708),(1810,828761848916770969),(1811,71939646596761015184359593),(1812,3542193746401240399948),(1813,9445800424966601416864),(1814,207266130042959),(1815,72846340749790159054110855),(1816,1085497268072390852),(1817,391859901187694612),(1818,8560329705974398263431),(1819,12101482989454908489736),(1820,1585335794821406785),(1821,25301065790),(1822,963883583378350217),(1823,10920927384338698674184),(1824,9076870068535266394247),(1825,30830929165428868883472390),(1826,13577312601639481843760),(1827,1261048029516038161),(1828,10330559516384411435016),(1829,77380587593332631719747760),(1830,12101528030949210136644),(1831,12101951365465422241817),(1832,10921224632909221404697),(1833,13577366650333441073200),(1834,15385134050510213890067),(1835,238050777505840),(1836,66524815949849),(1837,1121520016099434630),(1838,1603336999258267693),(1839,1842007985816510510),(1840,1860043276791914558),(1841,508963389251788848),(1842,31131795439656287464644612),(1843,107598198429891477224464425),(1844,1711436585126027349),(1845,250091091644622525645818544165),(1846,1112492474403037348),(1847,10920801280799883427865),(1848,96716463884617087231197205),(1850,626473528533912943053329760425),(1851,68725986828341),(1852,162179173105668),(1853,886396201584064465941450244100),(1854,309518561313305554164793163820),(1855,37783101282034714451525705),(1856,563010433473765449),(1857,4501514517374382506009),(1858,1585329197751697481),(1859,32644723813294625893433412),(1860,25636487233),(1861,27716862017),(1862,34156176249234388490338350),(1863,16711753824),(1864,309521886043794948981476966473),(1865,4501514517373711433798),(1866,13577312604386918735920),(1867,549501283859095625),(1868,11363649245956354228265),(1869,12544240880419607224340),(1870,810742502202318997),(1871,222852783928994738480156295172),(1872,115456917242671316058193964),(1874,210014909030479),(1875,126034243319974085320417305),(1876,12544348975607361216585),(1877,188022595969094),(1878,1540287703517159497),(1879,10920963408737201324040),(1880,10920927390935567114248),(1882,106397573627091220791820296),(1883,210014103412795),(1885,1657386790648668208),(1886,12101424440460393652249),(1887,10920756244804012417032),(1889,11806425149670295044137),(1890,15054128499942889365536),(1891,1711436585125765173),(1892,7707625167041774001019491640000556),(1893,1783487582295244844),(1894,1153060608667254845),(1895,11806425149670295044141),(1896,14094852765515978039321),(1897,1657386792661942317),(1898,12986944723789992796192),(1899,222105711403052),(1900,115465624150921100168577086),(1902,106115288703000),(1903,139104060448961),(1904,3579082729299630039062),(1905,945892587292509713864809988137),(1906,1139541013222080686),(1907,58488547110658666822460959487942819872),(1908,1612356293946564646),(1909,1720571877821046822),(1910,33551012273072582468943916),(1911,4575080794195117850668),(1912,13577312588992682000429),(1913,1032498819066746063026261762121),(1914,107606942186586264648097828),(1915,74357719596934553157288071),(1916,10330568516986596392967),(1917,279803768539647828824531550212),(1918,13429734148748914294845),(1919,544983385815326740),(1920,2398360480549229871108),(1921,1819487788455018533),(1924,1139548160853287093),(1925,15237452008780970213426),(1926,210015110160455),(1927,14094852772111974023247),(1928,16711360584),(1929,13577312604387119996969),(1931,14020088513049668362285),(1932,1085493419445690537),(1933,89471357796387604540751878),(1935,105011750051950),(1936,12101424440460527722503),(1937,83568588398613),(1938,9076843046387410583591),(1939,14094452012776959737966),(1940,1711436585125773371),(1941,98966247743509),(1942,7464233777429512374122667938791500),(1943,10920747237604623458312),(1945,108209708004949294739423255),(1946,74357830277398994273820838),(1947,11363649248705133256724),(1948,114859316620739711664037924),(1950,1720410795877490721),(1952,1040457421158686884),(1954,1819489987679658030),(1955,8264952076524132671509),(1956,1603338098971279396),(1957,8855247886883912065045),(1958,8412399899736201928725),(1959,8412526029114077519893),(1961,13134644792563807584292),(1962,1040457421158785193),(1963,132503634845865),(1967,15385147558010829815834),(1969,900803494196871191)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692074 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10442c4837b1d0d 0x72c28b88788de7 0x1cb62218a7e8a2f 0x110c3fa80c51bed) (w 0x225c0e58517112a 0x37846de451790f2 0x2e0c309852b0a5a 0x1e162b585a10d0e)) (q (w 0x25f622c839f18d2 0xca44be87ef0581 0xee42b5863d02fa 0x72c28b88790d0e) (w 0x131c62c41cb90ca 0xee65848773099a 0x3a920e5c1cb1139 0xee61dc828f0c06))) (q (q (w 0x32f228bc7730f35 0x1b9c42c497d8aae 0x178e22185e2939f 0x1df44a28f3d18c5) (w 0x3c92507c44308c6 0x238445b82990aca 0x162433a8613141e 0x5c414a89990bc6)) (q (w 0x1e1c35f87070c42 0x5f41bd844308c6 0x237425689ce949f 0x1cb452789cf9172) (w 0x1cb60be844308c6 0x293e45c84ad1e9d 0xa640de803300c9 0x262c3c981530e0e)))) (q (q (q (w 0x196126817108ee 0xec5548b4908f1 0x9340328d05007a 0x22f4256885c80cb) (w 0x22dc2568f4694ff 0x293c53f80651537 0x31c05f83d107e6 0x14d40be8443018a)) (q (w 0x9346db88589553 0x22e447488dd095a 0x1d0435f829502e2 0x118c396878705be) (w 0x1cb60be84431552 0x1afc14a8a0f1331 0x266622184630f0e 0x226c507c24d1cc5))) (q (q (w 0x2aa60be88951132 0x131426f84ed0e5a 0x110c4e7472d8396 0x178c5008294939f) (w 0x1e1c35f89cf02e2 0x273e0be844308c6 0x1fac6588a3908ed 0x29fc5ed86ff0f16)) (q (w 0x110c26684c7026e 0x4de2c481710a6a 0x4dc45b85650dc5 0x5f431083290cf6) (w 0x390c27a8eba826f 0x29fc01d824d145a 0x131c33584771216 0x215a2b2c5350886))))) (q (q (q (q (w 0x12b40de81d9020a 0x238445b824d145a 0x27dc232835f0aca 0x1c9c49387030f02) (w 0xb7c14a871f0e4a 0x5f42218171026e 0x25fc61389aa820b 0x4de41588230dc2)) (q (w 0x766309863f129d 0x22e446e84ad1389 0x1cb40e589cf020a 0xb2e16588ee820b) (w 0x32c423b8aef1471 0x1bfc3c587eb1046 0x133426382cb17b6 0x1782165c1710886))) (q (q (w 0x9342dc8bdb0fd6 0x178c16588e111be 0x19ec33b85890c7e 0x3a32165c17d0886) (w 0xc8478985e51c26 0x28b419984f5063a 0x1e04263889b049a 0x118c4f287390e4a)) (q (w 0x5c414a872713ee 0xcdc5b245658886 0xd7c2b288e111be 0x25144fb846308ca) (w 0xa5438f8727140e 0x110c0b882cb05be 0x250a165c17d0ca6 0x19ec33b85890c7e)))) (q (q (q (w 0x237450788e6866f 0x72c08282cb11d2 0x32c2082c72d02fa 0x1ef46bd8707124e) (w 0x1945428dc70f8e 0x31c22183370b7e 0x9340b880c5017e 0x2a542f242cb82fa)) (q (w 0x93403284170b7e 0x2a6c26d82ca80cb 0x5f429a8a4f14fe 0x1cb40828aa9018a) (w 0x339a082c2870396 0x414432428796c6 0xb9c6598736820b 0x131c62a8a5b0646))) (q (q (w 0x5c44cc82cb899a 0x5f444d824d0886 0x72c3448895112e 0x87c4704337820a) (w 0x178e344856582fa 0x19ae37f878b1961 0x20943838a531961 0x110c16546e39056)) (q (w 0x398c032472d849a 0x2fc06384430e5a 0x178c6fa824d018a 0x72c19b889702fa) (w 0x3b92032c865020a 0x3b46a141058c9a 0xc5e221831701e6 0x18fc0ec827b11dd)))))) (q (q (q (q (q (w 0xcde16f82e70cee 0x1ea462c80ab08ed 0x284c11b82410f16 0x387c09b8337062e) (w 0x110c37384cd098a 0x54449d80ed01e6 0x1c6c76b40ab82fa 0x19f43408e13066f)) (q (w 0x18fc0a8813703b2 0xc5c16f82e70cee 0x133407980ed049a 0x24ec0558e1f098a) (w 0x5f422181510dce 0x19cc30988d68157 0x14540558cc8826f 0x2ae44788650ae2))) (q (q (w 0x93419c8c271e01 0x330a2b8c6e10e82 0x1e422f1c0f3009a 0x257a396c19b0712) (w 0x72c03280ab13d2 0x219410f817c8157 0x2ae05580c512be 0x26ac305816f17ed)) (q (w 0xb9c2b8878708ca 0x24ec18b84cd01da 0x54437385e31c3e 0x1fa18bc24d0886) (w 0x28544db882309ea 0x1fe12685b913be 0x15c666585b71689 0xc5c66445e39132)))) (q (q (q (w 0xc5e0be85151136 0x2192305c7131789 0x15c445d4317862e 0x22f4126844300fe) (w 0x21a40be832302fa 0x1fe3448895062e 0x2d1218bc21f10e9 0x31c3568f450b82)) (q (w 0x178a2b8c24d017e 0x110c2b8824d0e5a 0x277c64a457182fa 0x251423b890b0d06) (w 0x15c41998737124e 0x93405f80c70886 0x332c44c457182fa 0x15c22f1c5b70b72))) (q (q (w 0xc5c432817d0646 0x1a2444a807f02fa 0x1960e580650156 0x3b5a03fc04d021d) (w 0xce419d86ad1e5e 0x1cfc38280f30206 0x58c05e80c30d42 0x5f4126865302a2)) (q (w 0x19603288788157 0xc5e0a8806118ed 0x19ea132c15104c9 0x4165448677020a) (w 0xb2e4c0824d0595 0x110c3fa817d11d2 0x1a861268b448ae3 0x15c466585b71136))))) (q (q (q (q (w 0x25e4474457182fa 0x18fc4ce46e791ce 0x1dcc108827b0772 0x131c35f8829020a) (w 0x1e4c54f84c5099a 0x23bc1c088fb1612 0x1fd437382cb0886 0x9ee2b8844302fa)) (q (w 0x22521dcc97911bd 0x1fd44ff427b84f6 0x2a622b8c17d0886 0x1564575472d86ea) (w 0x5f419485710f23 0x2cea2b8c27b0956 0x1e1c1bd87071ca2 0x250e0308465173a))) (q (q (w 0x1b9e22187f50dcd 0x3d1428b8ca10e3d 0x3cc076835b0d5a 0x184108847b173a) (w 0x23bc42e81050702 0x11ee373817d0886 0x27a428bc97910b5 0x12ac274844308f6)) (q (w 0x1eca13dc27b0ae2 0x337223dce851cae 0xf246bd8383148e 0x117c26684c709ba) (w 0x11ee126844308f6 0x163c2c6876d1ab9 0x11dc55a8d7b15f6 0x249c4a287c30cd6)))) (q (q (q (w 0x110c3be878312fe 0x2fc063835902e2 0x10542008a3289bb 0xb7c542457186fa) (w 0x2252373c9150f2a 0x9ec2b2817d08f6 0x11ee23d817c8acb 0xe9437c857f033d)) (q (w 0xa640de84770d5a 0x1bfc3c587eb0cd6 0x110c26e8af10dce 0x5f412680bf018e) (w 0x3d2c7a7835902e2 0x9ec0be83290f22 0xa662b284ab0a6a 0x31422185171e95))) (q (q (w 0x9ec2b282990956 0x1443b0427b90ca 0x5bc1ad86aa8533 0x1b34356808300b2) (w 0x1a0c38884cd128a 0xb84631824b046e 0xc8c07b80f505ce 0x31540a583f9168a)) (q (w 0x1fd44748ccb0b6e 0xfe60be88e10886 0x110c1fc843311dd 0x238410f88e102fa) (w 0x87e13d868902fa 0xb2e22182cb02f9 0x8c0138d0d17ed 0x2a64338866f02ce))))))) (q (q (q (q (q (q (w 0x250c1a98cc10a5e 0x144c2ac824d00c2 0xfe63fa868911ba 0x25142008bb90f3d) (w 0x110c3f587e912fe 0x12452687868867 0xd4c0b380a308ca 0x235c0ff81550112)) (q (w 0x162441e8cc10a5a 0x34cc2f08d2f0822 0x93432984430866 0x2374289855902fa) (w 0x10ce22187f50596 0x1c1c4bf8913036d 0x65423b87930f16 0x16dc2a5854d06f6))) (q (q (w 0x144c1fc88570866 0x237412686210ab2 0x5f43fa86890596 0x110c16583b90886) (w 0x2d8c61f42cb8d12 0xe9469943b98b1a 0x294c3c081bd08ee 0x20ac41288270e0e)) (q (w 0x9341dc87151772 0x30fc48b8f128773 0x15221fcc58d083a 0x5c47a286ad0dc6) (w 0x19ac78083328867 0x163c21987950e72 0x1ef2219c171049a 0x191c2198ab51aa2)))) (q (q (q (w 0xee42e083f90e2a 0x194c22184dd15e2 0x5c405f80c702fa 0xee623d857106b2) (w 0x105420085bf16c1 0x2f0c0f788d687f3 0x34cc2f0841d0b12 0x3a2c3f441ef849a)) (q (w 0x9341fc865303de 0x1444ab41ef82fa 0x249c3838e190376 0xdec0ca84770f26) (w 0x7bc2db854b0a9a 0x11ec05f86530886 0x144c0be824d07f2 0xe946a38b3a83df))) (q (q (w 0x1e0423b8d3306f6 0x2094413870714a6 0xfe61268bb91056 0x152c1bd895d08ed) (w 0x7bc32383f90b6e 0x237c31085590a26 0x11ec46e844312f2 0x87c16583b902fa)) (q (w 0x2a620f7c27b0d12 0x8fc7a2421f86a6 0x3d407b88e48597 0x10840be814b192e) (w 0x21d413d868910de 0x3bec64b43b983de 0xee406380bf0296 0x7bc43a886f0842))))) (q (q (q (q (w 0x7be0be827b0d12 0x93452d898f1971 0xee6274810484f7 0x72c03281ef10f1) (w 0x35e06b81908397 0x115a0c8c2431325 0xa3a0f7c0b5097e 0x1ce44a289e51416)) (q (w 0x6ea121c3330e6e 0x1584360405180a2 0x10ce3468dbe87f3 0x2fea22bc1f5181d) (w 0xab46c7447b8892 0xace1598552897f 0x379a26ec55f1bad 0x112470f45178ad6))) (q (q (w 0x159618989bc8aa7 0x39d22b8c41519bd 0xe0c44046718c26 0x1b062b189588d57) (w 0x272a366c8211bf9 0x38bc2d846e78626 0xfa41bb83bd0776 0x8240c9827d03da)) (q (w 0x11c4294829b000e 0xa9430b86790c3a 0xc4c07182ab09d6 0x7266e581c88537) (w 0x355a1ddc0f11dc1 0x15dc6a747158c42 0x331c30785168ec3 0x110c6ed8e9a8a2f)))) (q (q (q (w 0x12b4719884c8c1f 0x7b23c8c88f02fa 0x364c2fe85f3044a 0x152a3cfc613085e) (w 0x6bc30747f58806 0x22645ae844319b2 0x145c38a88971626 0x6be1cf844308b2)) (q (w 0x226c13dc42104f5 0x28d40be81af112a 0x27a46fb89e9050a 0x6be0e5879110ca) (w 0x19dc33d864d0871 0x5f2307ca890873 0x6be0d787918232 0x442440c2bf1099))) (q (q (w 0x226a472c14d00ba 0x6bc44e49138a2e 0x16fc2dc8d04835f 0x250e0fd85e0922f) (w 0xa424a7c6ad1e05 0x2ab44f6495982de 0xcd24aec56107f2 0x25741e841918322)) (q (w 0x1041e04981800e 0xde448083f912ba 0x34a1bcc42f1302 0x371c28780050c7e) (w 0x334443288971132 0x160be81510186 0x1f14262845f0a31 0x110c44b81631932)))))) (q (q (q (q (q (w 0x140be81510172 0x27641e883f306f2 0xa1422c831318da 0x1e7a002c5770d0e) (w 0xf445c185a1189e 0xc4c63689d9000a 0xa1451a85770d0e 0x18da002c39f0afa)) (q (w 0x1405c87610626 0x2194055889a800b 0x194747884d000a 0x12c2002c39f035e) (w 0x16002847308b2 0x2c4c2a24065895a 0x145c3438443112e 0x2702055c459056e))) (q (q (w 0x59c1918a8f16be 0x10843f884c7099a 0x225c589889b16da 0x5f415b8443111e) (w 0x178c35040d38156 0x34c432817d1136 0x1940e588950156 0x31440da4005800a)) (q (w 0x16002889c80cb 0x4ba055c2ff03d1 0x13a4684831313b2 0x140d780b90d12) (w 0x354437e40d38396 0x226c030824d037a 0x129c51a888f10ca 0x185c31f82a502ce)))) (q (q (q (w 0x342469e83131662 0x2e4142868909d2 0x72c00281af02fa 0x17044db400581a6) (w 0x16002889c81a7 0x12097cee91271 0xa1403640058f22 0x92411f871282fb)) (q (w 0x160018004835f 0x6d628987af12f9 0x72e1898bdd03d9 0x17346b58e3d1c4d) (w 0x184c33b42ff83d6 0xfe6170845686f3 0x244433e80a714a1 0x18043d9882b1c16))) (q (q (w 0x22cc24e88b68a2f 0x5c45124545917e 0x3ad413b84568c6f 0x1d7c3d982910e6a) (w 0x1b8411b89e5122a 0x4445fb86d90dba 0x1a260b8806102a2 0x5c44f289150d09)) (q (w 0x1a8616087148d0b 0x1b0a3b0c93d0215 0x1c641484791943a 0x246238cc27901da) (w 0xa44301879f814e 0x27944a287b30ee6 0x5c436c86d70dc2 0x314476b87908f5f))))) (q (q (q (q (w 0x24f60b882e105ce 0xc744f28c511359 0x1ab449e8191052a 0x1ebc0888ef900aa) (w 0x1ebe0a881710e32 0x24f402680550d59 0x1ebc1268a2d17ee 0x1ebe0a881710e32)) (q (w 0x3b5c7a289f50ee5 0x1c643c886ad0642 0x1e4602a804d02a2 0x34e76b80d30e21) (w 0x1d8622580ed0ec1 0x3b5c06982e10485 0x1543c881690d5a 0x5443b0824d009a))) (q (q (w 0xb8417380d28487 0x246e48d810a927b 0x3cdc14a81790f2d 0x361425b847692bb) (w 0x24f23aac7550e36 0x3cc23c493d8596 0x260638d8755096e 0x21124c7ced70321)) (q (w 0x105c4c0484593ca 0x23a434488bc9333 0x233425388c4933b 0x232c24e88e09357) (w 0x127443749ad91ea 0x67a4dec87710d6 0x1ebc44a49c18066 0x21e44268891093a)))) (q (q (q (w 0x1444e8865112e 0x76433c49c58a6a 0x1bf442289450b12 0x168411c49cf8dfe) (w 0x182a11cc5130d0e 0x25143d987731772 0x1b6436b86e113ca 0x26dc088831d0642)) (q (w 0x232c12682438486 0x54400282390942 0x12c211ccccb0b6e 0x182e2d08d5b1b5e) (w 0x1a0c7058413066d 0x1b5c4a28bb9062e 0x18408886e10f66 0x1b644f2877302a2))) (q (q (w 0x54445e80610222 0x21b218bcccb0b6e 0x9340a8826519ee 0x9340a88242866f) (w 0x8e430583170487 0x11cc2798ccb0b6e 0xc5e25089aa8473 0x356c305849d0725)) (q (w 0x300a1c9c6870b42 0x2cec297860b86f6 0x1b740ca81670ebe 0x144c088886d17ee) (w 0x9340a180610ab2 0xc5c2a28393135a 0x271400284730472 0x3d141474239913a)))))))) (q (q (q (q (q (q (q (w 0x15c30183210d5a 0x44433e868301e6 0x1b8435f89450216 0x13f43b087b30f4e) (w 0x16dc43a842102a2 0x128401688690726 0x21dc4358559137a 0x144c00284730472)) (q (w 0xcdc4444239938a 0x127443e83931106 0x222c43f88630942 0x271400284730472) (w 0x1fcc4c68cb88473 0x93421085b70bca 0xe4c42b885d1996 0x214c250849d10a2))) (q (q (w 0x271411c885f1092 0x13f211cc00508e6 0x145714147828e 0x1a143d987f8866f) (w 0x1d8608886d90dc2 0x22b445480610d0e 0x1843b047739142 0x1dcc3458897111e)) (q (w 0x1ecc27e4761828a 0x1842108c768ee7 0x39e23fcc8a10fe7 0x258c78d80ed06ba) (w 0x1bfc3ad8ef9021a 0x762435c0610db2 0x23fc4e78ddd0dc6 0x162416f860904ee)))) (q (q (q (w 0x279442282950522 0x1840b884eb10d6 0x224429a88a11152 0x1a1443546e3800a) (w 0x225c447817109d6 0x14d43b086e30d16 0x1b8e43c80051122 0x3ad413b821308ad)) (q (w 0x1d7c3d982910b6a 0x1b844f288450e06 0x4445fb86d90dba 0x23a40a2817100c2) (w 0x2a8a3b0c653117a 0x21ae27586850db2 0x1a2c43587f31171 0x51400287f91122))) (q (q (w 0x51463b47618ec2 0x1fe603087f38842 0x157c3b0887d1112 0xcde11c83370dc6) (w 0x2244371c49d1129 0x21ae3428b008ec3 0x1d8243fc0050ec1 0x228219bc005066e)) (q (w 0x143b088ad0fe6 0x128443288a100c2 0xf423f9c0051122 0x19ec2e8864b0b56) (w 0x106427581050cee 0x332c1c987f30d16 0xcdc44887610942 0x8e4002847310ca))))) (q (q (q (q (w 0xcde2758d008473 0x17ea11cc2391099 0x9744ee43938b9a 0x8e444e425d869a) (w 0x1fce0308c2e8473 0x11dc22486af176d 0x26ae27e84171a0a 0x104c1d28eab19a5)) (q (w 0x3bfc11c49ad80ae 0x1cd447449bd828a 0x36d427e47359112 0x377413b8290938b) (w 0x27a61fd8d04939f 0x253e1638011129d 0x27d62c485d91e4d 0x3c9c395821d0d65))) (q (q (w 0x163c29b82f31416 0x211414a82910b12 0x2132395c65302e2 0xb2c19c49bd937a) (w 0x27fe76b82cb866a 0x273a500c16f1e35 0x228a4e7c6bf0e0e 0x2282507c005076e)) (q (w 0x283c1db88a70936 0x3c40868061137a 0x8e4316880b0dc2 0x283c1db8866941f) (w 0x8e4316880b0dc2 0x144c2ad8a42876f 0x16ac1b78530941f 0x7e40f885e69427)))) (q (q (q (w 0x28761948418942b 0x28961a58a5506a1 0x13843488a1d0d52 0xedc44882c3112a) (w 0x14316880b0dc2 0x8e64de82390c4e 0x21321dbcc9b0a91 0x268423b42398472)) (q (w 0x88e11181ec8d53 0x249c4a285b71335 0x13f41bd87a70a9e 0x24f462649a18db6) (w 0x27fe35689bd93fe 0x31dc3d980570e82 0x28760a8842109fa 0x17f426ec4dd0ced))) (q (q (w 0x20cc20884c504e2 0x159c64584fd09f6 0x25140ec8748945b 0x223c0a88a2d0f4e) (w 0x225a0ecc5670942 0x183c2d0821112ba 0x287444d84eb1ad2 0x13f2516c879111a)) (q (w 0x26340888e0b135a 0x1c7c39389270dbe 0x226c0ec82df145a 0x21e407680f3143a) (w 0x1284447888d02a2 0x145a0ecc0051122 0x11e427e84490842 0x1b8449389ad8f66)))))) (q (q (q (q (q (w 0x223c0ec810b0dae 0x1444885350942 0x34a0ecc88d02a2 0x260414782c703ee) (w 0xfec48882910bba 0x11f470584fd09f6 0x26b44cd8479127e 0x279449389450f66)) (q (w 0x42c36c86d70dc2 0x764343889b01e2 0x21e444a888d02a2 0x34e11c8535113a) (w 0x22740ecc49d1121 0x34e00280d303ef 0x260615d868b16e9 0x34e11c80d3113a))) (q (q (w 0xdca11cc2491dad 0x7b24d6c513030e 0x8e419d4a1d840a 0xd744eb4239866a) (w 0x2be20bcc1791b9e 0x11e43ea84491bf6 0x28b6493840113af 0x1d52519c145193d)) (q (w 0xa3a51cc9bd082e 0x8744a74a43927e 0x244401a828f0522 0x11f449f899b0896) (w 0x2514078810d08f2 0x1ffc37086bf124e 0x34c43c862d1016 0x251449383b681a7)))) (q (q (q (w 0x291e13b828e929f 0xcea069c0d31099 0x2936173829503e2 0x87a527c2bb16e9) (w 0x102c1ce83ad000e 0x156459d854d06f6 0xe7c31088dd0a26 0x29460d1860e843f)) (q (w 0x172c1e88f570865 0x184c326864b0a9a 0xf42219c5630c1a 0xdbc2a8854d0816) (w 0x193432584710e46 0x1574289860d0c2a 0x2dbc4464a5589c2 0x1a9a542c89d14ff))) (q (q (w 0xdbc1e846a782e2 0x41c02689fe86df 0x26f2544c0bb0182 0x249c40587411332) (w 0x26340a88e0b0ffe 0x13ec27e84211012 0x26660a88809131a 0x2a244de8159021d)) (q (w 0x2ec06087370dae 0x3cc08089fe82b3 0x2c8a547c0bb0182 0x2a561d883af06ae) (w 0x1ab4087803508f9 0x1b8405d80c1151e 0x202c3a089bd124e 0x1f8254dc62d0ffe))))) (q (q (q (q (w 0x11f44cd87d507f6 0x249c48a89d68fc3 0x2472551c7370e72 0x3c6a554c04f0706) (w 0xd46824aad82e2 0x40c23e899b07f6 0x2952567c0bb0182 0x57c33b8da70b5a)) (q (w 0x225420c84eb1dbe 0x10747274a558652 0x11042248af908e2 0x2892571c4790faa) (w 0xb0c2758aeb82be 0x2954580c8950832 0x2a1419480d30172 0x19dc528843294ab))) (q (q (w 0xca444a841909d6 0x1d0e35287428867 0xca452a84331601 0xecc2a54433950a) (w 0x12cc2db856914ab 0x185431f84710cfa 0x13ac1bc86770c1a 0x251419484730832)) (q (w 0x13145714b0189e6 0x327c2008e850202 0x26aa584c9270172 0x2ec06080f30202) (w 0x20244c687ff124e 0x4fc08749ab8c5a 0x13ac5128acf1356 0x106443282c31612)))) (q (q (q (w 0xca406085351136 0x2514493880b0dc2 0x2c04404898d15be 0x2a1431687ff0866) (w 0x2952161c0d30172 0x19f425985b70ac2 0x183430a863f08e2 0xc3427583790cee)) (q (w 0x11cc21984f30586 0x251454280d30172 0x2c82161c62d0ffe 0x2242219cacf1356) (w 0xb0e44e80050586 0x2a1416186911129 0x41e08383b094ab 0x12ca219c39f0865))) (q (q (w 0x14d444d843308e6 0x202c370868f0d22 0x18b43ff8945124e 0x2b3e3a283668867) (w 0x3af43b18a2d07b6 0x108474283830202 0x2ec060881f193e 0x263456f8801122a)) (q (w 0x2c0631687ff1012 0xb0c069843314a9 0xe7c25942c3950a 0xb0e161889c8867) (w 0x266c030804d13d1 0x1fa52ac10f08fa 0x3cc554407f81e6 0xfec2248c0c950b))))))) (q (q (q (q (q (q (w 0x11f44dc84791336 0x11e410e89109373 0x21e2554c7e11336 0x1a4457542c38586) (w 0xe0c4ff4aeb861a 0x128444789ff9546 0x178c1fd8151112e 0x11f44cd888d1136)) (q (w 0x2514493898110fe 0x21fe05d80c101e2 0x54427e842115a1 0x1e9c371888d1136) (w 0xb0c4c080d310fe 0xddc00381c290ff 0x16845658e070806 0x173412d8d030b4e))) (q (q (w 0x29443078d690d82 0x13ac43f86870942 0x159c06986210172 0x70e00288910586) (w 0x1cfc1bbce710379 0x43c36e86df0e06 0x6540b8821e8d83 0x87e4378a9d037a)) (q (w 0x87e10f83170a89 0x2a3c39d8a5d14e2 0x34c00284730206 0x21bc12682c30c4e) (w 0x1d64544821e8207 0x40c4a787370dfa 0x2384453886f049a 0x34c0028473093a)))) (q (q (q (w 0x1a840e182c30c4e 0x27fa081c1c30586 0x21d4434887102a2 0x934360421f90ce) (w 0x1b8439f85171512 0x3040a88a550dbe 0x11e422489450176 0x1c044eb4317924e)) (q (w 0x228445484eb15c6 0x2e410f8317115a 0x266c1fd80bb0182 0x1284493847d128a) (w 0x14d44cd85b71996 0x2a3a10fc945124e 0x108427e87b30e82 0x2ab41b343178202))) (q (q (w 0x1d8c35287450dea 0x258c742838307b6 0x1d6437e8061103e 0xc5c56845178f4e) (w 0x21940a88159043e 0xb0c069888d1136 0xb0c35081030386 0x1c0451641038386)) (q (w 0x219444b84eb15c6 0x16dc665847d07f6 0x1b8c4a289271336 0x244410e8ad10fc2) (w 0x251429a84791336 0x2e406080f1124e 0x1428b886482b3 0x564447889b0a6a))))) (q (q (q (q (w 0x128405d80c10dc6 0x13ac26e8d7882b3 0x1a2c0ac87610832 0xb0c00281030652) (w 0x2baa081c1c301a6 0x40c448415989d2 0x25145544103800a 0x137419b41c3924e)) (q (w 0x87e34384eb061a 0x43a081c10310f1 0x3142161c1c30dae 0xc5e19d8335063a) (w 0x1dcc3a0870706ed 0x1842108151049a 0x15540e3854a86ef 0x11e20e3c60d0c26))) (q (q (w 0x1b4c06544dd8892 0x165476540cb8ec6 0x135c20e85e70bca 0x3dc3ea451795f2) (w 0x40c426454595f6 0x11243ea85168207 0x127c081459588f2 0xb7c3ca46a1912a)) (q (w 0x23742c486a68d83 0x1fea369cc930ce6 0x1a143ca87018172 0x1d6600288908e77) (w 0x1d623b0c589169d 0x13ac6d347738d42 0x249c52147e181b6 0x42c36c86d713ca)))) (q (q (q (w 0x16842ab81b490ff 0x1c063808ab4836b 0x1106220860516f5 0xde40e5860d1e69) (w 0x253e18383ff0622 0x266e156817f0545 0x1d224ebc2bb19a9 0x27fe3068749861a)) (q (w 0x223a516c60908ed 0x2134250889915b6 0x87e252821f10ca 0x1f265d187c90b69) (w 0x324a521c4231065 0x172c236836f0c96 0x11b62d08ccb1982 0x1afc39d86150da5))) (q (q (w 0x1b4e40089151016 0x162423883531569 0x19dc33d8a518c2a 0x1a1405c86d305be) (w 0x3242369c801122a 0x3a6430a86071b16 0x5c448a84e10e76 0x3384528867694ab)) (q (w 0x1a1405c8a5505be 0x2b9a528c91509c2 0x11c252acdef162a 0x2942544c5311d3a) (w 0x1847044a5193ca 0x248a551c8bf151f 0x1fec28c492381be 0xffe1ff8615060e)))))) (q (q (q (q (q (w 0x14660b9835d0a45 0x286221cc2fb0871 0x7244444523924e 0x266c2d88ce08ff7) (w 0x13843d28617060e 0x356c3098d169337 0x168464989551386 0x39745fc49558ad6)) (q (w 0x2a2c74c8c2b06ae 0x72a554c50f02e2 0x32c43564acb8622 0x9dc13c801718a2) (w 0x3a643ca82950c12 0x104c1e4479582e2 0x170c5544ae38836 0x23ec6f786090892))) (q (q (w 0x2aa419b88a09553 0x281c40586bf0ca6 0x200448a87ff124e 0x5c461585890c5a) (w 0x1d22575c5d710ca 0x58420c834d154e 0x360c584c6571066 0xa1444c81030bae)) (q (w 0x32e60480ca962b 0x1ffc4a28b151119 0x223c3168809131a 0x2aa446f4aeb95d6) (w 0x2bac43788b70ee6 0x1afc14285d70ca6 0x249c40089151016 0x225c31687ff140e)))) (q (q (q (w 0x20ec22b80ca9553 0x296c34280f71c16 0x2dbc1db814b01ea 0x1d04002865309d6) (w 0x263440089151016 0x249c4a28be31012 0x36b2065c62d0ffe 0x32a1dbc5490c7e)) (q (w 0x32e55488650bae 0x115e43784eb0da5 0x3b8a065c62d0196 0x237445c887117c6) (w 0x25144c68aa90196 0x202c3ff88090e82 0x72443140cb8c5a 0xffc68f87e290e3))) (q (q (w 0x21e23f1c0df055e 0x32e0658aa98392 0xce2575c1c91105 0x23ec48c4b15846e) (w 0x29a2590c4490c8e 0x382c27d8c13098a 0x304c3604a69800a 0x2dcc65880a514d2)) (q (w 0x131434280b90882 0x1c1c0028e0b09f6 0x249c40089151016 0x18a4404898d0ffe) (w 0x128c42640a582e2 0x2e42208b730202 0x11060b889150d0a 0x1102360c5d71611))))) (q (q (q (q (w 0x294314880109d6 0x2e46d840a5873e 0x21ea220c6850ce6 0x1f8c43c4a698392) (w 0x26e607889b88fc7 0x3bfc76e4b099096 0xc1c1ff8bb30172 0xe7c2eb87e31612)) (q (w 0x200448a880b0dc2 0x382c3ff8927128a 0x263427d84c509fa 0x1b021ffc6291012) (w 0xffc0a2884d0292 0x29431487ff128a 0x21940528a6910ca 0x18a2052c8970196))) (q (q (w 0x2bac05288dd08ae 0xedc62a40a5814a 0x2aa431687ff128a 0x1b1470b40a5814a) (w 0x13f47058db50197 0x1b4c57543b789f6 0x29446e862d10de 0xffe2b089ec814b)) (q (w 0x29222bc3211629 0xcdc43340a589d6 0x168419b888c8ac3 0x18fc6a946c1814a) (w 0x1b042758c930d8b 0xc3443340a5814a 0x1b4e18688a88d83 0x202c35f82df0d4e)))) (q (q (q (w 0x1f8e3188801122a 0x1ac24e0c9c1036d 0x1b062c486c10fc6 0x15342a581a70739) (w 0x1f8e08184a30b0e 0x219c57782fb10e6 0x1b4a4f6c47310ea 0xbea369c2df0e76)) (q (w 0x1b4c43d87dd0fc6 0x18fc33e85b713da 0x19cc30686130c2a 0x200431384730d82) (w 0x1b0631887ff128a 0x281c40089150359 0x6b640387810ffe 0x1b0605283130d81))) (q (q (w 0x1584369833710f5 0x19b430a86311002 0x1b0418983cb0f4a 0x97219bc4eb014a) (w 0x4fc3f0456182c2 0x21d42b0882f15d2 0x1b060e481028cdb 0x2bbc18c88730cda)) (q (w 0x21d433b863f0d02 0x20244c687ff128a 0x19b643384eb0c62 0x1a1648a87010d09) (w 0x239c41f85610205 0x18fc4748aef15d2 0x158441846d38cee 0x22243ee8ae90206))))))))) (q (q (q (q (q (q (q (q (w 0x19ec2c486d30d0a 0x20244c688010c2a 0x251434083190cfa 0x19dc31f86290ffe) (w 0x1cd457788e68da7 0x45406987dd0d0a 0x16c46f084710172 0x1b4c09f85111c56)) (q (w 0x2514340867d0632 0x20043ff86bf122a 0x19ec2c486291016 0x72433b863f0c2a) (w 0x13ac05283370cda 0x18543428a688a23 0x200433d86770b12 0x144427588a90c52))) (q (q (w 0xcde05283370cda 0x93447487951111 0x17745dc871a8a23 0x144211cc33b0472) (w 0x36d411c88750392 0x200419d84fd1c16 0x202c35f87070e82 0x25144938809131a)) (q (w 0x52c11cc6310ffe 0x1446052833705be 0x200447486850ff5 0x1be45ec466d8c62) (w 0xec51c875505ea 0x385c224847708f2 0xcac3368c9f15de 0x162430a863f0d02)))) (q (q (q (w 0x13146da867b0cee 0x115c27d84fd1c16 0x1d0400286530472 0x20244c6880b0e0e) (w 0x25145f1892710ca 0x14440a586310ffe 0x1ac211cc0a5066e 0x10845c6432b8626)) (q (w 0x3a5c3008978866f 0x128c06988728a23 0x18fc6d28aef0172 0x13ec26286770c2a) (w 0x1ffc4048945131a 0x327c43482850c5a 0x74a069c87510e2 0xc642b088430946))) (q (q (w 0x131433b863f0d02 0x25144c684fb09fa 0x19b631687ff1012 0x26e2259c6270965) (w 0x13f470584b3073e 0x1b844938945131a 0x18b440587ff1012 0x34c336885d08e6)) (q (w 0x34e05282390832 0x15862518561106d 0x22ec6d280b91dfd 0x158433b861510b6) (w 0x1a0418c85610d82 0x131433b863f15de 0x25144c684fb15d2 0x327c31887ff1012))))) (q (q (q (q (w 0x34e20c823901a6 0x179c340823517f9 0x19ec33b85890c7e 0x8e62108e85098a) (w 0x1e0411c80051361 0x20244038945131a 0x8e609f86310ffe 0xc640a7825d1081)) (q (w 0x18fc577868110b6 0x40c275813f0cee 0x18c43ff81c9128a 0x1064052889b0472) (w 0x10aa069c88d01a6 0x36d43bb871b1642 0xcd427e8e0b1dae 0x1d044938945131a))) (q (q (w 0x1ffc40482410496 0xb7c316878d1016 0x34c052814b10ea 0x327c25188688473) (w 0x10ae126878c8497 0x386a125c2df0496 0x281c4a28eeb063a 0x6440bb823f0492)) (q (w 0x2a6c3c687ff0b72 0x2124431862d1332 0x34c12581c90856 0x34c0a5823905be) (w 0x1314362867682ef 0x20244c6817709f6 0x34c0a580d30c62 0x16141b58a8881a7)))) (q (q (q (w 0x19cc09b86130c2a 0x189c29a8b670b12 0x1a9c30a8c48826f 0x237a0bbc9150e76) (w 0x5dc46e86a1026e 0x200440386bf0f02 0xc54441862b1016 0x229c12682df0392)) (q (w 0x21bc05288e1061a 0x237a09bc4eb01a6 0x19dc31f86a115de 0x4dc05280d311c2) (w 0x72431587ff128a 0x128c5ff40a589d6 0x4c447f861508e2 0x13ac06d81571852))) (q (q (w 0x2cbc47f40d3861a 0xd0c0988c291762 0x40c09bc29b01c6 0x34c4248ed110e6) (w 0x1a3c43a84eb061a 0x249c27980a510ce 0x8e631687ff128a 0x249c0028653076d)) (q (w 0x20244c687ff128a 0x8e611c814b0c5a 0x3d63ea80f50a89 0x13cc052868f1119) (w 0xc5609a8a088497 0x21ea1a1cc3f17cd 0xcae275832b101e 0x29431380d30d3d)))))) (q (q (q (q (q (w 0x33421dbc24b09e6 0x154033442b80aa 0x251449389c48a8b 0x20244c687ff0ac3) (w 0x1a16125889a8cdb 0x4de18684eb026d 0x216c2dc8ba50359 0x13ac18681370206)) (q (w 0xd8a350c7ff128a 0x221c3958ab50182 0x13ac18689f5035a 0x202c35f80050206) (w 0x1ffc4a28801122a 0x3a143a281370c62 0x194c5f3870b09ee 0x1a84404898d000a))) (q (q (w 0x92c31883b70d0a 0xd8e27980a50472 0x91432486b30f31 0x179433e84d90476) (w 0xd8c20b85bf09ee 0x20244c680050ca6 0x251411c88070f02 0xd8e34286310ffe)) (q (w 0xc343958b011355 0x1408187dd09d6 0x2ee440586bf1002 0x2bbc493844908f2) (w 0x18c43ff89450c8e 0xedc34286a1026e 0x29411c824b0c62 0x3b448b44d989e6)))) (q (q (q (w 0x181423b84790076 0xf6c0b98ebd0a3e 0x163427b85df0686 0x13641b183c3083e) (w 0x1432986850d42 0x263456f8801122a 0xedc40387811012 0x249c27980a50472)) (q (w 0x1a7c12586310ffe 0x92c27980a50c4e 0x40c76888e68473 0x23a44548859026e) (w 0x1ffc4a289270472 0x29412583b70c62 0xc4c227413789e6 0x2f9a11cc4eb01c6))) (q (q (w 0x194c33684fb0f3a 0x1ffc4a28137000a 0x18c40a58809131a 0xfd452b424b826e) (w 0x382a1a1c4fd014e 0x4dc125814b12ca 0x38541308c5c826f 0x22ac2ab897d0bee)) (q (w 0x260c21188fb106a 0x385c2248bb90b6e 0x1ffc4a28927000a 0x19b434781370b42) (w 0x13f420884fb098a 0x263427980a50ca6 0x385a125c6311012 0x92c427826188f6))))) (q (q (q (q (w 0x1a3c33684fb09fa 0x13cc05280050ca6 0x20244c687ff124e 0x8742e4424b8c62) (w 0x108444d43638cfa 0x20244c684fd076f 0x21721e1c6310496 0x113e45e84a301e2)) (q (w 0xf0226cc4a3111d 0x283c2ad81670c66 0x1540dd458d86d6 0x163442d8cd1033e) (w 0x1be43ab84d91ec6 0x2bbc2ee8755071a 0xdec01d83c3089e 0x2ee423b8479043a))) (q (q (w 0x385c22486471412 0x13ec27e84110cda 0x202c38380050ca6 0x26343ff8945124e) (w 0x219412586311012 0x20244c68e0b026e 0x4d423c424b8c62 0x251449384491412)) (q (w 0x26241a3438d8ffe 0xc3407f89110632 0x262408d43c390ce 0x1241e1847901d2) (w 0xf6c2f38963046a 0x36c1c68be707be 0x21d474284010842 0x1432988670d1e)))) (q (q (q (w 0x92c09f84f3014a 0x2b7c3ff8945124e 0x201c3c08809131a 0x16521c6c0ff0c62) (w 0xea402c847517e2 0x11245f383db12c6 0x144c2c243c38842 0x16240b385310a66)) (q (w 0x2e5c2f381bd06a6 0x113e1cf824f00be 0x1645f880f50a2d 0x10045f383db12c6) (w 0x1e044c6842109ee 0x25144048adf100e 0x1ffc4938653000a 0xf0c23c83150c62))) (q (q (w 0x30ec21084f70802 0x249c12580050ca6 0x263456f87ff128a 0x18c440387811012) (w 0xc5627980a5071a 0xe3627984730965 0xc5626c8315073e 0x92c18a81451099)) (q (w 0x1814799847c8497 0x1e3218ac8fb0702 0x219448c82411e5e 0x12e423b88fb074a) (w 0x194c2098e170892 0x249c4058707000a 0x13ec3ff89451c16 0x20244c684fd0496))))))) (q (q (q (q (q (q (w 0x189c50f888f0c62 0x92c19484f3014a 0x19b45f343c38946 0x263470580050ca6) (w 0x212a23ac6311012 0xb7c1508111052a 0x381c02486790172 0x14ac1e081670c26)) (q (w 0xe341b5856d0e5e 0x11d4224847706f6 0x202c35f86e10b42 0x13ec26287ff124e) (w 0x20244c684fd0822 0x294313869f0c62 0xf0c194813709e6 0x296125814b0496))) (q (q (w 0x34c05282b91351 0x4de193868281a7 0x36ca125c29b10f5 0xc5422486f50ee2) (w 0xa86503892711f6 0x13f427d8e0b0195 0x2514404898d0cda 0x22340a586310ffe)) (q (w 0x32e06980050ca6 0x3492069cc9f1135 0x8d43c642b98d1e 0x24642db82e70bee) (w 0x2f9c25c888d1772 0x104c15082b910f2 0x13f427d8e0b0822 0x25140d580050ca6)))) (q (q (q (w 0x18c4404898d0ffe 0x175c15985a10ade 0x261c4d4888c8543 0xa840a580a50356) (w 0x226c150c0cb014a 0x69405880fc8567 0x1dc2ae854f0236 0x4fc0a488331132)) (q (w 0xc340958beb0b6e 0x37c41bd8381111a 0x108427b84c501b6 0x6ac23989870566) (w 0x32c4038781128a 0x263415080d3027e 0x29431887ff1012 0x136415080d30296))) (q (q (w 0xea40098366814b 0x2ec35740b1875e 0x29442640cb8182 0x1ffc4938260814b) (w 0x13ec705866d0c5e 0x18bc404898d09fa 0x51405280050ca6 0xf8429540a5814a)) (q (w 0x3f621f80d387ca 0x7220a4c0a51129 0x2912130c1490d1a 0x180447d42a18702) (w 0xace4a289270a92 0x22da15cc31d1639 0x1a4444643158a22 0x52424f884c86d7))))) (q (q (q (q (w 0xf0624f8148871b 0x1ffc4938a19111d 0x52424d838d0c5e 0x3cc1c4847c8787) (w 0x11d62258df287cb 0x12ce1c08deb1cf5 0x12e60798389158d 0x1ffa298c51111c1)) (q (w 0x2262291c62f0a46 0x2943b983c38786 0x11c2130c261014b 0x82430a85b11bc2) (w 0xc1c6238d2d0cf6 0xcaa238c4e10d22 0x189c23881c90a12 0x5241e080a5050a))) (q (q (w 0x98605280e304c2 0x189c0e485090471 0xca40a483c1014a 0x5cc00d423984c2) (w 0x9860f58aca8037 0x59400f804300f9 0x12fc1378abd129e 0x984391888d055a)) (q (w 0xf0c2b1868d0622 0x8e4052814909c2 0x223200fc38d01fe 0x7c052814908e2) (w 0x1742128a268087 0xdec447889b1066 0x72c1a4822f0aaa 0x19342d7872304c6)))) (q (q (q (w 0x2e7c09f816501e2 0x34b44cd867b06f2 0x1a4418382ad097e 0x2940a484e10786) (w 0x10c05c888d0472 0x52424d838d003e 0x19e200fc38d16de 0x10e30b861d1a0e)) (q (w 0x1f633c85290551 0x10e46980430549 0x7c27083131b91 0x5241b58149014a) (w 0x1f20e5c0a501c6 0xc4c052407d8626 0x138431382c50086 0x72c19480a5093e))) (q (q (w 0x294071801f0292 0x24dc11281d68087 0x3439181ed123e 0x72e308827f04fa) (w 0x72c071807d1ea9 0x13845c089ad0ce2 0x157428981851426 0x7c0a48043014a)) (q (w 0x1444456401f8786 0x2272021c8ab1142 0x296252807d803e 0x526439851110e9) (w 0x110431f88230a91 0xacc3de41cb8ce6 0x162427581ca8473 0x8e45458ce706a6)))))) (q (q (q (q (q (w 0x2b6c42f41cb82e2 0x2b6c4274239803e 0x144444d421f843e 0x29411c821f04c3) (w 0x223c44c889510ca 0x21f456d8862843f 0x8e6443884b1106 0x1e9c4938a070965)) (q (w 0x298c27e804f00ae 0xddc13242b38702 0x72e0e588588623 0xcd436183f919cd) (w 0x5c473087370f7a 0x298c20d87c90332 0xcae03081510702 0x5da0e5cadb0395))) (q (q (w 0x3d1455686ff13ca 0x3cc10886ad0df2 0x30416184eb0c1e 0x1a240a880610176) (w 0x21940e588e710b6 0x21720bbc6530bae 0xddc3d741cb8a22 0x239c42d82c391de)) (q (w 0x5de0bb814904c2 0xcd61c0806115b1 0x5dc46f886f10ae 0x72a0bbc0a5043e) (w 0x22720e5c85f0d0e 0xdde00f836b8d0e 0x3d146288a3f1d61 0xcac356831d1dae)))) (q (q (q (w 0x5444ce80bb0182 0x1843e481990336 0xddc0a4831111d2 0x7c32983810396) (w 0x5260bb80a5043e 0x21cc42d86870585 0x7c0a488f111ce 0x22540bb80a5043e)) (q (w 0x5de7a28c548293 0x84405d80c10d5a 0x544275860f10d6 0x183c10881768397) (w 0x22dc05d86ad09d6 0x1ab47a2898e82ef 0x1e4438c82370482 0x5c40e5805502ee))) (q (q (w 0x5de45b885102a2 0x3cc02683891239 0x22dc428815102ee 0x3042c782b882ef) (w 0xa1c4db8b9b0176 0x22f412685b90486 0x22ec0b881770397 0x21440a888b910d2)) (q (w 0x87c0a488b7014a 0x5dc34381ca82ef 0x21a4428817102a2 0x22fc45d88b71172) (w 0x29410f801f0292 0x217a052c0a50472 0x29400f849f093a 0x7c24e88768293))))) (q (q (q (q (w 0x1f2c12f8a5482ef 0x22bc52884390eb6 0x138400f88eb0b06 0x2a8a0e5c68d0702) (w 0x23ac0e58a510db2 0x7c3468177093a 0x23d20a4c149014a 0x52424e801f0a22)) (q (w 0x12744784149814a 0x526052801f0292 0x7c0a4849d117d 0x12744454149814a) (w 0x72400f80a50292 0x2264130801f06d6 0x129436040a5911e 0x3c4c28e81bc8293))) (q (q (w 0x1c0c210824d12c6 0x40a0bbc7810ebe 0x52403e41c9894a 0x282412c4149814a) (w 0x87e31d829a8397 0x52425280a50206 0xd644c840a580fa 0x342c30489f28293)) (q (w 0x2e9a11bc17106b2 0x251c64342398b96 0x9664b089948487 0x11b2143ca4908c5) (w 0x31408542b98d0e 0x1534549854a8587 0xf240758bca8623 0x16a4185867a8657)))) (q (q (q (w 0xdae2c48ede8617 0x1842da82130379 0xd6461b437782e2 0xf06774867e871b) (w 0xe321e1c40b0bf1 0x235a1fcc75b122a 0x3802220c52d040e 0x16fc341446d864e)) (q (w 0x43c007810a88e3 0x9041758a3c8967 0xc461644bf82a2 0x1386642810b0222) (w 0x188428985590a95 0x14ce2b1890e8a3b 0xdce0c68b9106e5 0x20822a4c4c90791))) (q (q (w 0x119c23180310026 0x15022c1c10b0222 0x310c0878033006a 0x15063ac88928067) (w 0x113a2c6c0031149 0x1f6c2cf444f884a 0x156429745958e26 0x191432185928b53)) (q (w 0x57c184834a8b5f 0x17260108a6e8b63 0x24922f3c57913f9 0x3a6a319c2ad126a) (w 0x1b6a322c2370c0a 0x25f2326c3810842 0xf6c01b466d8b42 0x20044958a2e806f)))))))) (q (q (q (q (q (q (w 0x111c23146718c52 0x2d02344c0bf0d0b 0x1a8621084cf0292 0x2432322c0c50c89) (w 0x2c0a353c3550b22 0xb3c40046b18992 0xf8405142cf8c62 0x16a1f0c37507d6)) (q (w 0x10241ce405b829a 0x1a9e26986a68813 0x1b0605e80c30d59 0x15442a5822b0ba5) (w 0x15460308e488457 0x3a6c292828b0365 0xd644bf89151256 0x43c12a81108a4b))) (q (q (w 0x1b0e2df899484ab 0x258c38480351839 0x13342638421165a 0x2ec35246c586b2) (w 0x180c30488128da7 0x3ce2149caf70526 0xa9237cc9e51256 0x285a30bc6170cd2)) (q (w 0x134427f406b80d6 0xe6411c46698836 0x1c0634a8cbe8473 0x43a36dc4130db5) (w 0x48a384c04f0072 0xb5409844bd897a 0xf541b342d58252 0x16a628985a88e33)))) (q (q (q (w 0xa52395c3071a61 0x2722397c1f303e2 0x106c209871b0ffa 0x308436a84ff17ae) (w 0x1b84495873f0f66 0x1cd626786d90dbe 0x190c32d88f90b35 0x10842098af91d52)) (q (w 0x25fc3eb84cf0836 0x1db419c473b9256 0x13fc3d987410daa 0x24ac6108c510e76) (w 0x2f5c57146d5899e 0x1abc36a87a909fe 0x309c14b80ef0d5a 0x54439a8bf317a2))) (q (q (w 0x240c14b46d5899e 0x1814748473589fa 0x2b3440b87c10a3e 0x3ec07c800c8e77) (w 0x18f424c82c08eab 0x1d6611781ec8eaf 0x1c3c3b6c64715dd 0x10dc72547718ea2)) (q (w 0x108c4e988e4886f 0x1e460ad8af48ee7 0x5ce0b980c317ed 0x1d623aec75d1e25) (w 0xb442fe85fb0416 0x14bc1f485c88417 0x318a2e4c1870a5a 0xd323acc4cf0886))))) (q (q (q (q (w 0x10842ef47958612 0x1e6622183ba8bbf 0x14742a680470811 0x188425385590a26) (w 0x15340238ac88813 0x130432840478a96 0xb7616e861f0983 0xbee12f82fb1afd)) (q (w 0x8e205bc281016d 0x13c57d42398c4a 0x95475e428180ae 0x272212ac06100fe) (w 0x1d1c058451d91fa 0x281c4a28ed88163 0x1a3c17d46518b72 0x1e76594868085f7))) (q (q (w 0x130a3d2c2731c41 0x155c11c44c386aa 0xd8e1b186808473 0x104c33e83fb0751) (w 0x1f0620984f68f5f 0x251432d85bd1329 0x20043ff82c71256 0x19043148b791456)) (q (w 0x133c3cc45bd82a2 0x58413980a28f33 0x26342de84fa84e7 0xf422dec6291012) (w 0x7cc19c47c989e2 0x1f5620984fc8f97 0x1f5e48a892b0365 0x1f76289855d1701)))) (q (q (q (w 0x9601283eb06e9 0xd642c58a411d35 0x27223f0c91512fe 0x3af42f0821b082a) (w 0x1b4a3f1c24d153a 0x80411146d38182 0x6543bf422385a2 0x28c23bfc1bb0bc2)) (q (w 0x31bc17f83cb0806 0xb430d845d04b6 0xad425085790916 0x181479947fb8c42) (w 0x281c493847d08ee 0x3ac0778f008ffb 0x3ac0778afa901f 0x205e0a88d769027))) (q (q (w 0x2ac2417c06119fd 0x16dc78f483188a6 0x214c0028854906b 0xdbe1b7852a907f) (w 0xfae1f883eb1981 0x3d7a1f8ca4b16ad 0x1ffa420c4450996 0xb1c1e3484992ea)) (q (w 0x38c46f1866c878f 0x1324707484b8b42 0x218e70584fb09fa 0xfdc2cd835d0751) (w 0x365a433c71b0802 0x24ac01b8aaf07b2 0x18a44048adf1002 0xfdc7908afa806f)))))) (q (q (q (q (q (w 0x112422589c910ce 0x1f6c4ca847d08ee 0x249c38887130e1a 0x8744ca4867928a) (w 0x1192437c90910d7 0x55406b48719ba6 0xdce072837281af 0xda22f3c2bb0bcd)) (q (w 0x1a3c21c43698d1e 0x14ce30685328873 0x1b6a105c2230415 0x79c17f422386fa) (w 0xf5e1eb8e1685ff 0x5ca36dc14f0ee5 0x6ac227417380aa 0x34a410682d4889f))) (q (q (w 0xe8e1d1876e841b 0x144c7aa818519f9 0x2ebc3f383628edf 0x21ce26788028ee7) (w 0x15e443ac6951a75 0x2ea44d98d2290ef 0x404529847890f7 0x16e4577896f104a)) (q (w 0x220e20d8ed490fb 0x228a443c1f10a41 0x2afa2c6c8af0b1a 0x2d6410e85d907ee) (w 0x22265bc899509ee 0xdb62ad836d0a5d 0xd2a06ec0dd1699 0x222e15883050d2e)))) (q (q (q (w 0x22fe002801f1191 0xf22469c3f71329 0x8742a148f18e66 0x1c641d642198432) (w 0x25cc6fc4719875e 0x110c74d48f58886 0x1d763ae8bec91f3 0xaaa47ec24d1a25)) (q (w 0x222c1a881e913c6 0x110c10782a09117 0x1e1c3038b3c841f 0x3140b88645046e) (w 0xa866088718846f 0x6a41e580070e51 0x6a2322c5130456 0x13144064903873a))) (q (q (w 0x243e0b68c60901b 0x14b4012818105a9 0x836289820d1982 0x255a16ac2df1019) (w 0x119c2318445088e 0x2462758090901b 0xfd448bc4d31815 0x2fb452284671d52)) (q (w 0x1b8456f89f700b6 0x16e1ac87c70f8a 0x6a48bc4cb122d 0x1dd436486a50106) (w 0x222a00dcb47085a 0x57c18282b10d2e 0x1a9c79487e28107 0x1fac56f83590b16))))) (w 0x3aa43e18819122a 0x364c7c513ee 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8120885333),(2,16979255381),(13,178144952901663326102250166531466083150076084007322502802729664518),(14,846777897163235461),(15,139102516093015),(18,116561655931021),(22,9187550532977523703905),(25,886449696736189497494751879175),(27,563016479042773062),(33,8855473093258928382016),(34,8265100717857529208985),(35,74357719601440902302081201),(40,10920801280799883444231),(45,485943991422414233650491741737644147810324),(49,616563963369094323334083297414),(50,1000345014651576705580588630024),(51,10330415389651463372805),(53,70126220762169645747806343),(54,92914571714612),(60,15101305038),(62,139104865656919),(63,10330568516987066195975),(65,75264044999724308859519124),(66,8412530502476195242009),(72,1139528917520515253),(75,74357793388417197140197542),(76,1022576255403432186992226877477),(77,7047444454062500708488),(82,9335079439123485098071),(83,14094897806459651350560),(85,9335079424828760301736),(86,14020088513049668231213),(88,983023526799527498958405967942),(89,12081062043),(91,7748474768760792842387),(100,2535531483601038758157806876155925),(101,1842001386330562566),(102,1441220604597854240),(105,1044961022799651021),(107,990895282383364229),(108,10268876852),(110,7121289988698641997957),(122,1788117074393505796),(126,594281345004146902877802709192),(129,1139537711398584407),(130,1153060608197492910),(131,99134869016251544262352917),(139,37783101282031965672456265),(140,92914571714625),(150,923346238124064922),(151,115465624150921100168511526),(155,25636487215),(156,5213203265182361028333447765467305),(163,4169459609949052469280),(164,126035128889805808591347785),(172,139103321989304),(177,15827743312241110491157),(185,30528513107957241534947333),(187,1052283189273656539128162230280),(188,107605761594955099728412677),(190,99517144424533),(200,2398355985748044546068),(212,74357498236005667501834374),(214,13909353997715435724841),(215,1842034374364053553),(217,114861087508179586625601596),(218,76473450461726243993059496),(225,124825723405297968874700804),(226,37782916774043986845630496),(227,9261337508720391168169),(228,9335174024612137042007),(229,14094915815910626803748),(232,12581165902558564524052),(233,1080973868241920017),(236,16711950420),(242,1333088032240345093),(244,8412562077158187901096),(247,117661972979867),(251,15100477524),(254,130870204740245898366582796),(255,71335183677961894102442152),(261,9445818460806795747517),(262,188591534550618624541257779426354848029909165171540116),(263,255041945365640247503338283028),(268,1612345296145604655),(271,1157564209166983349),(272,9445818463007429484711),(273,3579060206902842753046),(276,5192893616968946859784893688610984),(277,74357793388417197140459718),(278,911199133069738041490151178309),(283,3726625148993387438105),(284,1085494519158989007),(286,13577312601638340788271),(289,14130768977492395434037),(291,611612505554079163135789801636),(293,9335011873583127855156),(298,54504027117297530486450712903351009305),(300,8389599342),(302,633901772789642017670159401105),(304,131948308258889),(305,106115355779241),(306,279803768023161519357078741012),(308,106115355779217),(309,132504104681649),(313,72845455346594921403482248),(317,508960089106292777),(320,1787969185918369801),(323,102770058275970783923052564),(329,37782326446705681499455508),(331,10330505466592283009046),(332,99136086609449551411879943),(333,139102516609205),(336,6652877963395740726913522567528452),(345,2089330854743483207652135108083737),(348,76473745654668521815842913),(353,10330559516384881221654),(356,66526963793952),(357,122113314206227216940310560),(359,68727597793372),(362,564556275180313725687156154429),(363,8449455563656137965702),(365,106115020243097),(366,9298267022916855414939),(375,1711436585461653596),(376,210014908588079),(378,4575067281746565644332),(381,1139543212245393585),(383,4888635188481643205678710031507625),(384,15680241429890661425200),(388,12953559214),(389,9445872508950931841197),(391,12685058222),(392,74357719601440902301991080),(394,8265042127076673192023),(395,14906410399176231034912),(405,3320765255821773955076),(407,29319882602901317951209476),(410,3800421132488285691929),(411,12101951383608974974984),(416,70126147164364328548991125),(417,106389973568538350619058208),(433,14094960856855441358926),(436,9335137994714801250492),(437,139103321989229),(438,8523427210626784854149),(439,71335183677961896652873934),(440,900799097895395409),(441,8560320691626237665413),(443,89464237222577361268318233),(444,1153060608063275196),(454,13134568225872584286281),(456,981902929958609095),(457,77380144830941916288123055),(458,8781695141208057897161),(465,8458066892923630353929916713107506),(469,141303956250688),(474,1711436585126035516),(475,131947905556553),(476,1153060608197533870),(477,436899747228958745),(480,14094924821460748320806),(481,77380144848943670346965168),(483,4021678473083544305710),(484,224306412503116),(491,4575211414528975315022),(496,524947030216791854562606645380),(497,11363577184513824161817),(498,1540287703248216071),(501,1121523316177870989),(504,9298289548613520146631),(508,12138444045892268499017),(510,1022653937483565694363330273350),(511,9445818460256972906672),(512,1860048774350102601),(516,5192913424614001442187910292619424),(524,16980090944),(531,4612194978517433884692),(532,3763397025106856566790),(533,15089828488003660734473),(537,1117015867252736073),(538,72846082621492610465308804),(539,77380587593332631518183569),(540,1139543211641413806),(544,71335183677961894102368397),(550,14430150728),(551,61151141169391593414703951042989858833),(552,4868332964281059952614886513688712),(555,1441187618040913952),(558,959367887847833774),(566,210014909112367),(568,210014304854078),(570,188022327025683),(573,188022595969049),(575,27808430103891370167156756),(577,1711436584052219964),(601,1261025489527685125),(604,15237506057473787895815),(605,15385134047211947704346),(606,121508518387858),(607,309514328670750137590145556488),(608,138555310948507),(609,12544222866021097775177),(619,1783487578738401321),(620,14295441480),(621,103910358917173),(622,188022595969046),(624,6896712542192339286123809593303060),(631,1139534415481462938),(648,62129319895113),(651,980559736458795251114854268969),(652,13134536697924534214661),(653,13134644792563942072388),(654,6936839127301005117461525831204908),(657,544992185599729689),(658,1032479775680821736645954445365),(664,8855446018328407760969),(665,9335183037310157815977),(667,25636085819),(668,8412706195644597207193),(672,16980295892),(674,10330415394599735599109),(675,16711360596),(676,15053106167432971141196),(679,1071984270166769830),(680,84627943648308485461057558),(681,3579078225700204052500),(688,15238595925285077114912),(690,626470203544975451130223132820),(696,508954591950872584),(702,16710893640),(703,1657386790648406055),(705,6896712539471997906047565113270292),(710,1117010369560707136),(713,37783101318059662709833774),(714,37480722248663321169739820),(724,1121523316177797284),(727,4612240023311276949550),(728,9445746381771073061038),(730,10920927384338228887560),(734,4612231007314788122649),(740,623994323909329235072704127109),(746,77380144848956866029813934),(751,13577312605488510935113),(753,1121522208880844897),(755,9187564022331767816328),(760,210014304886863),(773,1477290092405530632),(775,1153060609002799278),(779,9482766002593493065876),(793,869294245563146388),(795,250079908047615781915729231880),(802,41875671934268693385341596796496429224),(806,34155954870289455863037974),(808,1860048775423770686),(811,106114751266832),(816,4169459615997507534880),(817,309521885785499986357414895657),(818,14020088505352482988085),(820,12987070831176427577376),(821,15348082927576656674823),(822,1139543212379906212),(824,68727597793340),(834,1531274456545263635),(836,1531274456545533971),(848,4612194980717128228937),(849,34154847921514998585786385),(850,216055242866692),(851,114860497212371975625351241),(852,549499633517871174),(853,27204041017111690512547879),(854,222652312633348),(855,224851335888900),(856,1711436585126076507),(857,213858904293420),(858,15385147558008749203476),(859,7674638263316085088398),(860,3022969),(861,15385147558010427047996),(862,5192923292768438699446070352977961),(863,3547445),(864,1824004580007124998),(865,210015110438991),(866,500950144747628310861335957650682109665353),(868,3981085933031630218418969802913851223916748825),(869,12101501001654058819601),(870,56494725369673081465992047972109565956),(871,12953329680),(872,63145550647117941295935112918241165316),(873,1769943792292634630),(874,37782510914153566225899545),(877,29319845655362828647956497),(879,3514649),(880,3547417),(881,16711852128),(882,3350811),(883,139100570427539),(884,3547423),(885,309511307094237514745936052277),(886,3252517),(887,2535531483601038735637059490332676),(888,3350821),(889,71636566447461446955114564),(891,3252519),(892,15385147558008749203492),(893,3350823),(896,9187586566722210504888),(897,3481897),(899,3547433),(900,10330505465492771381255),(901,213861052039244),(902,217707194990636),(903,216060075294796),(904,222105241501740),(905,224854020571180),(906,1139547611097522360),(908,812186592452325402544458235908),(909,222657145061452),(910,27204004159657838140555282),(912,175926223011872),(913,1040433780048076967),(916,5111761501465225093730987721425028),(917,8855504620655411175605),(918,42041541452770861791971978035911262340),(919,1387137825576951828),(921,3350845),(922,29319402933491865948987414),(925,2535603291982183791527822849810500),(926,309519165702428369790305640480),(928,3547457),(929,732891332378140449311146688516),(931,3252549),(932,1153060609606721729),(933,3318085),(935,10920927381589449711621),(937,1387177408666705956),(938,118207768879236),(939,633900564823228749003512774824),(940,4612122915425703165972),(942,2292179710789637652135441617723417),(943,3481929),(944,1031448570488528965),(945,213856219611140),(946,562997787680579609),(947,218259904036963),(948,89464237222577360865640473),(949,2619748435429958017045),(950,210014305050715),(951,574474002144062851231320973444),(952,14094785211521567408204),(953,15054263600784146546764),(955,3318097),(956,1567320846489067599),(957,3318109),(959,500944830533512696605728723771656488951816),(960,3481969),(962,76473745654667421163258044),(964,1139548159779283125),(966,544971293066657824),(968,9445818439364976771217),(970,9445602264932790157472),(971,762589200042650530362150666244),(972,563003285574426649),(973,762589200042650530363560067078),(974,14094915813161847783486),(975,7748752015258965038000572410986528),(976,4612194980714644938793),(978,9445818439365111021713),(983,115464517386801925805645892),(984,544968543817842708),(986,11363937476332505939988),(987,544971293200973856),(988,66524816048160),(989,170161456479584662488829514817657480298521),(991,4612122917624860950560),(992,1585320401323024457),(993,3481957),(996,1013432526336352460),(997,11806208975238846586912),(998,3449191),(999,3481959),(1002,1585320400450560032),(1003,15385147566807593812028),(1006,1139537714687090857),(1007,544971292261343264),(1008,126035128889805807785943060),(1015,16711360608),(1016,1139511872942538905),(1017,4464440851152645595156),(1018,74357719601440902302277839),(1019,609139345669368582630597296297),(1020,4169401049957139685396),(1021,343046002966324820440256905876797497090145),(1022,15238334719805224435752),(1025,563017031751532604),(1026,210014103388219),(1030,102762089251001896586608646),(1031,2398360480549699772420),(1033,218254736023556),(1034,15385147566807594008612),(1035,4612181467718417391641),(1039,99136086609449551411879961),(1040,3136320334185749331972),(1047,4464440867097980248089),(1048,9335160511064878801074),(1050,131404458336377),(1053,25635987503),(1055,1139528367697231896),(1056,1878069770197835802),(1058,15385071001762416369684),(1060,25301041214),(1061,76473450461726246140805320),(1073,871547570167767815652068655136),(1075,562200971036788620874247733978734998700076),(1077,210015110029359),(1078,22064667280066536146149396),(1079,25636610095),(1080,25692699239116721896062996),(1081,4612235524108890841148),(1082,9187586566722411831477),(1083,9187586566719794487465),(1085,68723839303705),(1086,2474733777227801225469692737691669),(1087,26296350424615403810635796),(1088,136901614182424),(1089,12986944723789791436832),(1090,4706083592785844875715963922743428),(1091,13134568224772871036973),(1092,520009945222609323363217699915919666921516),(1119,1139537157682937943),(1129,210015110176847),(1131,71335183677961894102401192),(1132,4501514517374382506016),(1137,1044962114592628775),(1138,10330505479785952739345),(1144,174278633439308),(1146,31133049971391631775154196),(1148,12544240881519320178708),(1149,1540287703248683081),(1150,1441214007527940121),(1151,1139548160517644476),(1152,8523404684932469547160),(1153,4990047236500344315688311944708230),(1154,193520556703769),(1155,846777897163497605),(1156,25636610110),(1157,188022327517206),(1158,114860497212369227316109380),(1159,13134536697922923634729),(1160,25636266046),(1161,76473745600614878980538480),(1162,3416421),(1163,309518863286488021993932832784),(1164,115456917283210309908570156),(1165,3210048738393241862164),(1166,3210048738393241862152),(1168,11363577188362718978073),(1169,7859182273494592667801),(1170,6936804533563708219540),(1171,3383639),(1172,141298586280021),(1173,3416445),(1174,3121505),(1175,4612235516962065317968),(1176,4612235516962065317920),(1177,4612235513113774497824),(1180,1720442135448969278),(1181,3210116292387652419604),(1182,14905478154053432549408),(1183,188022327238678),(1184,1531274456680013844),(1185,13577312605485356417069),(1186,3383679),(1187,3137917),(1188,31133160660864922755940356),(1189,37783433377477284535599152),(1190,188022327394329),(1192,23690330174),(1193,14094753691269427855407),(1194,77380587629366377950445736),(1195,27203967239142594794635270),(1196,11363433067675876753413),(1197,65976335400984),(1198,762601591975086493424551100422),(1199,65977140707352),(1201,12101573072442572177416),(1203,31133566511758590756855830),(1204,1715907196182986784),(1205,1720563081526566937),(1206,33854018585810625662386222),(1207,549499634189041696),(1208,210562986934304),(1211,549474892828344352),(1213,13134536690778379984932),(1215,3416405),(1216,1139547610426122409),(1218,106115288473640),(1220,101709120864280),(1221,3579082729299630407712),(1222,3514721),(1225,19647332235247982129446932),(1226,25636610158),(1227,3121493),(1231,1032513327947685111154065711186),(1232,574473999819255121857583775766),(1233,29319845709414273399390228),(1234,1062977070778040389),(1235,2892085),(1239,13490135124),(1241,3137857),(1242,544971293200875552),(1243,495431697299800096),(1245,10330568534578782437383),(1246,14906410425564845744160),(1247,1724940787072729168),(1248,732949363068038787095003955209),(1249,9445872508951536042172),(1251,66526963695648),(1252,3320765255823988736044),(1253,103366442524819),(1254,959370087072440467),(1255,8782563163659615729223521450131462),(1256,1153060609605738557),(1257,1265564827779727392),(1258,27808430103891370167140360),(1259,9445854497301805408425),(1260,140754468692149),(1261,136902151184436),(1262,9445872497403912134830),(1263,210014305050686),(1264,101715093651496),(1265,105015844151461),(1266,3416373),(1267,9445872508950931939516),(1268,33551454954395203388096516),(1269,2793781),(1271,828761848916811924),(1272,30528956027997586780192841),(1275,3514709),(1276,9297843613625530097688),(1277,9445854497302006636713),(1279,1153060609405395137),(1280,732949363068061302342146899973),(1281,29319845686892426971840520),(1282,4612149937023467724865),(1283,3383655),(1284,25636331582),(1285,25636094003),(1286,9335052421375286984858),(1288,16980353230),(1290,1657386790648389669),(1293,1153060609606820021),(1294,103916332499109),(1296,72845197092194933510815880),(1297,9445872482560236716185),(1298,77380587498735597725876384),(1300,15384967400829044949012),(1301,68727597662268),(1302,188022327394355),(1303,208915598770236),(1305,544997683828957209),(1306,136901613223960),(1307,1855518784765788192),(1309,7121289990348647751840),(1312,1603340847750471748),(1313,79171347423305),(1314,12101392913613734617113),(1315,1387141674538803220),(1318,96725429056282854917668884),(1319,1153058409308233897),(1321,3449175),(1324,10330505473189352775685),(1325,175928370536496),(1326,3449161),(1327,3579028678406580731912),(1328,29319845686892427106058248),(1329,3579028678406714949640),(1330,4464575992129231691817),(1331,3320765255821304053764),(1333,95668719894569),(1334,76171182117838041390874820),(1335,623994324093810174514053849224),(1336,3449129),(1337,544953148775776276),(1338,4612235510914415558688),(1339,37783433305410893599178784),(1340,1855551774141546556),(1341,30226466255621554296102916),(1342,544961945942654984),(1343,105561237151769),(1344,27204041026120535947534340),(1345,9335097462319832735908),(1346,391853301903335431),(1347,549501284194312233),(1349,13134545706772720951337),(1350,549492487027671072),(1351,10330568534581466963993),(1352,15385071001765033975876),(1354,54500396573407023767544348508111831044),(1355,210562987032656),(1356,626467786025566774630070681732),(1358,10920801280799883444249),(1359,3514711),(1360,14508622639543973983731720),(1362,3099287203109908037636),(1363,25637642431),(1364,140754468642868),(1365,4612122915425703477313),(1367,208915598770268),(1369,16711852118),(1371,37782916796576829731733536),(1372,4612122914324849532953),(1373,3579082717203660242976),(1374,70124818818631641123307656),(1375,33854018585804027250196524),(1376,131956697178221),(1377,12987016787981905764384),(1378,1612349146651058246),(1383,14315123807345938309124),(1384,16711852104),(1385,16710795336),(1386,14020088513050473570349),(1387,14020088513050473668653),(1388,391851654850486280),(1389,3800466176181677662233),(1390,562997787881906201),(1391,3514697),(1392,34155954870292205582041161),(1394,16711868500),(1395,12101424440460527869977),(1397,9445872499604612448308),(1398,1032498819066746063026261762116),(1399,210014909112423),(1400,12544240884268099321929),(1401,136901614182452),(1404,217709342736460),(1405,218254266122244),(1406,4612100396326377136148),(1407,227806659853984634505198206984),(1410,1531274456545517588),(1411,13909259409475521249300),(1413,633901471333153050184327233708),(1414,197370525392999),(1415,9445602263833211363488),(1416,188022327517254),(1417,125357748035653),(1419,10330613552982870097937),(1420,210019539697774),(1421,14020088513049064480837),(1422,31131979875570177766735876),(1423,34156139337732942207516704),(1426,37783433354950489835978772),(1427,1711436585126035539),(1429,29319845686892427106353184),(1433,1121528813870391480),(1434,851279296895164548),(1435,544979540276461636),(1436,828761849185280148),(1437,1121523316177813670),(1439,27808430166941764950343700),(1440,228704928890960),(1441,3121509),(1442,60479649620016),(1443,14021128846212858519629),(1445,414379000178327572),(1446,7121289988698641997972),(1448,9445746381770670342318),(1449,9076870067985173766183),(1450,455616643811156765432519368796),(1451,131957435981998),(1452,4095641104608263618604),(1453,1860043276791914534),(1458,1612350795918647366),(1459,1657386792527913008),(1460,1612356294147891270),(1461,126033652911562739270451205),(1464,188023132839958),(1468,8389599294),(1470,9076843046387410583663),(1471,846777897162416149),(1474,1080990368634101844),(1475,31133418915284153847250952),(1476,77380587377133459514589332),(1477,1022420481855627428),(1479,12101573059248096681992),(1480,1022418282630906004),(1481,4612194984565083340848),(1482,8892371100950437871782),(1484,12818817145),(1487,633901773785977887723682726069),(1488,8117414159882596286597),(1490,14094452003978718593133),(1492,25636610113),(1493,66524815949856),(1494,6247616059698279057990599152410644),(1496,125355601207437),(1497,633901773084911518939671339176),(1498,7121271971551084273725),(1499,1837530776884428881),(1501,227056735281190),(1502,1711436585461653564),(1503,4464621025927622893593),(1504,106115355779088),(1505,37480722248671019093557292),(1506,15054128493344745799712),(1507,563003285909782560),(1508,436899197338763296),(1510,15090697706921468829704),(1511,1711436584052031547),(1512,1261054627055607827),(1513,7140101456226975225653219201122329),(1514,1531277205727518788),(1515,1585320401255964704),(1519,3579082728198776291348),(1521,25636118587),(1522,193520556802073),(1524,235851754373152),(1526,99135643833552435346219033),(1527,12987016787981905797152),(1528,3129403),(1529,14647975849153043628057),(1530,66526963793945),(1533,188022327492633),(1536,564567156693471051244407005344),(1538,3088713),(1539,33852284393686771224117264),(1541,33853465129440271045066768),(1542,33853243727977340482420752),(1546,33853944789827131569438764),(1547,2324523968508660645906),(1548,33853944789819433645621292),(1549,15385134053259932745778),(1551,1878069770868924493),(1552,1711436584052072507),(1553,1612345298024325127),(1554,1612345298225864751),(1559,544953148775759880),(1560,544953148775776264),(1561,107606942186589563183054925),(1562,693272113813509267138646638617),(1563,1603340847884836932),(1564,563003285909766176),(1566,141295566585920),(1568,1116994422614433833),(1570,990910129817288852),(1571,77380587498735597255950484),(1573,3579082717203525926944),(1576,1819489987478298665),(1577,1950127362490720288),(1578,53330676514869),(1579,13208332681418425835527),(1580,115455736538452910642937900),(1581,1531292598890307652),(1582,1139540462862188716),(1583,1153058409375268966),(1585,3579082728200118468628),(1586,25637544058),(1587,1153060609606770876),(1589,9445602261634254364733),(1591,9076883578782177681577),(1592,1585335794821406752),(1593,74357498236005667501834387),(1594,9445602263833815416977),(1595,3579028655863706583048),(1596,138544975421525),(1597,131957436063918),(1598,37783101282034714451451940),(1599,13466573575556983988228),(1600,6815166954715201037145109479039009),(1601,108211847827261846859669536),(1604,544988887400448032),(1605,1585320400047513617),(1606,1724986965352947794),(1607,563012083076882480),(1609,9445872513900143747292),(1612,3579082729299630096406),(1614,1603411766250586180),(1615,544997683828957216),(1617,13208377720165357969481),(1618,11363685274753373192237),(1619,34155954870292205112139808),(1620,34156213124709237045723168),(1621,250093207781356229803358027796),(1622,37782510945686459863269398),(1623,3800484193329906098249),(1624,103374078441400680801665031),(1626,8892375604550803300525),(1627,1153058409979633848),(1629,27808503967456346931142676),(1631,9445854497302611009720),(1632,1121526065091354820),(1633,3210116288539160379400),(1634,886464203846011348504621383687),(1637,1121527164602982497),(1638,1153058409308528824),(1639,210014909112399),(1640,1842020078028251140),(1641,846778190912226228570169745412),(1643,161084493905996),(1645,12101573059248096747537),(1646,12101455965657785245703),(1649,945901042579129439504902488117),(1650,12544240884268099248148),(1651,1603340847884836900),(1652,12147925126),(1653,4612122917624860639254),(1654,67078330368062),(1655,68727597809726),(1656,633883637721715640168799756436),(1657,9224480049372071608498),(1658,4612194980714980483113),(1660,9335178538107838931125),(1661,193521630584849),(1665,74357830281905344559308966),(1666,30830486416546749686530052),(1671,5192923329041194570895914067009712),(1672,9187347846801680384148),(1674,9335137996365948010660),(1676,37782363340203724858834988),(1677,70124818773587398310961287),(1678,1585329197751148561),(1680,563016481458937918),(1681,175926223011865),(1683,633895424932924320242417828000),(1684,138554573168781),(1685,1157557610485874752),(1687,13577312605486161862673),(1688,1135039063399170237),(1689,13577312605486631624745),(1690,11363757335096190189604),(1691,5213205741062439599101694346436777),(1692,495449290693918752),(1693,9445854497302006735029),(1694,1139543212245655733),(1695,391859901187923993),(1696,1062977070777794597),(1698,990898033041555609),(1701,228704928890905),(1702,126035018141776923609833493),(1703,9335174032860353724600),(1706,8389599297),(1708,1139548160517439581),(1711,8560320698775009263765),(1712,96718677692073663508422681),(1713,131957436039345),(1714,940942028867029695485570678852),(1715,12101573059248096878609),(1718,7261914757906635710466344683380773),(1719,563009333559468064),(1721,9445872500154973159584),(1722,108209708004949294739423238),(1723,563010433071095840),(1724,1139543212715376833),(1725,1842018980395655174),(1726,15385147560759206117436),(1728,14020088513049064284205),(1729,193520556646417),(1731,34155733486834876428845064),(1732,13134536697925339783204),(1734,7121298999747529801873),(1736,69218825511269061470101669),(1738,1585355586030764112),(1740,210015110439015),(1741,12544348973408069525524),(1742,1842018978516606982),(1743,123709890871500),(1744,55616823422429918951276679),(1745,25637544061),(1748,4575080795294830805029),(1749,12987016787981436035104),(1757,141304223629408),(1760,139104395829441),(1761,1477255999693332548),(1762,9224493560170953719986),(1763,1837521980522930254),(1766,4464494909193460293657),(1768,10920936384940078211079),(1772,9335174032860353331369),(1774,732894659174746258372007362566),(1775,31133566511758590756855849),(1783,13208364209366677250121),(1784,933473288400235087857793441862),(1787,16711950360),(1788,12618036865013211799574),(1791,15385147574503101579341),(1792,1720442135448633391),(1793,732948758531360015135107252228),(1794,1715907196317302832),(1797,193520556679200),(1798,9445818460804647592017),(1800,16712130662),(1805,2140029502325107515398),(1806,13577312605487772540976),(1809,11363649242107862130708),(1810,828761848916770969),(1812,3542193746401240399948),(1814,207266130042959),(1816,1085497268072390852),(1818,8560329705974398263431),(1819,12101482989454908489736),(1820,1585335794821406785),(1821,25301065790),(1822,963883583378350217),(1823,10920927384338698674184),(1824,9076870068535266394247),(1826,13577312601639481843760),(1827,1261048029516038161),(1830,12101528030949210136644),(1833,13577366650333441073200),(1834,15385134050510213890067),(1836,66524815949849),(1837,1121520016099434630),(1838,1603336999258267693),(1839,1842007985816510510),(1840,1860043276791914558),(1842,31131795439656287464644612),(1843,107598198429891477224464425),(1844,1711436585126027349),(1845,250091091644622525645818544165),(1846,1112492474403037348),(1847,10920801280799883427865),(1851,68725986828341),(1852,162179173105668),(1854,309518561313305554164793163820),(1855,37783101282034714451525705),(1856,563010433473765449),(1857,4501514517374382506009),(1858,1585329197751697481),(1860,25636487233),(1863,16711753824),(1864,309521886043794948981476966473),(1865,4501514517373711433798),(1866,13577312604386918735920),(1868,11363649245956354228265),(1869,12544240880419607224340),(1871,222852783928994738480156295172),(1872,115456917242671316058193964),(1874,210014909030479),(1875,126034243319974085320417305),(1876,12544348975607361216585),(1878,1540287703517159497),(1879,10920963408737201324040),(1880,10920927390935567114248),(1883,210014103412795),(1886,12101424440460393652249),(1887,10920756244804012417032),(1889,11806425149670295044137),(1890,15054128499942889365536),(1891,1711436585125765173),(1892,7707625167041774001019491640000556),(1894,1153060608667254845),(1895,11806425149670295044141),(1897,1657386792661942317),(1899,222105711403052),(1902,106115288703000),(1903,139104060448961),(1907,58488547110658666822460959487942819872),(1908,1612356293946564646),(1910,33551012273072582468943916),(1911,4575080794195117850668),(1912,13577312588992682000429),(1913,1032498819066746063026261762121),(1914,107606942186586264648097828),(1915,74357719596934553157288071),(1916,10330568516986596392967),(1918,13429734148748914294845),(1924,1139548160853287093),(1925,15237452008780970213426),(1926,210015110160455),(1927,14094852772111974023247),(1928,16711360584),(1929,13577312604387119996969),(1931,14020088513049668362285),(1932,1085493419445690537),(1937,83568588398613),(1940,1711436585125773371),(1941,98966247743509),(1942,7464233777429512374122667938791500),(1952,1040457421158686884),(1954,1819489987679658030),(1955,8264952076524132671509),(1956,1603338098971279396),(1957,8855247886883912065045),(1958,8412399899736201928725),(1961,13134644792563807584292),(1962,1040457421158785193),(1969,900803494196871191)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2692074 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ae085842b0221 0x90417585990389 0x166472e8a2e838b 0x26523bac92b122a) (w 0x394c3f487e3928a 0xc747028f288fd3 0x3464230481985c6 0x1f1436489f705c6)) (q (w 0x1554410850d0a3e 0xdec01e85b70436 0x3ac45228e53032a 0x1d6c3f5874f153a) (w 0x184126858b0dfe 0x65e0cb8aa08437 0x15562cb84d31d21 0x2a520a0c14117e5))) (q (q (w 0x1abc3b983c5168e 0x2cec30585a88d93 0x6ec737819502ce 0x182e0308a5d14e2) (w 0x2a323b9c99705dd 0x1904445c3230296 0x24d622b8c34923f 0x9521f7c3ef024d)) (q (w 0x305c60d425594ba 0x3b43d483fb157e 0x13ec4c582e30642 0x71461c8a8d1932) (w 0x24de320815112de 0x115c78b8f0f18b1 0x1d044958927128a 0x19043d987a90f4e)))) (q (q (q (w 0x2724629882a929f 0x25a478b496198b2 0x21ba4b2c2eb0482 0x15824b4c4571366) (w 0x25ce39b873f131a 0x11820b5c16b097d 0x187a4bac4cf0886 0x1fb20f7c1ef0166)) (q (w 0x332c2db8d330c16 0x1924bcc24d0842 0x25a40668015033e 0x437d81510856) (w 0x104c1be8a62802b 0x222a0cfc96100cb 0xdfc595497d899e 0xbac5ac49838826))) (q (q (w 0xf1c32f498785c6 0x24624c5c641155e 0x3c45b8498f9e2e 0x265e2678be49323) (w 0xf2457c82811799 0x2f5c44187d517a2 0x84c10b85429333 0x252625989488a87)) (q (w 0x134427b83d90cb5 0x3c423a89489337 0x26624a4c145129a 0x6453e4999828a) (w 0x7d42ca499d8026 0x13244b649a9842a 0x6d60da89c29357 0x144c3278f190fed))))) (q (q (q (q (w 0x1fde41084648c9f 0x26b613f80d11a21 0xc1c17d81e904d5 0x7cc77649b184de) (w 0x28245f88e0b09fa 0x26343908e891076 0x1ffc4048741128a 0xc8c0a589b51016)) (q (w 0x26ce1ed8b1a8e43 0x32d24dcc1450fe5 0x1cd24e2c5130aae 0x357c1554735828a) (w 0xc46349ed9716 0x25fc2ec8b4093e7 0x27d62678463164a 0xd424fecb6915dd))) (q (q (w 0x21e2507c2df02ae 0x2144344a13860a 0x11cc3118877197e 0x1a5415888b70962) (w 0x26c41a8486990a2 0x1e644484877860e 0x21dc44f88951126 0x128442682b10d2a)) (q (w 0x226c44784a7092a 0x118a3cccf1110f2 0x89c50e49b1899e 0x82c1df8a210bce) (w 0x9bc1a7835105a2 0x82e2bb86950576 0x195c21d8da30bf5 0x25144328b171066)))) (q (q (q (w 0x366c3c3877d0dc2 0x15dc34a8893018a 0x150444f420b8416 0x1284448820b044f) (w 0x82e24a87991136 0x223a168c5eb03fd 0x15f4788884d0416 0xefe0628b4a8417)) (q (w 0x10ee24a84a10a81 0x31426784431975 0x24ea2f3c891027e 0x17ae078813f018a) (w 0x179c2f5815f1189 0x10ec44f88930416 0x12844478495111e 0x179e788884d111e))) (q (q (w 0x30e405c82df1a21 0x184444f84cf0eb2 0x2154429883f12be 0x15dc24a84a11a76) (w 0x17ae34a862710a2 0x24ea32bc5b71615 0xc1409f82a50172 0x184409f85eb01e2)) (q (w 0xac434a85771a76 0x223c43c84a11122 0x82e788820b0bce 0x22d4248848b10d1) (w 0x17ae24a88928aef 0x179c43c820b0aee 0x15de44d820b9e22 0xfd401a89491a09)))))) (q (q (q (q (q (w 0x11f423a84fd1c16 0x1b84493898d0966 0x30c440587ff1012 0x39521fac62d19d6) (w 0x31458345e784f2 0x21561a98d408f33 0x266c44481331081 0x19045bc853709f6)) (q (w 0x20244c687ff128a 0x20044958aaf03f6 0xa52099c4cf0c52 0x21061768a2f03f2) (w 0xfd6078814507e9 0x28aa0c4c18901b9 0x33b2434cb79176a 0x23522fcc5f90b6e))) (q (q (w 0x134473e4889917e 0xb41f88dc4917f 0x12c444a822b08d6 0x9d444689d70d2e) (w 0x2e414a829105d2 0xf2c1e685130c42 0x1294250846f14da 0x61443c8d9b1122)) (q (w 0x144c2b380b902ce 0x22421f8c89f1126 0xfc42d4846f1b36 0x20ac41186bf12fe) (w 0x225432085e30cfa 0x1a2c34b889b113e 0x224c31080b90e02 0x17bc53743f1999a)))) (q (q (q (w 0xd042a083bd03ba 0x16a4296846f07d2 0xef666685130ace 0xd4c2378d7d1121) (w 0x17a433e852b1046 0x2254320802d0b6e 0x11ae66685130d26 0x11bc448844310e1)) (q (w 0x17be17480b906a6 0x8ac073800b1cb5 0xa4c26788950956 0x159c31080b91122) (w 0x1a72149c8790a26 0x29b41e58293093a 0x227c174846b0bde 0x333444985130ace))) (q (q (w 0x9c0b383f1111a 0xa4e1de818510f2 0x61414981c90a81 0x1c7a0e4c893077a) (w 0x223417482950fc6 0x16dc0c788790576 0x8240b3829f004e 0x225466085a9005a)) (q (w 0x144c05c849d08de 0x2c03142938ab2 0xd0401381c101ce 0x223455c8895094e) (w 0x21342ac85130576 0x21e41498891022a 0x102c1d9839c80c7 0x2c188852b0352))))) (q (q (q (q (w 0x63c07381e70412 0x15642898621004e 0xecc63980e68017 0x2c2d483410052) (w 0x1564289862100c6 0x1d62005c293022a 0xd041cf857d02a2 0x2c158829f111a)) (q (w 0x156428980b908e6 0xa4c4488115109a 0x275409f812c8017 0x824295835306ea) (w 0x21940c78b3500c2 0x2ae4057888d0576 0x9c267887901ce 0x223c1a08895053e))) (q (q (w 0x2c44984950922 0x45442682931122 0x2e2ac85130172 0x1c9a013c6950ba5) (w 0x187c13a829117d2 0x1ada014c8790cce 0x79c63d85d3081e 0x2be73b888c80c7)) (q (w 0x2252073c29d0261 0x144c34985e9005a 0x25e443241158ab2 0x213414d82b5025b) (w 0x224c08182b91136 0x34ea149c4a50916 0xa4c446829d8d16 0x129424588930206)))) (q (q (q (w 0x20c2149c5590c42 0x2d5c1e881eb0506 0x2400381a91202 0x1e2a085130e5a) (w 0x16ac2e981e711ad 0x1e28980070796 0x34ec003884b0369 0x13cc310868b13ae)) (q (w 0x12642ac8513005a 0x2644782930a82 0x1f74299884b1925 0xb42e881048353) (w 0x2cea0dac5590a26 0x2cc3918a0d0902 0xf44418845305a6 0x188433b86730b56))) (q (q (w 0x20ca141c7dd0a26 0x19ec04e82df0d46 0xfac54185ab039e 0x174c6b183d10462) (w 0x6d407e82830c96 0x3cac289802d09e6 0x224424c884d111a 0x1d5c0d4889b199a)) (q (w 0x242a085590c42 0xf4204ec88f0526 0x160c26f84ed07e6 0x1ea41aa86e112fe) (w 0x131456189a30f66 0x6a444d8421013a 0x5442ac86210eae 0x2134004888d1e56))))))) (q (q (q (q (q (q (w 0xa4c44885410932 0x26944d1409d911e 0xa207ec4c50cde 0x59c0c3800d08aa) (w 0x3cac0a88cc10b52 0x22444268009111a 0x1c71a889b0842 0xb424c809d0d0e)) (q (w 0x1564289862109e6 0xa644782930a82 0x840ee82351689 0x61e2d5852906ea) (w 0x8940ed804918ed 0xa40c38c5d0346 0x1c21087dd01fa 0x27431d86871136))) (q (q (w 0x16dc27986211e56 0x22442ac8513005a 0x2134004888d02a2 0x223c14985410932) (w 0x34dc096889a800f 0x126442685130d0e 0x223444782930a82 0x226a014c0070012)) (q (w 0x255204ec88d12f2 0x27ec432809d1096 0x213400480070052 0x223c14985410932) (w 0x1502003c5590c42 0x12442a04009892a 0x1c44a849d0053 0x1d9444640078876)))) (q (q (q (w 0x110c003889f013b 0x127444884911126 0x3f644a84ab109a 0x367a023c0470bf5) (w 0x8a402383ed0b96 0x4aa096c5130a02 0xf4417c812102be 0x4862d285a303da)) (q (w 0x14b42fe802b0869 0x173416881210a56 0x4b400584a70b96 0x1a4c59985131a76) (w 0x1564003889f093a 0x141c02341218c42 0x34ec09681210812 0x18843498b3301fa))) (q (q (w 0x225424885590a26 0x14b40c688d6808f 0xf2c53685b306ea 0x152c0f381a7073a) (w 0x3f628983110a9a 0x14b40ae802501cd 0x34bc2c488330a56 0x93430587ed0bc2)) (q (w 0x21342898d3b111a 0x15f4432889b0956 0x124402380fd0b6e 0x156444a849d094e) (w 0x227c666800b0c42 0x19ac4e74025800e 0x59c232878712fe 0x110c295852d06a6))))) (q (q (q (q (w 0x7bc17c84c081cf 0x34a40af81290262 0x21e479582c101ce 0x224c2898535004a) (w 0x12ac42680611122 0x11c2be88651136 0x156444a849d0922 0x227c666800b0c42)) (q (w 0x28c4194025800e 0xd4c1018021171e 0x29b42d983750ebe 0x250469483ed0f06) (w 0x224443c8f2b01ce 0x131444d884d00c2 0x14ac6c8852c8043 0x1fb42f0858909ce))) (q (q (w 0x34ec446824d0c16 0x9428285010042 0x12ac42685130a6a 0x15f4432889b1126) (w 0x124402380fd0b6e 0x1c44a849d094e 0x272010c6210ab2 0x1c44f80210d2e)) (q (w 0x224c22184ab109a 0x225424e88910922 0x7243b7820c8043 0x1a5c28485030b92) (w 0x1c2ac85130c76 0x225424e8491094e 0x57410640258042 0x1a8c57e8833098a)))) (q (q (q (w 0x21e4795888d05d2 0x33344fd89d70016 0x1564310889b004a 0x129c2be8007113e) (w 0x12ac426849d1122 0x2232012c021112a 0x9434989d70232 0x124444888930042)) (q (w 0x863108895093a 0x220443c8ab91119 0x188466689fb13ae 0x84003889f0ab2) (w 0x35f44118994804b 0xd4c0c2887905d2 0x17a4446852b0a5a 0x16dc003889f0d2a))) (q (q (w 0x15642898021005a 0x36541064047804a 0xdd46be83e70f52 0x15643b784cf06a6) (w 0x2adc09f820c813b 0x3304536858907da 0x108443c82e9013a 0x12b40e4888f0ede)) (q (w 0x8444f84cf0932 0x1c012863b0b92 0x11c44d85590a26 0x1dba04ec88d1122) (w 0x15642898f550272 0x366c3f1877c81cf 0x12b424a8f2b1126 0x2bfc24c8f2a81fb)))))) (q (q (q (q (q (w 0xdec55e80491c7a 0x9c11581eb0346 0x223c21084cf0c42 0xdd41e583531136) (w 0xb42db80e701fa 0x18ec2e4889f0042 0x1c4488047004a 0x2132013c5590a26)) (q (w 0x227c446809d1572 0x172407388790042 0x156428980470c76 0x2760038891004a) (w 0x33043208589125d 0x223c210809d004e 0x172444d80e701fa 0x133c012863b008e))) (q (q (w 0x16dc003889f1122 0x15642898021005a 0x20a44c68904804b 0x1a5444d89950842) (w 0x1c44f862113ae 0x144c010802d0b6e 0x223c252884d0ab2 0x34d2013c0250942)) (q (w 0x193c679887904ea 0x1afc2348167030a 0x20ac295852d06de 0x1a744ca85cb0bd2) (w 0x13cc003889f0c42 0x144c010802d0b6e 0x9c44680250ab2 0x2760608e9e808f)))) (q (q (q (w 0x162432082431329 0x39e43c889f111a 0x1afc5298a2d0519 0xdec4ca882b104a) (w 0x14b40b381c11676 0x27ec43c82e901ce 0x9c4468047199a 0x1884012848b1126)) (q (w 0xb42db8007113e 0x962ac85130042 0x1c44f80af10f1 0x322c36740278042) (w 0x814098884d111e 0x110425284a108de 0x2244295852d11ae 0x197426284cf0b12))) (q (q (w 0x177c44740478cbe 0x133c32c88910942 0x128407e8890815f 0x11c0578e85111e) (w 0x9401386951136 0x263441387810c82 0x2654411892b1052 0x1564289802d0b6e)) (q (w 0x9e0108007113e 0x7fc46b822900c5 0x4fc0a785891066 0x13dc4b7865b0822) (w 0x24ac414898d0c82 0x18e2db89951046 0x4ac04482d903d9 0x20cc36787a50262))))) (q (q (q (q (w 0x226c2bb85cd1916 0xb7c03184c5015e 0x9415e8047109a 0x263441387810c82) (w 0x2654411892b1052 0x1564289802d0b6e 0x9c666800b0042 0x2242005c007113e)) (q (w 0xba4252865f099e 0x3334005888d0582 0x2654411892b004e 0x1564289802d0b6e) (w 0x19040108879004a 0x2982005c007113e 0x1914210837b028a 0x188469d86951136))) (q (q (w 0x2c2ac8021000e 0x125444780610916 0x944328499109a 0x9c36a888c804f) (w 0x122c426888f1122 0x1c44f8499092a 0x9e01288650042 0x4544ca8c8d0a55)) (q (w 0x144c010802d0b6e 0x110c003889f0ab2 0x267c3f54047999a 0x10844a58e1d0b12) (w 0xadc023889b049a 0x16dc279888f0962 0x15642898021005a 0x227c005802510ca)))) (q (q (q (w 0x224c4488443000e 0x205c4264047804e 0x227c4488047095a 0x8401685b7000e) (w 0x25ba023c5590a26 0x11c252884d02a2 0x8401685b7111a 0x366a023c5590a26)) (q (w 0x1284426889102c6 0x2634742888f095a 0x2654411882912fe 0x18e69d86951136) (w 0x224c0318641008d 0x1c44f8621004e 0x144c010802d0b6e 0x258a013c00b0ab2))) (q (q (w 0xb42db8421045a 0xf22023c5590a26 0x104c552871b002a 0x22340a884fd0222) (w 0x7b4017827d1a22 0x173465a8903061e 0x11d4023889b0b96 0x294c52e8781131a)) (q (w 0x20a43a086e10e0e 0x26544158825104e 0x2134447889300c2 0x1294250848b01c6) (w 0x133c26484d11122 0x227c3108535004e 0x8401685b7000e 0x9443285590a26)))))))) (q (q (q (q (q (q (q (w 0xc5a003c00b050a 0x21e2005c4571e8a 0x1be43d440159cee 0x3146cd402189f6) (w 0x9e174887a804b 0x772023c95109f5 0x59c3ad82351b86 0xd6426781491726)) (q (w 0x223c448842118fa 0xad42c584950916 0x5140d189a080c7 0x223c21080e30c66) (w 0x224402284a1109a 0x1a7403188931252 0x225c2b3862113f6 0x226c44a889f000e))) (q (q (w 0x3b1c437871080c7 0x1e9c495894515aa 0x88c27e871b0f52 0x13440a284210c82) (w 0x223c210892f0992 0x162c25284a1109a 0x21e444d8007112e 0x225444f864100c6)) (q (w 0x1a847888f2a815f 0x2bc44884cf1696 0x225444d8007112e 0x3392057c063113e) (w 0x223c79584cf0ee6 0x122c24a84991122 0x1c44b80af1126 0x18c44f88951136)))) (q (q (q (w 0x224408c889280c7 0x45a057c4a50932 0x224c073c4cf0886 0x12b424c8891111e) (w 0x3c403140fd894a 0x225c44f80fd109a 0x45644a889b000e 0x224c24586a11121)) (q (w 0x227c0038897022a 0x2c9208ac89b112a 0x133c3208d6f0202 0x125444888930886) (w 0x213408a888f0942 0x227c2c5806301fa 0x225444d8007112e 0x150410f89fa80c7))) (q (q (w 0x159c31084730206 0xc4c483800c81fb 0x1ab208ac2b50dce 0x25fc4de8e9b088e) (w 0x1ea402780570e82 0x108427e8a5f0f66 0x21e4795835902a2 0x225c4268981111a)) (q (w 0x16243624121800e 0x131456f87eb0cf2 0x36244d187c5122a 0x2e2c15281670172) (w 0x38d4309861b0a1a 0x48415a8313022a 0x224c245889106b2 0x2bc426815101fa))))) (q (q (q (q (w 0x2604447888d0842 0x14d444a80630876 0x226c00388970ace 0x9b46938b5080c7) (w 0x3d4c419816702ca 0x1e0c3ad87c319b6 0x223447c87e10576 0x24a444f81191e56)) (q (w 0x224c2a0835902fa 0x12442be8891109a 0x18c279849d0956 0x226c00388970ace) (w 0x3cac589846480c7 0x4564dd895c81fb 0x225c5898a4101f9 0xf440f86e281fb))) (q (q (w 0x2b7c2da87531bba 0x1f1c3e287070d7e 0x162c43c81710a42 0x1fb2090c86500c2) (w 0x5dc78986dd04aa 0x162c04281510842 0x2234371828500c2 0x225c09081298562)) (q (w 0x225a090c45910ca 0x116443280070252 0x377401e881e8253 0x18437f875b0b6a) (w 0x2a1c4e4412d82e2 0x134424588930ae2 0x4b449588150d62 0x22543d082e505da)))) (q (q (q (w 0x4a443c8171093a 0x14d403081210bfe 0x226c2c5806310ca 0x4865688007112e) (w 0x18c25080a51565 0x486090889f000e 0x72a094ca5b1119 0x245439b89450646)) (q (w 0x4a444681710e72 0x93405284a7112a 0x226c4468cf5113e 0x1c44b806310ca) (w 0x4a424688928253 0x4844268a35057a 0x4a624888948243 0x8dc43c812d810a))) (q (q (w 0x225c0318865111e 0x21340908891000e 0x224c24a88930932 0x3cac0e880248273) (w 0x1444f82b113b6 0x154c5404149909a 0x227c2678443167e 0x190c4984163800a)) (q (w 0x3674026819682ef 0x5dc5db89c919a2 0xb8c20f841702c6 0x71439e8173163e) (w 0x2234126816382a2 0x133c2c5884d0292 0x22320a4c005113e 0x3fc15e8a3519ea)))))) (q (q (q (q (q (w 0x213411b857c82e7 0x2020bec86502e6 0x53438381fd0e9e 0x2b5c4b2816d103a) (w 0x1c2c4e486c705d6 0x1fa440c85bf0b82 0x134c2c5824d0c82 0x206002889f0996)) (q (w 0x225c22181170af9 0x204002889f000e 0x5240be89db111a 0x1444f8173109a) (w 0x225c09088910272 0x18c432889b000e 0x6cc05c82d48103 0x24ac3f08a9102ba))) (q (q (w 0x22342c5821b122a 0x225c11b887906b2 0x225420a841d10ca 0x48621288330842) (w 0x22540908029113d 0x116400386210842 0x1504002812c8053 0x162c3ae412188b2)) (q (w 0x21e40148121113e 0x21940038897046e 0x133c0b14029911a 0x129c24a88951126) (w 0x93400388970b16 0x26004889e8243 0x2234014888f0242 0x2bb2014c45910ca)))) (q (q (q (w 0x1d6c1838bb3098a 0x108411b8bed10f2 0x125444a888f1626 0x21942a0868b0922) (w 0xa422c8007112e 0x21e4239812c8243 0x336a096c897046e 0x7a43f08bc10eb6)) (q (w 0x20c18283510172 0x39fc44a869702be 0x21e409688930886 0x225c4328359046e) (w 0x110c32087ba8107 0x225426784951126 0x162c041888f094e 0x18c0148121113e))) (q (q (w 0x20400388971136 0x133c08b8f108053 0x225c002889f0886 0x213444d87ef000e) (w 0x126444940818052 0xa442680810107 0x334a040c5470053 0x13f41be87a7124e)) (q (w 0x45e030842114c6 0x1ea408b892b0d61 0x297c27e835d06ae 0x29444f858b028a) (w 0x2134030848b1126 0x219444a84210102 0x1c44b889b00c6 0xa444884a1111e))))) (q (q (q (q (w 0xa60148891093a 0x67a031c2eb0e25 0x30e44b489330992 0x3bd2040c4bf0c82) (w 0x27dc39287c3099e 0x21443c41178e4e 0x1cd2096c2370243 0x1f8a09cc42101e2)) (q (w 0x94062877d13ea 0x49a012c6410886 0x50c42b4127897a 0xb0411b820a8293) (w 0x21e40d585d7109a 0x53615d82b110ca 0x224c44681190581 0x3fc0a684911122))) (q (q (w 0xa444b849d1122 0x45208cc007112a 0x21e444682e912a6 0xbfc5a841158c82) (w 0x2d420b1c26f0862 0x9bc0b185fb0b9a 0x1b8435f8945022a 0x23e43c3877d0e82)) (q (w 0x1c54248889f1126 0x3cac11b88650232 0x3fc003889710f2 0x12744488e8f111e) (w 0x2254014855f0d26 0x3b41be801a822b 0x4347588a4517da 0x1d7c40d8ef911ca)))) (q (q (q (w 0x1e0c4fb86e10e0e 0x18447c805b0f0e 0x291466e86ee8037 0x1b744bf875f15e2) (w 0x2f40618a8f0db2 0x1504221889f0036 0x124444688651126 0x2c4c08a8d3b13f6)) (q (w 0x225c2eb8e8f111e 0x1a4c24e8891000e 0x188444a80290abe 0x17ca00dc8951bee) (w 0x1df42c4894518ca 0x133c22184611d22 0x16e320889106b2 0x224c24c812d1099))) (q (q (w 0x10444f84115912e 0x157c08a844300b6 0x133c00388970052 0x27c202dc01b1122) (w 0x2144264119899e 0xa32042c8930932 0x21e40b882e9022e 0x225c3048443010a)) (q (w 0x104c4a28918822f 0x45c23081190efa 0x16c34a888d0cc6 0xa42eb85350c82) (w 0x22441ac801b099e 0x1b2202dc007112e 0x179c4a28adf0a32 0x1bf438289151256))))))) (q (q (q (q (q (q (w 0x153c0ca85b50dfe 0x14d41bd837d0706 0x301a08bc0610c82 0x39bc3a98c8b121e) (w 0x1afc48a87a706ee 0x1e4c3c589270e0e 0xb4286811708ee 0x5c4014855f0bae)) (q (w 0x45e00d8007112e 0x1d4c65880ad0851 0x294c1bb8e6f0b6a 0x209438386bf1256) (w 0x1840b8882b1046 0xba40a88080815b 0x2b44ca85b7022e 0x225c0b8853500c2))) (q (q (w 0x206320801b000e 0x204056c4a51099 0x20602d8ab300b6 0xd0a042c08510f1) (w 0x24cc2648961129e 0x190449b896912ca 0x21d4056888d02a2 0x18840408879010a)) (q (w 0x6c014855f0bae 0x20602d8007112e 0x25944b48933033d 0x2234056806102a2) (w 0x21e404288750892 0x6c014855f0c42 0x180402d8007112e 0x30453340858102)))) (q (q (q (w 0x18dc4998a8500ca 0x112c224814500c2 0x20430086090036 0x2acc0428007112e) (w 0x16e02d80ad00b6 0x2bc4468695196d 0x2194014884d1102 0x1a54527406580b6)) (q (w 0x20602d88650052 0xc744ae89a710c5 0x21617481910642 0xf2476b89731ac1) (w 0x30405d86af0d5a 0x2a143208933010a 0xba40a88c390992 0x2654053896c810b))) (q (q (w 0x204440d8945131a 0x132404281df1e2e 0x122c4498c391266 0x5441748ab91122) (w 0x24cc4d540858c82 0x2654437856109f6 0x263440889450c82 0x265c44840af9036)) (q (w 0x263405788930916 0x2be2eb81511036 0x2e40358a431345 0x186c2a782a50bda) (w 0x340d28e350736 0x197c16f89071396 0x122c44884cf06b2 0x21e44fd864102a2))))) (q (q (q (q (w 0x2bc31085d7010a 0x21940328081111a 0x6c003889700b6 0x1ae29a80290abe) (w 0x27bc0f385cd0ff5 0x21e403584b101c6 0xa42eb8535010a 0x1c44b865309e6)) (q (w 0x3fc02d8865073e 0x204446801b00ca 0x19415a801480cb 0x16c4328081111a) (w 0x17ac44740158036 0x3c3c4c7405b802a 0x27dc49389451036 0x133c22184610efa))) (q (q (w 0x3cc4f440658c82 0x32641b08d7701da 0x110c555806502a2 0x12b4448884d099e) (w 0x15dc446888f0942 0x5400388970a6a 0x16c00d80290bae 0x129415a8102802b)) (q (w 0x1c2398541014a 0x10ec310855f1a9e 0x16e00a889f0052 0xc8c62a89d117bd) (w 0x192c446815100cb 0x21e444b814d109a 0x45443282b51e56 0x6c21d888f0d0e)))) (q (q (q (w 0x18842af8d4f000e 0x224c24588910932 0xa400a889f00b6 0x19cc26286da80d7) (w 0x99c13885331066 0x104402e8c768103 0x20421b85fd1066 0x192040c1510b4e)) (q (w 0x2041e885cb038e 0x183a032c1510902 0x1214074847f098a 0xe640168c6f0c32) (w 0x1940a883590b96 0xad443c8f2b00d6 0x534446811510ca 0x12644268007112e))) (q (q (w 0x16c449848b1122 0x18846a7843b111e 0x6c00a889f0d0e 0xf42016c0290abe) (w 0x3cac035802d0102 0x4544468865056a 0x1264448884d029a 0x223c02d88930916)) (q (w 0x227c3438d4f0876 0x1c3108897002a 0x1e00d80290abe 0x5648c837d10cd) (w 0x227a00dc3fb157d 0x3592014c0051b36 0xb62c589151256 0x247a02dcad51d91)))))) (q (q (q (q (q (w 0x116c2924065899e 0xb62c5802d0fc2 0x1f5a035cb4305dd 0x1cea040c58b06b2) (w 0x21632083590b16 0x133c57682df1af9 0x12b424a883e814b 0x3d4c16f8b7e815f)) (q (w 0xd6448a80810fc2 0x3a618788788103 0x164a076c1d31085 0xb844c940f38b7e) (w 0x45e2bb88a0822b 0x197208cc70b159d 0x2ef2096c2ed194a 0x22620a6cd99128e))) (q (q (w 0x34641774163800e 0x21f4213416d9256 0x5ce32084cf0886 0xbca0beca971b31) (w 0x251c17741878e62 0x18044b741979b32 0x15c060810c833f 0x133c0998a2a834f)) (q (w 0x170441d85e48267 0x202c37089988353 0x1c8431841b3931a 0x7061c087fc836b) (w 0x1472071c0e310f1 0xcec3048277042a 0xa3c52684c91ac2 0x279435a89270e7e)))) (q (q (q (w 0xba436c86d70dbe 0x134435a41c582a2 0x21e20e2c6d9038a 0x132453a41c784fe) (w 0x398451b41c98c86 0x746304812c839f 0x17920e9c97f0985 0xc2a0f3c5c105e2)) (q (w 0xabc43c41e98d1e 0x7be0fc8b6683d7 0x7e64d9841d0761 0x21e20bfc17f10f1) (w 0xa9c43c41fd8546 0x816152887883ff 0x21e2105c2f710f1 0x37c43c420d8606))) (q (q (w 0x86e154887881bf 0x21e2112c2ab10f1 0x34443c40e181c2 0x35606a887881a3) (w 0x21e2072c0e510f1 0x60c43c4229855a 0x8ae13e88788307 0x21e2116c2fd10f1)) (q (w 0x62c43c4185830a 0x6360c688788317 0x21e20c7c285031d 0xa1405942318626) (w 0x90e3c488788167 0x21e200ec01d10f1 0x2e2c43c42559672 0x9fe5c8887884fb))))) (q (q (q (q (w 0x21e2141cb8910f1 0x300443c4293973e 0xa8e6238878853f 0x21e2152c45d10f1) (w 0x33a443c42a79436 0xaae68888788553 0x21e2156ccf110f1 0x351443c42af99f2)) (q (w 0xad669e88788563 0x21e215bc9d910f1 0x39b443c4045808a 0xaf678488788573) (w 0x21e2160c53910f1 0x3b7443c42d196aa 0xb561428f4685a7 0x3d2a16cc2db10f1))) (q (q (w 0x159443c42db850a 0xbe6712887885ef 0x21e2123c24710f1 0x272c43c42fd8fe2) (w 0xa6e14d887885ff 0x21e2181c2851531 0x1b9c43c4305924a 0x2ae0558878860f)) (q (w 0x21e2185c92310f1 0xa14081430f86e6 0x87e10f88788207 0x21e2188cb4d10f1) (w 0x185c43c43138e56 0xc864e68878862f 0x21e216bc2d710f1 0x37443c40918122)))) (q (q (q (w 0xd0e43b887881bb 0x21e21abc87510f1 0x62443c435d93da 0xd864d688788313) (w 0x3f21b7c9c510f1 0x3bcc43c40fd850a 0x2960528878850b 0x21e2040c08110f1)) (q (w 0x18241f1429d853a 0x4c008837388ca 0x233400388c88707 0xc0c289836c8733) (w 0xc0e7a085130ab6 0x25fc0e58c331cd5 0x17fc4888801122a 0x1a0c2e085bf0d02))) (q (q (w 0x1b0a0e5c7ff128a 0xe8a1b6c7ff128a 0x3c341d7439d88b6 0x2dac14a43a391a6) (w 0x202c35f8801018e 0xef609a8b788767 0x1c1c2eb8627089d 0x1e044048adf1016)) (q (w 0xeba1e5c629100e 0xa521f1c1bb16a6 0x3044ac43e782d2 0xe6400288d487d7) (w 0x8ac116821a8733 0x18e171806287db 0x226c44f806b0a35 0x7d4443406b912e))))))))) (q (q (q (q (q (q (q (q (w 0x6dc0fa8a2e87e3 0x2be20dbc16905da 0x3040808afb1c16 0x7d6002889e8203) (w 0xa1e4f2897f050d 0x1f6a1fdc1691d5d 0x10262ce82f30e66 0x39121efc3df0b35)) (q (w 0x13453e440b849a 0x103e6518f2c809b 0x3d22214c14b194d 0x133c0cb44318f86) (w 0x10d626d8784832f 0x10de11880d90409 0x1d4c763817107bd 0x24ac40586bf03c2))) (q (q (w 0x7c44943df9002 0x8f611d823c8877 0x2252220c0f11125 0xfd444f44478936) (w 0xe7c449884d003e 0x227422384890946 0x1fc06544478942 0x11da03fcec50856)) (q (w 0xe1c4938a07158a 0x2c9c1dd442b8b76 0x382c49684d10b22 0x112601a86ae8777) (w 0x2822229c4c909f5 0x1f4c60a86b310d6 0x115e32c859b0f82 0x116e3188c050d95)))) (q (q (q (w 0x386a22ec7710715 0x7ec1994469807a 0x115a199c2490bc2 0xb3c4cd82c703f6) (w 0x19044848873099e 0x21c0708130859f 0x11ae346850a88af 0x14b41a9816706e5)) (q (w 0x46a1b9c0c50a56 0x3ba2034c06901f6 0x281c2dc81e70afe 0x201c3c087ff128a) (w 0x11be3e587b683cf 0x84e17882131dd1 0x5ec222835519ad 0x1e6423184670032))) (q (q (w 0x66400897f018a 0x19e2178c2310f09 0x11fe31f85ff193a 0x120634682310cf5) (w 0x12f678688d3166d 0x279a25fc65908cd 0x2cc41844c189ca 0x101c3fa40b389de)) (q (w 0x8a40c18224880f 0x136e5868b648987 0x1e0a089c1130909 0x10c667283590862) (w 0x2e2a286ad0015 0x2c657c8c0b0161 0x249c46985c307f9 0x251409743fd928a))))) (q (q (q (q (w 0x1122097c5b9140e 0x3e1d883a9001e 0x227a224cc791121 0x24ac4864485955e) (w 0xc44944df92fe 0xba437544e59122 0x1a1c55444e78886 0x67e0cf8c6289db)) (q (w 0x44429d83010db9 0x934030826510da 0x26fc33f426582a2 0x7760ee88648603) (w 0x892277c68f0505 0xc3410245019426 0x141624988948a07 0x186c10245079126))) (q (q (w 0x6160c288648a13 0x97e34c825f06a1 0x142e06c8a130621 0x146606881c703fd) (w 0x224c24681331121 0x8340c4451b8a0e 0x3b61b880ec8313 0x49a106c3b7111d)) (q (w 0xbf4093c2c11762 0x2ac06c8157060e 0x146c44f830d03d6 0x4c42d5808c8157) (w 0x263427b84c50cf2 0x62c07686291012 0xa0c2778317031a 0x7ac06c815705fa)))) (q (q (q (w 0x227c28380ab061a 0x1a3c1a1408d8a36 0x3440e385028157 0x63406e40d183d6) (w 0xd1c04d81ec81bb 0x9a400e81890046 0xbf4034822b001a 0x2340b080d9086e)) (q (w 0x344186889303d6 0x224c24b851b113e 0x1a60768c888047 0xd1a046c1331165) (w 0x227c509809b9732 0x8c0ab826f03d6 0x6260f581570156 0x284c0ab82ad0561))) (q (q (w 0x13cc0f5869b01b2 0x36417b418b898a 0x3407d8da0831b 0x34418681eb0986) (w 0x13140f5818c81a3 0x3ee0ab86270316 0x3ec09f816100d1 0x2e1470e4069892e)) (q (w 0x36406841619196 0x4cc0b0406980d2 0x6fc0e6809681a3 0x189406c850b0a12) (w 0x98c105825703d6 0x25c35c80d0812f 0x1a444f8235011a 0x28aa022c4f3008a)))))) (q (q (q (q (q (w 0x3ec02281eb141e 0x227c31384f30d36 0x8c0c4849700d2 0x278a011c5071126) (w 0x1161a8834b0456 0x7ac0ab850b05b2 0x1264011889c80d3 0x281c65140239126)) (q (w 0x2adc2ff87a70b5e 0x28ec31c8d1a811b 0x130c1828263001a 0xd84034815703d6) (w 0xc4204bc2ab0456 0xac2068c157024e 0x1ca41e6812307de 0x37425684a50c72))) (q (q (w 0xd84115809701a2 0x7ac284869b0556 0x224204bc06902ae 0x7ac04b80050536) (w 0x11cc27240058046 0x127c011889d012f 0x1600280690d2e 0xd1c18c8b791139)) (q (w 0x12bc185822b04d6 0x7ac055889f08e6 0x112055c023000a 0x7ac05582ab0d2a) (w 0x1160ab80050622 0x2ae135822b05b1 0x25d4485876b1621 0x20944bf8a530052)))) (q (q (q (w 0xd1c18c86811046 0x8c07f81570156 0x22544d7864103d6 0x1502014c005008a) (w 0x114014889f0946 0x1a2011c02308e6 0x1600280230d32 0x1ffc4a288d31be1)) (q (w 0x36450980048047 0xa61cf8f10800b 0x11600385111131 0x196c6c0886f1831) (w 0x24ac6ff882917e2 0x32bc47d878b153e 0x190426784431132 0x1fbc0038005008a))) (q (q (w 0xa60418029111e 0x151c01481f50105 0x1a616388048053 0x522041c9c114f9) (w 0xdf401140ab8296 0x34634684c08047 0x376449801f0a81 0x3ee0a58e5f1789)) (q (w 0x37e454f88291211 0x1c44c831901e2 0x1504448889f0886 0x15f424e884d1126) (w 0x48e27984ab0922 0x227406e8b99113d 0x28cc44e41238246 0x5260da888c824f))))) (q (q (q (q (w 0x29e053845318b1 0x3c423d84b319a5 0x15ec4324161828a 0x219415d8dd88313) (w 0x2be25080ae8317 0x12020c6c8890731 0x31c40fa41bf89d2 0x7ae10f8aa8839b)) (q (w 0x7d2105c75903e9 0x85c1094025804a 0x3ce2e080f28427 0x245a10bc1fb0811) (w 0x13240bb421f899e 0x98e0a283ba82ef 0xe0a134c38707f9 0x143c019426b8186))) (q (q (w 0xa0e15f88648067 0x259c1c686551a99 0x35b4432806d0a1e 0x23d43c787cf0ebe) (w 0x37e43c589151e92 0x1b61ac81f50886 0x2192155c57910c9 0x5fc432426784ce)) (q (w 0x95e12b886482ff 0x2192136c26d10c9 0x15cc432426f84de 0xac62b78864855b) (w 0x219215fc55d10c9 0x158c43242c18aea 0xb662b48864858f 0x219215dc2bb10c9)))) (q (q (q (w 0x9c443242298452 0x96e12d886484e3 0x219203bc07710c9 0x1cc432407b80f6) (w 0x1c6038886480e7 0x2192037c06f10c9 0x68443241838306 0x68e0d188648343)) (q (w 0x21920d2c1a510c9 0x1d443241818302 0xbde579886480eb 0x21920eac1d510c9) (w 0x75c43241db83b6 0x64e0d5819283af 0xb120c7c1ab031d 0x6ac2c342c58356))) (q (q (w 0xc160d5858485fb 0x7120d5c1ab0b01 0x175c22741c585d2 0xc460c2852e8617) (w 0xd641c684bf1d4d 0xc5e48a897f018a 0x38fc3a980390da1 0x1840b8876906ee)) (q (w 0x5840a287d48687 0x249c40586e107ea 0x18b4404898d0ffe 0x24ac4c686411336) (w 0x58631688011012 0x30408680110521 0x1b0434286ac8023 0x229424a88a0868f))))))) (q (q (q (q (q (q (w 0xc34633434b8aee 0x8a41a443618c96 0x216c01488aa86ef 0x96c0f64383800e) (w 0x1f444fe439984ce 0x133c33243b79052 0x16442c583648777 0x28c01f809e86cb)) (q (w 0x27e0718500807f 0x135412985911d29 0x1c4c35987a30e2e 0xf3656a870c84a7) (w 0x24fc00880f5111d 0x202c35f86e101e2 0x2b54437870d124e 0x2fc4400892b0c82))) (q (q (w 0x213431687ff128a 0x218400f885287df 0x40c00f818c87eb 0x16e40c6c89f08e6) (w 0x25141f783f512d6 0x18b400187ff124e 0x14e029825287df 0x3d400080591401)) (q (w 0x191c1e640018dee 0x2252129c0010a2e 0x137409a8c9f093e 0x266c02981f8879b) (w 0xf342c9871b0cb6 0x2b54388870d01ea 0x21bc12986411752 0x224406e889f1212)))) (q (q (q (w 0x2b7c4c6878117e2 0x24ac49389450802 0x1ffc40488070e0e 0x11cc314880b1002) (w 0x14e447800307de 0x1444460801f1165 0x14c00185b904b2 0x3d61918e3a80a7)) (q (w 0x1d0a129c2e71d9d 0x43413c8e650072 0x1b840b88e2302f2 0x18440089150d7e) (w 0xe640587070ed2 0x5e605d82790521 0xd601a803b0219 0x153a01dc11f016d))) (q (q (w 0x77205bc397034a 0x14c446f411f84ce 0x9e61728a4684cf 0x26521cbc2ab1a9d) (w 0x100c1e143cd96b2 0x9bc4c28a228787 0x7b40bf81dc87df 0x212a0d0c1a10082)) (q (w 0x168468789c306d2 0x5c44bd86bc87eb 0xbec2ab83f487fb 0xb1c0d18d0287eb) (w 0x17d437985fa8803 0x100412d854f0a1a 0x100616381a30b9a 0x2eb416f83531b99))))) (q (q (q (q (w 0x3a9a204c0c51386 0x3f444b85891d9a 0x1afc4bf89150812 0x2134317880b1002) (w 0xac0c74409911e 0x10de0af8794831f 0x14b20d0c1a103a9 0x320c0c5ad0302)) (q (w 0x8240ee407380e6 0x49c42642038406 0x189c44a888f1136 0x203c35682ca824f) (w 0x22d44cc88c28413 0x6be0d783c8889f 0x3e05f845f001d 0x3c2a240c1f31de1))) (q (q (w 0x1cc0ee44af896e 0xbe41f6825b0342 0x278428c82b101b2 0x24c1e84073830a) (w 0xfe01f80a10116 0x62049c1b31011 0x105c27e40199a32 0x3ec0d7833a81b3)) (q (w 0x1c6c165831f0636 0x202c3a08dab01b2 0x3ee404898d17ae 0x3ea0d9c26b1025) (w 0xe2c6ba40fb8296 0x47a165c50f0066 0x120c4d8411f82fe 0x5fe267897f1256)))) (q (q (q (w 0xcaa17cc14510c1 0x51416180d917ae 0x20244c6880b0dc2 0xc6e1368d8c8587) (w 0x16c2161c26b0585 0xd3e0af834f04ae 0x20ca016c3590059 0xd4c26f43ed9c8e)) (q (w 0x68c0ed44838b12 0x892259c2c704b6 0x14bc1a083e90626 0x144c15f81850a5a) (w 0xfa469843138452 0x1460cd8050896f 0x1afc148885508cd 0x12fe400897f1016))) (q (q (w 0x2f5214cc3850531 0x7ec5e1859f18fe 0x179470e85e1082e 0x36ac06c8bd28983) (w 0x1d8473444c3828a 0x137e495897f18b6 0x3860708ba10435 0x2b7c6b383cb1625)) (q (w 0x13be44786311012 0xb5a280c27d0681 0xbf447142d78552 0xf2c54e8ae70bca) (w 0x1c1c313824f084a 0x1e044048adf1016 0xb5a127c62b100e 0x13445f742d79426)))))) (q (q (q (q (q (w 0x2234002884c8797 0x140e1ee8c18884b 0x141e40181fb0cb5 0x140a284c00510b1) (w 0x133c1dd8d7d1842 0x2f3a281c2e91256 0x1424454450b85ca 0x904175878c8a13)) (q (w 0x1f54334832a8a33 0x114c40586e1052e 0xa5e404898d028a 0x15c3568f450f2d) (w 0x29cc61780ef01d6 0x202c35f8741149a 0x3ac104432b8c62 0x1afc3a08a4d14e6))) (q (q (w 0x3bc02b86311016 0x202c3708a730222 0xa041d640eb8c62 0x78460a8ec68413) (w 0x3bc1a182a0875b 0x1fcc2a2810f0176 0x202c35f87070dc2 0x2b7c400892b122a)) (q (w 0xa8603086311012 0x1e3419c831f00c5 0x1f541e4871b18a2 0x202c3a08453019a) (w 0x18bc404898d0cd2 0x2ec0778100819b 0x4060a28111021e 0x327c18fc7211159)))) (q (q (q (w 0x2a408e43398c62 0xc64047813d0276 0x9b418d8451011f 0xf2407686e500ee) (w 0x2fc43ea888309fa 0x20243748945131a 0x18bc186880b0ffe 0x13cc64f88cb11ee)) (q (w 0x55c4c284b5079e 0x4cc46540a98672 0x2172054c0a9193e 0xea054c0a9193e) (w 0xee22a80f9019e 0x2240f68087001a 0xfc05080a3012a 0x55439088ad04da))) (q (q (w 0x13f420880ed00ee 0x33e3178809131a 0x224006803b03d9 0x28405180d7012a) (w 0xee136830d007e 0xf4464f80cf10b9 0x23c050403f8152 0x2614186826d0636)) (q (w 0x23045f880fb1142 0x55437284fb099e 0x271c0768bb700ee 0x202c37484f3087e) (w 0x2f5c45e87ff128a 0x2263148809131a 0x23044de803b1141 0x55427d84c5099e))))) (q (q (q (q (w 0x271c20880ed00ee 0x2241e783f30e36 0x22f46d5880b0e82 0x18a4404898d17ae) (w 0xee01f88b310a2 0xe9c3fb403f9466 0x23e27e84130113 0x1b8401f89991195)) (q (w 0x18c4404898d1016 0xb0c617403f8076 0x22cc45e80c51b56 0x20044bf880b0d7e) (w 0x2563188809131a 0xc7a01dc03b007e 0x22c0aa80a304da 0x13f420880ed00ee))) (q (q (w 0x21743178809131a 0x28cc01fc03b193e 0x28404988ca8143 0x228201fc03f0c62) (w 0x1c6c051826d137a 0x105c03b808b02aa 0x2f5c27e841101da 0x202c4048741131a)) (q (w 0x22f404a88510c52 0xec1e9803f1166 0xfe34783ee8077 0x316476b883b1369) (w 0x1c6c31487ff128a 0xd8c1c28cc48117 0x7c414686030c0e 0x293419d8d7b08be)))) (q (q (q (w 0x1afc3a0808b05ce 0x1ffc4a28a071016 0x1f941e484fb15be 0x2f5c27e84130e36) (w 0x18a4404898d1106 0x49461e83508117 0x9cc04387550236 0x55c01f884700ee)) (q (w 0x2562eb898504de 0x263427e8411111a 0x1e72050c6291012 0x162442c831906b2) (w 0xc346bc89c30f4a 0x213c41688610d1e 0x131410f808b0142 0x13f427d84230826))) (q (q (w 0x200448a803b0bae 0x20244c687ff128a 0x49408d408b8c52 0x242418c87550636) (w 0x228c4c2803f119e 0x9c405180870e42 0x108c41c807702aa 0x22c42984fd0822)) (q (w 0x1ffc4048945131a 0x23a01dc03b0c52 0x220c6178057009e 0x2634400897f018a) (w 0x1e92043c6311012 0x2242045c68f061a 0xee447803b010e 0x12043da40878296)))))))) (q (q (q (q (q (q (w 0x272415f800f0a5e 0x170444c8dc70a26 0x1a0c4ef8471112e 0xf8418c8a0b0396) (w 0x1dc13680d70636 0x226c67d8bf11066 0x1afc446889f0832 0x2b7c3ff89451016)) (q (w 0x201c3c08809131a 0x131c26784c50c5e 0xec27a813f099a 0x1122047c0871312) (w 0x23c043888d007e 0x9bc4348094807f 0x1044211820d111a 0x263409f898909ee))) (q (q (w 0xec01f862f1012 0xfe447884d010e 0x6a2043c5371241 0x201c3c087ff128a) (w 0xec0a2803e811f 0x30f41fa403b9122 0x119201fc88d113e 0x20841e48461001e)) (q (w 0xec41e9837f00b2 0xd4c1ba8bd50752 0x3e296852b0056 0x201416684c70975) (w 0x16545e188210c92 0x6c41d8835506b6 0x3c2868ca30a7e 0x38742ef8ed30b12)))) (q (q (q (w 0x25fc14c85b9047a 0x1ffc4a28a071002 0x201c3c0880915be 0x226421085150c62) (w 0xec182889b0076 0x3e099888f0c4e 0x226444b8b1314c9 0x1660348eee8057)) (q (w 0x3e01d800f0055 0x1ffc4a28ba50bbd 0x20a034c8070f02 0x272437b824502d2) (w 0x133403485bf0a2e 0x13dc04784c5098e 0x2514405870717e2 0x1e04404898d0ffe))) (q (q (w 0xc342108631100e 0x3c29a803b0292 0x1a6099889e801f 0x3e447889b001e) (w 0xf0c2fc84050225 0x183430a863f0632 0x19d41a8834d1422 0xc3417d85a11386)) (q (w 0x55c2eb889f187a 0xac73382cf111a 0x200449589151132 0x20244c687ff128a) (w 0xae0da85d70c62 0xfc61e83fd112d 0xac09985d7113e 0x18c44008915036a))))) (q (q (q (q (w 0x2132007c00f0076 0x3e318800f0126 0xae5ac81371391 0xa42007c00f111d) (w 0x1eba01fc28f1b52 0x5bc60a874b06ce 0xf7c3a98e990fb2 0x78413b8ec705ca)) (q (w 0x2004495880b0d7e 0x202456f87ff128a 0x25626484d10c82 0x150a050c2770229) (w 0x1b843e68111074a 0x104c41588251392 0x2d6469c89b70d06 0x544050819105ce))) (q (q (w 0x28e0b1889c8143 0x213479183230141 0x125424c8899111e 0x131c266889d000e) (w 0x104c2e18d388143 0x173c06983d08153 0x33e2fe85f50c26 0x35e1c786d30ea1)) (q (w 0x28644e80a115c9 0x18f2076c2bf0a59 0x16841b940f9855a 0x22ea07dc5130aae) (w 0x1c24005411384f6 0x34540c7852a8017 0x15ac2d08c930c26 0x123c44a41158d0e)))) (q (q (q (w 0x47624388948237 0x28644e80a10251 0x1122092c6011271 0x2252099c8950916) (w 0x1684067413b8892 0x8dc42640cf9926 0x62c0f48115112e 0x11cc1a5888d1122)) (q (w 0x122c2eb86230142 0x456245813b098a 0x26a209dc0c50ff1 0x34e433081470c92) (w 0x4f62dc81451d06 0x226c06287f9111d 0xc020a3c891092a 0x3a0c44c41558b72))) (q (q (w 0x289431f815b06e2 0x125444d830d0cee 0x1c26281470576 0x454245888d0d16) (w 0x45644a884d0142 0x51e47b84cf1195 0x63e47984cf1191 0xeda0c8c9f910a5)) (q (w 0xc9c2c78bbb08d2 0x19843d3898d0c92 0xf9a0d4c8d91a72 0x45409941b185da) (w 0x4ce1fc8cda822b 0x72e1bf83850139 0x2272067c64b019d 0x6a427e4115822a)))))) (q (q (q (q (w 0x25c475241a98b72 0x1d7c1f141e18826 0x124444e41e98e06 0x223208ac11503e3) (w 0x45444e820d8052 0xc8c5ef40a18142 0x388a08ac0c502a2 0x87e4f2897f160a)) (q (w 0x8fc3cb89eb068d 0x1ce44de833b0492 0x494231423d850e 0x1b6436b897f128a) (w 0x15c356893c824b 0x3140888bd1009e 0x106c7738c3684e7 0x268c4c187c30f52))) (q (q (w 0xd640ba878312fe 0x27220bac43119ca 0x18043d485c503a6 0x11c17382e10152) (w 0xc8c4458bc909f6 0x76a023c14b18aa 0x1e0418540a9834a 0x6a621081a8834b)) (q (w 0x232c45988c7028a 0x67a0e9c8531192 0x23a413dc1450b72 0xa1e7a6885911ce) (w 0xd6406281451345 0x67a14cc84d0842 0x31413d419f828a 0xa64166c8511176)))) (q (q (w 0x3e40e982871136 0x188c00382bb0d16 0x9ec45541d38916 0x228c45680c5000e) (w 0x225424581d3109e 0x9b463a41d38922 0x118c2f88582850f 0xa64207885a8533)) (q (w 0x1e042318605088a 0x1b844bf8a07128a 0x1ecc3d487a70f5a 0x10844d184ff06aa) (w 0x533 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,983027765271100895696043548713),(1,8120885333),(2,12953264180),(3,2040039),(4,136903426383996),(5,53174799086844550119644786341494071314),(7,64987585124560023428177973),(8,93097618525725993520513029),(10,2531968509808861649259167685862689661246681869074380996652),(12,4203860627723557076679684549769874286827601945),(13,33854018585800178959499308),(14,846777894210412596),(15,139102516093015),(16,37782510945671615986565152),(17,933473288400235108748984180809),(18,4169401057656674099225),(19,68723839246361),(20,16711688345),(21,115456216207843122869649452),(22,126035128889805807785943093),(25,108209191496116877589159943),(26,1261046930004410375),(27,563016479042773062),(28,933437317691585346394453647380),(29,64987585124560023427915816),(31,762608543261669300194037317652),(33,8855473093258928382016),(34,136896781672521),(35,31133418937804900763443253),(38,4464328261162229768199),(40,10920936402533069692935),(41,900786453511594037),(44,115456991061158513630101548),(45,63140865403075486146672815893079564334),(49,1842040971433844782),(50,68725986992193),(51,10330415389651463372805),(52,138546586067029),(53,9298240002411421466692),(54,3800484190580992712726),(55,110510113611816),(56,79723788017704),(57,1085493414545752104),(58,110510113595432),(59,84122371432488),(60,15101305038),(61,110511187370024),(62,139104865656919),(63,58491711198744486430295590488705859609),(64,1032497607963904402924228911156),(65,732949363769258257375692136484),(66,4612194980716792684617),(67,14094699627732531585049),(68,56493914026245098212345798353209049092),(69,1139543209829449873),(70,3936251689163288056236048085555320336771563552),(71,207265525792815),(72,1139528917520515124),(73,1697910391537475609),(74,62642404879892505651918477671822434345),(75,14228070487),(76,1022576255403432186992226877477),(77,58337607600936671668838521),(78,27203708975707365537128454),(79,959372835851370548),(80,118205553811509),(81,983142),(82,1032497607963850357529677168692),(83,63477776516432103956999991083997167648),(84,70126220762169643533131816),(85,123155503390753),(86,16711852056),(87,139104932667416),(88,446469076620690924942808319312926490542096),(89,76473634906646785942020149),(91,8781695141206379520040),(100,2535531483601038758157806876155925),(101,1842001386330562566),(102,37783396411912299812823072),(103,5192923332063693587372126399496367),(104,1139543211977056444),(105,1044961022799651021),(106,117107988783156),(107,252565762797351150817646911494),(108,1585329197751590944),(110,16980295801),(111,117108257234996),(112,8117414167029421744180),(113,14295408692),(114,117107988668468),(115,37783101282034714585768009),(116,12685000756),(117,299615644354983537676352954388),(118,8707903660214080274472),(121,4612194986215491715130),(122,25301065793),(124,9445854497301805334568),(125,6896781912779218200117640310464537),(126,881516075078474100315188273205),(128,871594416043354454721839702024),(129,1139537709519003701),(130,1153060608197492910),(131,99134869016251544262352917),(137,69520613834433500862226473),(138,3579082728198977789977),(139,1121506265894813760),(140,30226466282644251840389124),(141,14430052448),(142,14430150752),(143,72846340749789057327202344),(144,8412152194057900466201),(145,15101247679),(146,84931208256009702740574228),(147,1080987069294248057),(148,16711868512),(150,114859316620756203868667949),(151,1860048775423705126),(153,2292179711394690880271113248776209),(155,25636487215),(156,4169401057655868694553),(157,34155733455309677896474649),(158,307043285697658113927756218393),(160,14647975849153043570705),(163,9298239993615932465245),(164,12885893217),(166,563012082741321788),(170,4501514520123564228670),(172,139103321989304),(176,563016480385064985),(177,2039910),(181,309514328670750137589407219717),(182,8458074323888448941119745254866988),(185,37783101291041913840508953),(186,168798665274064749083957868477521565319188),(187,563009333559517216),(188,1387137824704372755),(190,4612194981816639914064),(191,15385147560759206051860),(192,9335097462319832473640),(193,90718635196456),(194,125905154768936),(195,14905527693099577851948),(196,132506789158952),(197,9335174032860353404968),(198,5608368711288796930101),(199,9298194957618987671645),(200,9298113859840010592280),(201,1026915284114505769),(203,4612194981816908390485),(207,4058720595963195629588),(208,574460400068223070638363279400),(209,127005338427432),(210,8620836259687392407567476462002193),(211,10330505473188882989061),(212,34155954888309351930724384),(213,8855486620552901754921),(214,13909353997715435724841),(215,34155475169369098644045873),(216,11363757328498583478292),(217,983027161250836366261900992521),(218,8120967233),(219,114858873898860501151326246),(223,1139543212715417652),(224,15238334719805224460328),(225,124825723405297968874700804),(226,5699666614769359649473808560234516),(227,12013690932),(228,563003285842657312),(229,255042851727963566798520131605),(230,1585320400987529248),(231,31133049917344037797855264),(232,114859316620756205881958445),(233,42041886280965479745687506625667440680),(234,8560118009300832780328),(235,8560081975006121230376),(236,16711950420),(237,8560118009300832550952),(238,8560118009300698333224),(240,4501469478078365900832),(242,1333088032240345093),(243,1697919188838514735),(244,70620227338165436563151446210335023112),(245,139104932765748),(247,13577312601636193280037),(248,15101255800),(250,8322211925),(251,15100477524),(252,940933566386332928225162371080),(254,846777896962129972),(255,828760198978109492),(257,8744801627218558124072),(258,846777896961998900),(260,119997988989665559324074002),(261,436896998315261972),(262,16711360576),(263,255041945365640247503338283028),(265,1720571877149515823),(267,37480832969660160476160058),(268,1612345296145604655),(269,846774597487591476),(271,126034243351505879311917076),(272,9445818463007429484711),(273,3579060206902842753046),(274,846777896022474804),(275,14363033724),(276,106115287646248),(277,12550823988),(278,12685107252),(280,16980090932),(283,3726625148993387438105),(284,1085494519158989007),(286,153822917694381478669325595031789847494660),(289,1139548159779282996),(291,611612505554079163135789662260),(293,9335011873583127855156),(295,4868350293625306349178532969783313),(297,11806425149670294986797),(298,828760199582089268),(299,106114751782952),(300,8389599342),(301,132503030849576),(302,633901772789642017670159401105),(303,72846082535912671599255712),(304,131948308258889),(305,4612194978517433819161),(306,279805582297348167637781389332),(307,8855473106446625464393),(308,1860055372493676623),(309,102770058244427991996243973),(310,106114751537192),(311,132504104607784),(312,132503030603816),(313,5679354489163713398860503559962649),(316,1387177408666705940),(317,34155954870292205447356436),(318,1022420481855488052),(319,1022418281489924148),(320,1787969185918369801),(321,136901614051368),(322,1032498819066385770107799937076),(323,9445602263833815162920),(329,633901773785977887723682725940),(331,113945870621586525884981252),(332,313085035414481895316300012776887324770324),(333,139102516609076),(334,9335174032859749425204),(335,564567156693471051244406833204),(336,2535600807336101616843019987976217),(337,77380587498735596114968628),(338,959367887646474292),(339,1153060609606819892),(340,10000318516),(341,136905372803112),(342,136904835899432),(343,9335178538107838930996),(344,132506789388328),(345,2089330854743483207652135108083737),(346,1139543212245655604),(347,140754468692020),(348,1112492474402897972),(349,136902151184424),(350,1139548160853286964),(351,128108608659496),(352,128108474212392),(353,62646766083234622011785610446172790793),(354,1116998273120534569),(355,132506789404712),(356,66526963793952),(357,3992277167598254620922107251150669480942895129),(358,4665449430798948896034141537632309),(360,455606669324576698553827295284),(361,106115287646232),(362,8264825944947502260245),(363,1031430429889052724),(364,128108608430120),(365,8855121764102300934165),(366,9298267022916855414939),(375,1711436585461653596),(376,76473745654667421163257908),(378,4575067281746565644332),(379,136901613223976),(380,1134990677303369761),(382,9150666052578913615913),(383,103366442246196),(385,76473081517822177854128181),(387,139100570148916),(388,12953559214),(391,8560320691626237272116),(392,8560320698773867495464),(393,594281042772628935630511308840),(394,8265042127076673192023),(395,1032479775496354295908254785561),(397,7121298999747529547816),(400,959370087072161844),(405,299603554801585439161433923604),(407,29319882602901317951209476),(409,111232981829720293580980269),(410,3800421132488285691929),(411,12101951383608974974984),(416,70126147164364328548991125),(421,1121457885638361152),(423,9445746381771073060904),(427,9187586566722411831348),(430,70126147105804338179899444),(432,140754468692161),(433,14094960856855441358926),(434,97927603583770076648087556),(436,9335137994714801250492),(437,139103321989229),(438,207266331369551),(439,1085494519158644788),(441,6896781907640951416353291023851545),(443,77378373754336014173110312),(444,1153060608063275196),(449,136896043286552),(454,13134568225872584286281),(456,981902929958609095),(457,77380144830941916288123055),(458,8781695141208057897161),(459,9335174032860353331240),(460,132503634845736),(462,567611260820114472715144190373708519850005),(465,14094789721716653891592),(469,141303956250688),(470,7707625168251068809559891589423157),(473,1697903792789823493),(474,1711436585126035516),(476,1153060608197533870),(477,114852565035850290759737397),(478,68727597178903),(479,3394592769462939885590),(480,14094924821460748320806),(483,4021678473083544305710),(484,224306412503116),(485,12987070839973862809632),(486,115457027923135758315503660),(491,4575211414528975315022),(498,1540287703248216071),(501,11363433067675876794373),(502,1261087065400090644),(504,1603336999258169389),(509,10920963413135516311560),(511,9445818460256972906672),(512,5192905997880459851354673313775656),(515,9076843046387410673871),(516,5192923329040604130926931743514677),(517,111225344832630635264221225),(524,16980090944),(530,4295393304),(531,4612194978517433884692),(532,4169428084752466444353),(533,1860048775423909967),(537,1117015867252736073),(538,5132066196709666932075799765327925),(539,9445746381771072995502),(540,1139543211641413806),(541,139102583955577),(544,14361501719),(547,1745097),(548,138552692973661),(550,14430150728),(551,871594420360442074197576564761),(553,1585335794821455904),(555,8117414157132810461236),(557,4464548955138304450577),(558,7748160274176829644269913694068742),(564,2619698892536864374823),(565,76473450434700800018743456),(566,210014909112367),(567,11806461178467313885216),(568,210014304854078),(570,188022327025683),(573,188022595969049),(575,107603732989098573951705156),(576,1657386790648520749),(577,15385652018895737552981),(578,208924121595996),(599,1860040528415645746),(601,8892371076208741384232),(603,1135039063399112893),(604,15237506057473787895815),(606,14093875488793274425412),(607,7647052798401369010130015748505620),(608,4103799921153973253681326387725545456299016196),(609,106395802811728734634450969),(619,1783487578738401321),(620,14295441480),(621,549501283859210310),(622,188022595969046),(623,126038966321514534566322261),(624,6896712542192339286123809593303060),(626,14363033721),(627,4612077878329112797237),(630,1139547611097374772),(631,7379242627166844035089),(640,4706086068665628226504392199807028),(641,69288544858817991858380675735959748652),(642,14429659232),(643,14020088513051010760749),(644,1026875694917255192),(645,1711436584052023349),(648,62129319895113),(651,980559736458795251114854268969),(652,4612230989719447871520),(657,544992185599729689),(667,25636085819),(672,16980295892),(676,15053106167432971141196),(679,1071984270166769830),(680,84627943648308485461057558),(682,37783433323421443952320585),(699,136902150586440),(702,16710893640),(710,1117010369560707136),(734,4612231007314788122649),(746,77380144848956866029813934),(753,1121522208880844897),(775,1153060609002799278),(806,34155954870289455863037974),(808,1860048775423770686),(811,633901471333126026384050061423),(820,12987070831176427577376),(822,1139543212379906212),(824,68727597793340),(836,1531274456545533971),(850,216055242866692),(851,114860497212371975625351241),(852,549499633517871174),(853,27204041017111690512547879),(854,222652312633348),(855,224851335888900),(856,1711436585126076507),(861,15385147558010427047996),(863,3547445),(870,56494725369673081465992047972109565956),(873,1769943792292634630),(879,3514649),(880,3547417),(881,16711852128),(886,3252517),(888,3350821),(891,3252519),(893,3350823),(896,9187586566722210504888),(897,3481897),(899,3547433),(902,217707194990636),(903,216060075294796),(904,222105241501740),(905,224854020571180),(908,812186592452325402544458235908),(909,222657145061452),(910,27204004159657838140555282),(919,1387137825576951828),(928,3547457),(931,3252549),(932,1153060609606721729),(933,3318085),(937,1387177408666705956),(943,3481929),(945,213856219611140),(947,218259904036963),(948,89464237222577360865640473),(950,210014305050715),(952,14094785211521567408204),(954,1878069770869030957),(955,3318097),(956,1567320846489067599),(957,3318109),(959,500944830533512696605728723771656488951816),(960,3481969),(968,9445818439364976771217),(971,762589200042650530362150666244),(972,13909259409475521249305),(973,762589200042650530363560067078),(975,7748752015258965038000572410986528),(984,544968543817842708),(988,66524816048160),(991,4612122917624860950560),(993,3481957),(996,1013432526336352460),(998,3449191),(1002,1585320400450560032),(1007,544971292261343264),(1017,4464440851152645595156),(1020,4169401049957139685396),(1022,15238334719805224435752),(1025,563017031751532604),(1030,102762089251001896586608646),(1033,218254736023556),(1047,4464440867097980248089),(1050,131404458336377),(1056,14020912673427523215380),(1058,15385071001762416369684),(1060,25301041214),(1061,76473450461726246140805320),(1073,871547570167767815652068655136),(1079,25636610095),(1087,26296350424615403810635796),(1090,4706083592785844875715963922743428),(1092,1139537163924217958),(1119,37783027504065619404734508),(1129,210015110176847),(1138,10330505479785952739345),(1144,174278633439308),(1149,1540287703248683081),(1150,1441214007527940121),(1151,1139548160517644476),(1154,193520556703769),(1156,25636610110),(1161,76473745600614878980538480),(1162,3416421),(1165,3210048738393241862164),(1166,3210048738393241862152),(1167,68725987049537),(1171,3383639),(1173,3416445),(1176,4612235516962065317920),(1177,4612235513113774497824),(1178,6491064345282606353390486520332313),(1183,188022327238678),(1185,13577312605485356417069),(1186,3383679),(1190,188022327394329),(1195,27203967239142594794635270),(1197,65976335400984),(1205,1720563081526566937),(1206,33854018585810625662386222),(1211,549474892828344352),(1214,563017030140862529),(1215,3416405),(1219,37783027504061769973243965),(1220,101709120864280),(1221,114852564963774553303449646),(1222,3514721),(1224,188023132839961),(1226,25636610158),(1229,14021110831815758454861),(1230,544973491284549637),(1241,1711436586065436741),(1244,4464548955136492511252),(1246,14906410425564845744160),(1252,3320765255823988736044),(1257,1265564827779727392),(1258,27808430103891370167140360),(1261,136902151184436),(1262,9445872497403912134830),(1264,101715093651496),(1273,1026937271394009175),(1279,1153060609405395137),(1281,29319845686892426971840520),(1282,4612149937023467724865),(1283,3383655),(1284,25636331582),(1285,25636094003),(1288,16980353230),(1289,12953559092),(1290,1657386790648389669),(1298,77380587498735597725876384),(1300,15384967400829044949012),(1303,208915598770236),(1305,544997683828957209),(1306,136901613223960),(1321,3449175),(1324,10330505473189352775685),(1326,3449161),(1328,29319845686892427106058248),(1329,3579028678406714949640),(1333,95668719894569),(1337,544953148775776276),(1339,37783433305410893599178784),(1340,1855551774141546556),(1341,30226466255621554296102916),(1342,544961945942654984),(1343,105561237151769),(1346,391853301903335431),(1349,13134545706772720951337),(1350,549492487027671072),(1351,10330568534581466963993),(1359,3514711),(1363,25637642431),(1364,140754468642868),(1367,208915598770268),(1372,4612122914324849532953),(1373,3579082717203660242976),(1375,33854018585804027250196524),(1376,131956697178221),(1377,12987016787981905764384),(1384,16711852104),(1385,16710795336),(1386,14020088513050473570349),(1388,391851654850486280),(1389,3800466176181677662233),(1390,562997787881906201),(1391,3514697),(1392,34155954870292205582041161),(1395,12101424440460527869977),(1397,9445872499604612448308),(1399,210014909112423),(1404,217709342736460),(1405,218254266122244),(1415,9445602263833211363488),(1417,125357748035653),(1419,10330613552982870097937),(1420,210019539697774),(1422,31131979875570177766735876),(1448,9445746381770670342318),(1452,4095641104608263618604),(1453,1860043276791914534),(1458,1612350795918647366),(1468,8389599294),(1470,9076843046387410583663),(1474,1080990368634101844),(1475,31133418915284153847250952),(1482,8892371100950437871782),(1492,25636610113),(1493,66524815949856),(1502,1711436585461653564),(1503,4464621025927622893593),(1507,563003285909782560),(1512,1261054627055607827),(1515,1585320401255964704),(1521,25636118587),(1522,193520556802073),(1526,99135643833552435346219033),(1528,3129403),(1529,14647975849153043628057),(1530,66526963793945),(1533,188022327492633),(1541,33853465129440271045066768),(1542,33853243727977340482420752),(1546,33853944789827131569438764),(1551,1878069770868924493),(1553,1612345298024325127),(1554,1612345298225864751),(1559,544953148775759880),(1560,544953148775776264),(1563,1603340847884836932),(1564,563003285909766176),(1566,141295566585920),(1568,1116994422614433833),(1570,990910129817288852),(1573,3579082717203525926944),(1579,13208332681418425835527),(1583,1153058409375268966),(1589,9445602261634254364733),(1600,6815166954715201037145109479039009),(1601,108211847827261846859669536),(1605,1585320400047513617),(1607,563012083076882480),(1609,9445872513900143747292),(1620,34156213124709237045723168),(1621,250093207781356229803358027796),(1622,37782510945686459863269398),(1633,3210116288539160379400),(1639,210014909112399),(1640,1842020078028251140),(1645,12101573059248096747537),(1649,945901042579129439504902488117),(1650,12544240884268099248148),(1651,1603340847884836900),(1653,4612122917624860639254),(1655,68727597809726),(1661,193521630584849),(1665,74357830281905344559308966),(1674,9335137996365948010660),(1678,1585329197751148561),(1680,563016481458937918),(1681,175926223011865),(1685,1157557610485874752),(1695,391859901187923993),(1701,228704928890905),(1706,8389599297),(1708,1139548160517439581),(1721,9445872500154973159584),(1728,14020088513049064284205),(1729,193520556646417),(1731,34155733486834876428845064),(1740,210015110439015),(1757,141304223629408),(1760,139104395829441),(1763,1837521980522930254),(1768,10920936384940078211079),(1775,31133566511758590756855849),(1783,13208364209366677250121),(1784,933473288400235087857793441862),(1787,16711950360),(1792,1720442135448633391),(1793,732948758531360015135107252228),(1797,193520556679200),(1798,9445818460804647592017),(1800,16712130662),(1809,11363649242107862130708),(1812,3542193746401240399948),(1814,207266130042959),(1816,1085497268072390852),(1819,12101482989454908489736),(1820,1585335794821406785),(1822,963883583378350217),(1823,10920927384338698674184),(1824,9076870068535266394247),(1830,12101528030949210136644),(1836,66524815949849),(1844,1711436585126027349),(1847,10920801280799883427865),(1851,68725986828341),(1852,162179173105668),(1856,563010433473765449),(1857,4501514517374382506009),(1858,1585329197751697481),(1865,4501514517373711433798),(1872,115456917242671316058193964),(1874,210014909030479),(1876,12544348975607361216585),(1878,1540287703517159497),(1883,210014103412795),(1886,12101424440460393652249),(1887,10920756244804012417032),(1889,11806425149670295044137),(1891,1711436585125765173),(1899,222105711403052),(1903,139104060448961),(1911,4575080794195117850668),(1915,74357719596934553157288071),(1918,13429734148748914294845),(1926,210015110160455),(1928,16711360584),(1931,14020088513049668362285),(1937,83568588398613),(1954,1819489987679658030),(1956,1603338098971279396),(1969,900803494196871191)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2692074 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x232c45984210851 0x122c00380a11192 0x32ac14c42cf913a 0xa6621080c502a2) (w 0x1c14c804710b5 0x45442842998ca6 0x11c45e41158532 0x284167811511de)) (q (w 0x8f208ac89d000e 0x4940888273009e 0x31400388df0646 0x2ac248848b118a) (w 0x2752092c49110ae 0x4941ad80570156 0x122c4628857018a 0x45445b88e10922))) (q (q (w 0x74c44e84910142 0x3a0a055c89d0142 0x233c21081158c82 0x214c46488cb1166) (w 0x1114079819e824b 0x25fc49584630cb6 0x2b0c53b87a905ca 0x51432080c50842)) (q (w 0x31413d800711e6 0x216c0be886081e7 0x122c092842101e6 0x122c09282cd000e) (w 0x2274050889b000e 0x227424888950156 0x2bec5f884d68157 0x361c3d38385128a)))) (q (q (q (w 0x10840308ac31952 0x1fe40a280c10176 0x22cc0038b851192 0x4ec079c8531196) (w 0x1c166884d0916 0x6ea092c48b01e6 0x44209dc1990426 0x315a0cfc06113a6)) (q (w 0x281c231880d0c0a 0x1b6436b841312fe 0x2754088819f0742 0xb6c0cfc14500c2) (w 0x49442e88ef117a 0x4a4003848b01e6 0x2ae44e80a10156 0x67a079ceb708d1))) (q (q (w 0xb546724125818a 0x122c44e41bb918a 0x2ac24c889c83a7 0x2ac24a889c8157) (w 0x8f606288908157 0x188c44682bb0e01 0x22ac0c588f284e7 0x383427c4299800e)) (q (w 0x25fc3e187a9071a 0x31467282f90f06 0x213424588ed119e 0x188c13786950316) (w 0xd2c14c888d0556 0xa662eb862308e6 0x51461c8c6b178d 0x9bc34a884d059b))))) (q (q (q (q (w 0x9cc14c888d0576 0xa66050889d0156 0x16240ea82210ba9 0x1f0c7a4838d02ce) (w 0x23140dd83590f06 0x122c24888dd11be 0xaec13785770d2a 0x223415585d7000e)) (q (w 0x2ac05082730532 0x3c8c0cf41bb913a 0x1c42688991122 0x28424585d70aee) (w 0x67e44e80ab0376 0x8864488237112d 0x67e44e819f0251 0x2840e981251145))) (q (q (w 0x22ac45081bb109e 0x49644e8007033e 0x67c0928491114d 0x11c4674125913a) (w 0x67e2458434808f 0x58c0cf8e77008d 0x10d446040478916 0x122c02388b31572)) (q (w 0x11e4268491112a 0x22440b18f2302e9 0x194c0a885d7112e 0x67e023848b111e) (w 0x6ee46782e91871 0x2ae4062817511d9 0x5442eb81630376 0x22cc55c88c082eb)))) (q (q (q (w 0x11c245819f02ea 0x2274055884d0252 0x2232023c1250142 0x125402340a18aee) (w 0x11e44e8499113a 0x281c25c819d0a7d 0x2be437b805b1022 0x20945298bfa80b7)) (q (w 0xe1c74940ab9b32 0x4a618c8154824b 0x556320838709b5 0x323c41287cd1849) (w 0x16e4320899500b6 0x16e0aa850f0b16 0x21fa055c4430155 0x2a1411183c90196))) (q (q (w 0x3b628980ec82eb 0x67e34c8393086d 0x20a40d882791d41 0x132c3c98a9f0d7e) (w 0x19041df8bfb09a6 0x6c6062844301e2 0x32c02b81c500cd 0x13441e4817519a2)) (q (w 0x190461c81e1150a 0x2772033c2e902a2 0x5d61a28257067e 0x6ee02f8423170d) (w 0x85412081710a05 0x2aec62580210f52 0x7d417484cf039a 0xeec3a283648043)))))) (q (q (q (q (q (w 0x3dc49586bb0ec6 0x32b43d480bf018e 0x133c0a58e390416 0x228a07bc1f505d2) (w 0x1fa0e2c8530052 0x11c449407f931a 0x74e288888e839b 0x1ab2105c4a11139)) (q (w 0x249c4de847514b2 0x1ecc3d387410dc2 0x10840a88a8509fa 0x224c0e98162842b) (w 0x82e1058047113a 0x393422580130d49 0x70452e88fb0dea 0xc43d387ab124e))) (q (q (w 0x10841c08a6309fa 0x7d444842378c9a 0x82c02382268483 0xe0456c420b9136) (w 0x24ac4a28ce284e7 0x241467587a90f4e 0x1904078814504c6 0x1c46f88bb0842)) (q (w 0x98e10581cd113a 0x424156804903b5 0x14fc06588b9032a 0x36430283c900b6) (w 0x3d8c23c84dd028a 0x266c1f287cd01fe 0x263432088231256 0x1b844128a531052)))) (q (q (q (w 0x14442dc89951056 0x263468e883704da 0x14444ca82bb1052 0xc542dc80070086) (w 0x82c0e6889d04c6 0x32024c89d0942 0x22ea02dc07500de 0x73444e8007042a)) (q (w 0x8dc44740758092 0x1240a881cd00ea 0x226c44a889d0942 0x1d636f807e8093) (w 0x58c03a88291b31 0x82c02481cd028a 0x2982024c895113a 0x23ba03ac4d10836))) (q (q (w 0x1fe45e800715b6 0xe0a024c0491135 0xa445041098a22 0x39dc014c10910a2) (w 0x22541058893113a 0x227425080470092 0x426106884c8093 0x226a0edc4d91099)) (q (w 0xaec1a740498092 0x42444e42158d2e 0x12424e889c8213 0x22dc0b988b28093) (w 0x82c44e8163008a 0x22ea022c1cd0092 0x39e46f88c901ce 0x11c02280291125))))) (q (q (q (q (w 0x1a7462f4029913a 0xa0c47382ad0652 0x2274003885b01ce 0x82c01480490ca6) (w 0x39e02380451126 0x8de267844315c1 0x3c4442842639122 0x82c024889d04c6)) (q (w 0x11c0228893112a 0x1c089404581ce 0x12444840e7913a 0x11c44982370227) (w 0x22ca073c0e70416 0x224c02280e701ee 0x1240238029112a 0x82c267827a8053))) (q (q (w 0x230c062800711aa 0x234444e80470092 0x944484045808e 0x237a012c0450092) (w 0x9446280070156 0x124105889d008a 0x24ac17786cc804b 0x208c20f838912fe)) (q (w 0x2fc063817d1d26 0x16e42138125132a 0xe0c26784430c82 0x11c4498049038a) (w 0x225444e820b073e 0x44a012c029004a 0x11c44a889301ee 0x226c014839f004a)))) (q (q (q (w 0x22740558162804b 0xa61058113039a 0x12ac42d40458212 0x28144474049800e) (w 0x73401481130092 0x22741058025008a 0x226c012889d094e 0x22344ff818a804b)) (q (w 0xa6012889d113e 0x11634386951161 0xa2024c4411235 0x12c444e8025008a) (w 0x28407f8047073e 0x76444e80250bae 0x134404e4029913a 0x2a14111891b19d6))) (q (q (w 0xe040788145059a 0x9bc15d88951132 0x227401281cd000e 0x942eb80a1111a) (w 0x22741d58029113a 0x852014c1f7004a 0x116407f84b10246 0x175c2bb839f008e)) (q (w 0xa44468025113a 0x9e013889e8053 0xe040a880470091 0x225444e80071132) (w 0xcea022c029039a 0x2d6c39b87bd07e2 0x33c64940498a1e 0x73c76b8049112e))))))) (q (q (q (q (q (q (w 0x1ab437a8f45033a 0x11406080bb0da6 0x13ac307821104b6 0x226401282ab150a) (w 0x22740148151000e 0x227456881cd112a 0x2b42022c891113e 0x22640e681c900ce)) (q (w 0xba444e8151000e 0x225444880450052 0x34fc014404583ee 0x9a022c045039a) (w 0xa401280450d0e 0x2b6c0514027913a 0x227405081cd004e 0x1502014c0250bae))) (q (q (w 0x22740238895093a 0x12740d88890808b 0x11444f80a3112a 0xa444e81cd004e) (w 0x18413980a28053 0x1160138029039a 0x175c0a8802115a5 0x11444e81cd004a)) (q (w 0x1142be80270052 0xe1c3544021913a 0x8405640258b86 0x2132013c891113a) (w 0x227410680218042 0x116252885a8053 0x7d2024c4a51139 0x19e02388931cee)))) (q (q (q (w 0x9c0fa84e70051 0x13da023c0471126 0x9a04ec4fb1902 0x9e44a802900ce) (w 0x9c2548047111d 0xf438c40218042 0xa60f98942804f 0x11e44d8a330041)) (q (w 0x1c3414088131861 0xb8411f80c10176 0x1ee45d580eb04a6 0x18a440587410646) (w 0x11c44a40678042 0x204c28b4047909a 0x2fc42df864707d6 0x4d434186811416))) (q (q (w 0x35a051c5510143 0x265415080ef0b7e 0x1ab401381b8817f 0x200c388828b0e96) (w 0x24ac40587070a16 0x18bc4048adf1002 0x3afc70040278042 0x1b8405140c78476)) (q (w 0x251440387810d7e 0x84317880b0ffe 0x33e44488f28147 0x35e1be841515cd) (w 0x2262073c4c91d09 0x121c02340eb8c4a 0x120450a829481df 0x21c047870c81ef))))) (q (q (q (q (w 0x31407b87ff128a 0x202c35f88070f02 0x44402b8a731026 0x18a440586e1018a) (w 0x107404440878042 0x13c02b8087082a 0x1b8444880c50222 0x18a4400897f1016)) (q (w 0xf42043c0ef0042 0xafc05980d3080e 0xdac07e40898a26 0xf442788d72811f) (w 0x2241b980b30b56 0x22640478513057e 0x1afc1cf88910d22 0x200448a897f1016))) (q (q (w 0x3ac09f80210c52 0x50c023888d113e 0x21e44980ef010e 0x3142a880a10fe5) (w 0x1b8402384871122 0x1ffc4a2880b0d7e 0x8431488070f02 0x21e04380899126)) (q (w 0x62047c4871125 0x314016827906da 0x190456a880b0d7e 0x8431488011256) (w 0x1ffc4a2846d1122 0x21c3208047011e 0x2fa00cc0210c52 0x1b843f9810f018a)))) (q (q (q (w 0x18a43ff89451016 0x12ba016c0610042 0xf426a81b90512 0x1d9c57d877b0e32) (w 0x1ffc38687110e8e 0x202456f880b0e0e 0x2ec03080210c52 0x1ffc4a28bf08167)) (q (w 0x2b540598026817f 0x184400892b03f2 0x84314880915be 0x177457340278176) (w 0x9c3b48e3f007a 0x2fc3868afb04b2 0x2840d3810d0176 0x19040638ad50146))) (q (q (w 0x1c1c370804709e6 0x2004495880b0d7e 0x202456f87ff128a 0x8431488070f02) (w 0x64043802d00c2 0x13c02b87968033 0x9e35f86e10222 0xb639781ef0529)) (q (w 0x14f41d281cb0221 0x11b420e85ff0c8e 0x281c40586e103ce 0x8431487ff128a) (w 0x314013403d8b72 0x202c243889100b2 0x16e431487ff128a 0x9e01e802100ce)))))) (q (q (q (q (q (w 0xa4243823d0059 0x1e0440586bf004e 0x16e40108629100e 0x9e00c80471126) (w 0x9dc29e84690a7d 0xf602c828f0c0e 0x191c3d8871b030d 0x11b420a841d0c06)) (q (w 0x1afc01e81e303ce 0x16e43ff8945140e 0x13e01086291016 0x13c014c0290059) (w 0x201c3c0880b0d7e 0xb62dc80210c52 0x314027c4871121 0x50c449802d00cf))) (q (q (w 0x9e00c8047004e 0xb63ff89451b31 0x6401380210c52 0x9e04788908033) (w 0x62014c5b90051 0xe7c02940198112 0x6644d80210032 0x11e08883bd0219)) (q (w 0x11a043c2130655 0x226314880b0dc2 0x44200cc0191099 0x10e202ec05d029e) (w 0x104426285fb0b9a 0xb1c347890517ca 0x286419814904e2 0x263440586e100ba)))) (q (q (q (w 0x28202ec0211012 0x13ac622835308b6 0x226401d805d0172 0xe7c44a8893113e) (w 0x18c4404898d0032 0x2c4c233405d8042 0x31420484c51096 0x22646dd84871122)) (q (w 0x1742798893113e 0x25fc00c85d7073e 0x63401086311002 0x544005405d8042) (w 0x6541bd8b948017 0x59c1a981b9105e 0x1842d0866d1c62 0x286317880b0e0e))) (q (q (w 0x10643a48aa70691 0x2c2eb888d187a 0x5c471f8179046a 0x1d0403088970ed2) (w 0x202c35f87070dc2 0x8431787ff128a 0x189c62088950442 0x28402e80210032)) (q (w 0x2264010805d0032 0x284110400b9126 0x2c4498021090e 0x227c02e80191132) (w 0x3c40d381c28017 0x1b843ff85d700bb 0x64010862f1016 0x8744b6400b8016))))) (q (q (q (q (w 0x265448484c911a6 0x19045f289051336 0x1ffc4a288011256 0x843168809131a) (w 0x26638e80988143 0x28e1768599145d 0x642eb80a11129 0x3c44840b38016)) (q (w 0x17ec41a819e817f 0x10f41f640d38d32 0x121c44880c501a6 0x18b440586e104de) (w 0x2232069c2c70042 0x224c44c80d301ea 0x84316800b0032 0x19c02340d38166))) (q (q (w 0x202c370800b1126 0x18401080b30c5a 0x1743ff400b81a6 0x84316880b0dc2) (w 0x2e00c85d70016 0x20cc34083190115 0x1ffc4a287490c7e 0x18a4404898d1916)) (q (w 0x17600c868f0042 0x22e010803b089d 0x2634045805d113d 0x18a440586e11012) (w 0x2254446839f0042 0x2244274840880bb 0x34ac010839f090e 0x174449889f0032)))) (q (q (q (w 0x114c334802a80bb 0x22e3208ea5028a 0x1ffc4a28809131a 0x2004495884104f2) (w 0x2c314880b0d7e 0x41a059c02100ba 0x34e20d86691366 0x142c26480990759)) (q (w 0x26613b87531d8e 0x72c57c81190411 0x3a940518d810992 0x30406287ff128a) (w 0x263432080d30176 0x2004495880915be 0x26404580210c52 0x2514752880b0d7e))) (q (q (w 0x34c05d80c50ffe 0x202456f898d0c82 0x8431488011256 0x175c005805d0166) (w 0xc9c677408b8032 0x22c44a40998b8a 0x5ec18b88908117 0x15c1408179090e)) (q (w 0x1c3437686e1008e 0x24ac42082790132 0x18a440586bf1002 0x22c44980670042) (w 0x8202bc05d0016 0x9dc3d8405d836a 0x3962033c02105c2 0x25145038143010e)))))))) (q (q (q (q (q (q (q (w 0x15c01086290ffe 0xcc38c40878016 0x1d2c3568281070a 0xe1438c40338e1a) (w 0x1c42045c74b0d5a 0x281c40586e10066 0x18a44048adf0ffe 0xcc10987de8067)) (q (w 0x18a43ff8945140e 0x50c69182e10042 0x84314880b0e82 0xce05d80c1018a) (w 0xcc04cc2e71a45 0x84314880b0e82 0xce0058057010e 0x8202bc0dd113d))) (q (q (w 0xce00580330a46 0x21e0b4872f1cdd 0x3bba051c9b90041 0xe143cd80b38a6e) (w 0x18409d86bf010e 0x1c1c3ff8a07128a 0x50c01086291016 0x308a069c0210fe6)) (q (w 0x843cd87b10c0e 0x251409d80b301df 0x1b840868707010e 0x1afc3ff8a0700c2) (w 0x2ce01086291016 0x1c6421687790d11 0x1dec028899d15f6 0xcc4386874b0eee)))) (q (q (q (w 0x2cc47280671e8a 0x34c573882f07aa 0x202456f880112fe 0x3bc05180390fe6) (w 0x1c1c04389450276 0x281c03086e1021a 0x18a440586bf0ffe 0x18437080470042)) (q (w 0x175c01086291016 0x66019800b0032 0x22a01cc53b0cf9 0x1c1c58e87110ed2) (w 0x18a44048adf1016 0x30406280610042 0x18409d8bf10176 0x1c1c3ff8a07128a))) (q (q (w 0x14601086291016 0x1d3430180390e31 0x339c0f980cb051a 0xfec7378dd10372) (w 0x245435f805102d2 0x3144048adf1002 0x1ffc4a280610182 0x84314880b0e0e)) (q (w 0x2134019800b0032 0x19044a280148017 0xea41ee83b4802b 0x11da00cc41b09a2) (w 0x142a019c64103a2 0x18ac400892b012a 0xef423e40398042 0xe44318abf1e1a))))) (q (q (q (q (w 0x249c001886f132a 0x20244c687ff128a 0x1c42028c0210c52 0x2514001886f0072) (w 0xe601086290ffe 0xeb402f813b1391 0x17e01080370162 0x17c0b887530799)) (q (w 0x9a401b871b0072 0x1afc38380031d5a 0x249c400892b1016 0x2b7c3ff8945140e) (w 0xe0401086291012 0x24ac40586bf0066 0x18a43ff89271002 0x224a001c3810042))) (q (q (w 0x223c44a8039891e 0x42c0188c2e80bf 0xc6318880b0dc2 0x180c39882f3051d) (w 0x11c47008a090e36 0x1ffc4a2880b0d7e 0x1134449406783c6 0x1c32043c8910016)) (q (w 0x2fc40858c2f0366 0x202c35f86e1028a 0x1ffc4a2880112fe 0x22e06280210c62) (w 0xc42e3826b065d 0x2f945e88137185e 0x1afc370808b028a 0x2514400897f1016)))) (q (q (q (w 0x18c4404898d0ffe 0xc60438021018a 0x17a043c11b111d 0xfa018c00b0062) (w 0x19f434181370c06 0x28441bc83950b6e 0x9bc347841907fe 0x1ffc4a2880b0d7e)) (q (w 0x11cc02b403f9136 0xc404ac0210117 0x28e005888e8063 0x223444882c3007d) (w 0x25fc40586bf05b2 0x5147058c2f1002 0x843168809131a 0x26411e811b1132))) (q (q (w 0x18b440587410912 0x227c01080310146 0x33c08188928063 0x236a01fc0210062) (w 0xc6018803f012a 0xc0a007c00f1165 0x119c44b816706a6 0x20044bf821f0f32)) (q (w 0x4dc386403f818a 0x130c5f98c0d07ee 0x131c0a28bf1120a 0x31458b803f099a) (w 0x202c370800b1122 0x20244c687ff128a 0x23c201fc0210c5a 0x25626382f3199e)))))) (q (q (q (q (q (w 0xc4244803f0235 0x24d201fc8990146 0x15473c40998286 0x9140de8083009a) (w 0x1360b481df0042 0xa540fd8845112d 0x226c44880c501f6 0x5e44bf8489009a)) (q (w 0x1c1c35f80a302d2 0x18b444c880b1002 0x227c01f80310042 0x9dc1ed80948063) (w 0x1e6451482950c06 0x202c35f88010522 0x8431687ff128a 0xc402b403f818a))) (q (q (w 0x2c22640318042 0x1afc014803c809b 0x1ffc4a28a071016 0xf62dc88070f02) (w 0x1dc410c80350715 0x79c20f841700ce 0x1afc3708029007a 0x1ffc4a28a071016)) (q (w 0x8431688070f02 0x3643b683d6807b 0x1560a28be5120a 0x2514005803d018a) (w 0x18b4404898d0ffe 0x356201ec0210062 0x3143d884bf05be 0x202c35f83730c26)))) (q (q (q (w 0x19e400897f0042 0x29ec33c82df0765 0x118c1ed84c5098e 0x180c3048ea508ca) (w 0x16841b9861300ce 0x25fc40586bf112e 0x18b43ff89451002 0x19e062889b0042)) (q (w 0x1c3c37d87510595 0x320c27084cd1b8e 0x1b84033850f17ae 0x281c400897f1016) (w 0x18b4404898d0ffe 0x6240a280c50042 0x223c01e889b1122 0x224c018804d0016))) (q (q (w 0x223a01ec0210116 0x20e005804d888e 0x152007c00f0041 0x20244c687ff128a) (w 0x15601080310c5a 0x8ec0f3841f0981 0x2514400897f00b2 0x16e440387810ffe)) (q (w 0x1ec43018aee80b3 0xfc0b8816f00b2 0x1afc02a80c50052 0x1e043ff89451016) (w 0xf4010862d100e 0x15b444b40298062 0x85a01fc89b00ce 0x211414a835f04ee))))) (q (q (q (q (w 0xfc0b88a8b1c46 0x3c0148891018a 0x200448a880b0d7e 0xf404180210c5a) (w 0x8402b800b0062 0x21c06e400f80ba 0xc9c1e040298042 0xa2018c5c50332)) (q (w 0x3e44f800b001e 0x2b541e584531391 0x5145f880d908da 0x200449586410142) (w 0x20244c687ff128a 0xa6010800f0c5a 0x3034420804b0195 0x366401581010792))) (q (q (w 0x24145f8845309a2 0x1904752814517ea 0x24ac40586bf0dc2 0x26343ff89451002) (w 0xa4010862d1012 0x1522014c00b001e 0x24fc008403d89a2 0x26cc2cb8c368023)) (q (w 0x2c014805e807f 0x225424d84e48017 0x1ab41c4836300a6 0x1c4c3888f0d0fce) (w 0xc9c4a68011025a 0x2424304844b064a 0x3c4239864117f6 0x2514400892b0d7e)))) (q (q (q (w 0x1ffc493880b0dc2 0x3c00580210c5a 0x1394010400b8052 0x2e005884c801f) (w 0x124c0054011893e 0x226a014c8951126 0x4444a404b80a6 0x12e02580208023)) (q (w 0xa42398011001d 0x2234014c05d0023 0x262404d802080a7 0x55c13780ff0052) (w 0x17ea02ac0530016 0x10342018233067a 0x17340d1854f1c7a 0x11cc02a83090966))) (q (q (w 0x2c07f80291312 0x12c029826f058e 0x7c44f800b0946 0x2c24688930042) (w 0xea007c00f0053 0x44014800f092e 0x1c3a007c00b0042 0x1ff449386f51d5a)) (q (w 0xe043ff85c3006e 0x2264447862904b2 0x7c44f800f0042 0x224c00584a30042) (w 0x3e4498021012e 0x2a008c48d0015 0xa6007801f892e 0x84014848d0075))))))) (q (q (q (q (q (q (w 0x2c282800b001e 0x2fc010400f801e 0x124c44a8011003e 0x25141d140118016) (w 0x7e4048adf0ffe 0xa6010801100ad 0x6dc6c084c90d55 0x3c00180510066)) (q (w 0x24ac40586bf0e0e 0x21bc32089271002 0x266c26c87ff128a 0x2004495800b112a) (w 0x843158809131a 0xa432080111126 0x2be2001c00b093e 0x37c41c0837d0002))) (q (q (w 0x39c74284c509a2 0x202c38384d90842 0x20244c687ff124e 0x84001800f0c56) (w 0x224c01480db112a 0x2c24f800b0022 0x8400884e48003 0x3ab45ac40018002)) (q (w 0x10ec44f40039bde 0x1a7c554400b891a 0x8c447f400f89e6 0x2c02440118002) (w 0x86114809e8017 0xac468a86130021 0x4600081850b42 0x2baa014c2290535)))) (q (q (q (w 0xce24380010d3e 0x3a01bc25703d9 0x189c08e80010652 0x3c014888c801f) (w 0x15c000889f0022 0xca4162829a801f 0x2132008c0010c4e 0xb1412540298016)) (q (w 0x2aa201dc0010c4e 0x4008803b0d1e 0x2e005889f001e 0x404883371135) (w 0x18c44048adf00c2 0x1134014889f0016 0x227402b811d001e 0x2302007c48b0017))) (q (q (w 0xbdc14d401195b6 0xee000889f0016 0x23ba024c00109d9 0x99c00382610272) (w 0x1c01d804915a2 0x127400788930052 0x3e2005c89f0016 0xa72007c00105ee)) (q (w 0xa6000830d0572 0x14b201dc00100e5 0x12dc297404b84fa 0x2c32982bf01da) (w 0x7fa028c001030a 0x82029c1c701aa 0x402940218002 0x38a44d98e3680a7))))) (q (q (q (q (w 0x3af202bc98b00ab 0x141c60a83d91366 0x213202cc641155e 0x7044b6405d891a) (w 0x21bc01e84c90df6 0x26544cd84fb0faa 0x1ffc4a288011256 0x17e3208809131a)) (q (w 0x393400c80130231 0x10ac0738381075e 0x14444d88990842 0x9fc44a82df0076) (w 0x37c4f0849f044a 0x61400584590a2a 0x2b7c400892b0ffe 0x21340008809131a))) (q (q (w 0x18b402e889303b6 0x22540a580cc8027 0x2c0ed8013084a 0x4e426849f0002) (w 0x61444a80210291 0x122444940198002 0x5c29d882e8077 0x1c1c4ca829703ca)) (q (w 0x202c3f987ff128a 0x42de40178c5a 0x5c3f2836280a3 0x251432086690e36) (w 0x7c404898d0ffe 0x144264862d00c2 0x5e005803b111e 0xd4c00b84f51d79)))) (q (q (q (w 0x224c02884c5188a 0x2c316880915be 0x4071803b111e 0x6401d888f1466) (w 0x10ca00bc013112a 0x5c02680ff08e6 0x6604780178026 0x40c2802114fd)) (q (w 0xc3c020800c8043 0x6201dc1dd03aa 0x162010c0130042 0x2b7c400892b00aa) (w 0x1904030862d1012 0x116428a802308f6 0x18b43ff892709e6 0x223c27180e30016))) (q (q (w 0x8e00085d70936 0x202c3708a8f0041 0x223c00c80130c5a 0x15a026c0170936) (w 0x31c026890908f6 0x24ac27984590c82 0x1ffc4a289271002 0x8c44d80d700c2)) (q (w 0x5c24d888f0042 0x202c383880915be 0x2c00c80130c5a 0x9bc01d400b8002) (w 0x40c280530562 0x2e005889c8027 0x2a00bc0010849 0x68200cc8930916)))))) (q (q (q (q (q (w 0x4074822d04b6 0x226444785111136 0x14c1ae830f001a 0x61417b82ad0942) (w 0x400580070032 0x8e056800a8043 0x18c4bb816b1dad 0x171438d83c919a2)) (q (w 0x7843df8075123a 0xe0403081511d02 0xcd444c403b8c82 0x64223888f000e) (w 0x86011800b0042 0x45a011c4a10015 0x175c223801315b6 0x22344ed80071132))) (q (q (w 0x8421280190016 0x8c0e940138002 0x226400c80131136 0x2c371800b000e) (w 0x4e03288908017 0x6d444e40198016 0x8e00084250043 0x77410082030095)) (q (w 0x32025c001030a 0x450982ff003a 0x9bc0ea81dd0082 0x40c282b10452) (w 0x2c0348890803b 0x223c049862e8083 0x2234020830d06d2 0x6d400580231122)))) (q (q (q (w 0x2c3c1178ef68083 0xa8c082825d0552 0x13600086250a26 0x8ac0ee804b006d) (w 0x284c16b81fd00de 0x411482c1030a 0x8c07f8127006f 0x6d444684f30082)) (q (w 0x2244020889b177e 0x8e44e80230016 0x10632d8efd0cbd 0x14b2025ca5d1d79) (w 0x227a028c52f0906 0x28d44894053815e 0x8c005889f00a6 0x2c44840538002))) (q (q (w 0x133c48f842480ab 0x14e000805300aa 0x26011800b0011 0x227a02ac5010449) (w 0x8c005800905e2 0x6444640098002 0x8c1cf85770012 0xd5c31184b08033)) (q (w 0x4c44640578002 0x8c2b5805700bb 0x2400c800b09e6 0x2644d805301fe) (w 0x66000800b00a9 0x61417b82ad0462 0x5fc05c827e80a7 0x8a028c7a900a2))))) (q (q (q (q (w 0xab400c40558932 0x66000818505ee 0x15e42684ad0045 0x224a02ac0551099) (w 0x15c44780550a22 0x2401180071132 0x15e0fa889280ab 0x1254031c89302e6)) (q (w 0x224400388990012 0x19e01180550016 0x14e000802300a6 0x227c22480511585) (w 0xab400c82df00a6 0x544011818505ee 0x15400588910012 0x1460008067111e))) (q (q (w 0x32a43f6845f0095 0x22440a885e30816 0x99412684210016 0x8c003889900a2) (w 0x19c447800900aa 0x5cc01b88a48097 0x284a01bc49500ae 0x23453b40518002)) (q (w 0x8440a284211586 0xb7c50980e91142 0x112401b80010032 0x6141568029113e) (w 0x224400388990012 0x22344ed80550016 0x6600080230096 0xa600380631131)))) (q (q (q (w 0x145426784cd0279 0x223c21080071132 0x2c4488029092a 0xde004802300aa) (w 0x51409e83551405 0x45421080071132 0x1c44c8515006e 0x125444780610842)) (q (w 0x2400588910052 0x2602a80190046 0x276a00cc0010409 0x410d40238002) (w 0xde00082248053 0x392025c00101c5 0x411540538002 0x18e000823080ab))) (q (q (w 0x90a033c00101d1 0x412a40698002 0x1ce000829280df 0xbd203ac001053d) (w 0x409040838002 0x23600082a4810f 0xaba047c001054d 0x415a40918002)) (q (w 0x25600082b68127 0xaf204dc0011c05 0x4168409f8002 0x28e00082d28143) (w 0x91a057c0010551 0x418340b18002 0x2ee00081ea8167 0xf1a05fc0010641))))))))) (q (q (q (q (q (q (q (w 0x41ab40c18002 0x31e000836e818b 0xa12065c0010535 0x405240cd8002) (w 0x33e000829c814b 0x115a040c0010101 0x418840d38002 0x35e00082f681ab)) (q (w 0x1206cc0010309 0x44f040058002 0x376000822881b7 0x60a06fc001037d) (w 0x41bb40e38002 0x39e000811e81cb 0x1422074c0010625 0x407040ed8002))) (q (q (w 0x3405a82dc8003 0x19c02a80010256 0x2e54681839b03da 0x18942ab80c70a26) (w 0x39045878a6a80cf 0x2c400740b58a9a 0x364005869301ae 0x227a007c4a70562)) (q (w 0x124444e80931aaa 0x2c600488951136 0x162063c0090235 0x200449583c509a6) (w 0x166316880915be 0x226c058801d1119 0x226c049889e803b 0x26a049c009112a)))) (q (q (q (w 0x38637886af0336 0x1f6c1e484cb0081 0x30c05e80e08083 0x8e403c806681c3) (w 0x38404d8899032a 0x57c04480b90186 0x194c4058707111a 0x7c02c80410de2)) (q (w 0x1904063888f00c2 0x18b4400892b0126 0x22740588017003a 0x2444a889b0922) (w 0x7628a800b1122 0x62020cadd1099 0x330c05c805980a2 0x31403086110882))) (q (q (w 0x10444680230aee 0x15ac255800f109a 0x224c272889f113a 0x2c448801d0a82) (w 0x3e00488951136 0xd200ec05503d9 0x3af4573895708be 0x176c2ee8e690cb6)) (q (w 0x69201ac6410b7e 0x2132020c7030ebe 0x19e00488950926 0x3b0c19980310105) (w 0x3adc2dc83231a42 0x3cc09740318b72 0x1e64a285b90ca2 0x12140ae84c501a5))))) (q (q (q (q (w 0x75c0d181ed0302 0xa41ba805500e2 0x14b41a0858907d2 0x226428982bf01aa) (w 0x8fc16f883300f2 0x348c11a82510492 0x2444a8e590646 0x202c3a087ff01b2)) (q (w 0x3c31788011256 0x366444f40718016 0x2234004889502b2 0x3740748899001e) (w 0x1ffc4a28071111a 0x2c00785d70c5e 0x2254248889d018e 0x2c62038c0670012))) (q (q (w 0x13a4047825d0c7e 0x1e6348830d02ca 0x227c0188833111a 0x281c4a287810082) (w 0x1ffc403802d0e82 0x1c4313862d1016 0x31c4478009112a 0x22540f8800f0b72)) (q (w 0x149c026402d8012 0x20cc0b284e91dbe 0x1c44e8071049e 0x175c033802d1132) (w 0xc34063888f001e 0xc600488950d22 0xc412e822f0169 0xc3434884e90772)))) (q (q (q (w 0x23f444681650a26 0x20cc316880b0e82 0x2444a80eb049e 0x1c44e800f0bae) (w 0x31c447802d1132 0xe72018c06700e2 0x137c014848504ea 0x29f40f481670bb2)) (q (w 0x3ac28a85b7006a 0x202456f88070a26 0x1d0447e888d00a2 0x25fc353801f0c82) (w 0x2f405c88011256 0x184018889f008e 0x1b8400780c7111e 0x1c44e862d1016))) (q (q (w 0x2244038802d1132 0x227c4ca80670016 0x18b43ff89450062 0xb444c8007113a) (w 0x3c25381d2803f 0x1c44c8893112a 0x2c00f84e5113a 0x8444640098012)) (q (w 0x11fc340400b912a 0xc8c2378098801f 0x18b440586e10e82 0xca400b401f97c6) (w 0x9bc34780e48043 0x38c01b402d861a 0x227a01ac00d0063 0x10606e80378196)))))) (q (q (q (q (q (w 0x143c5b28c8308b9 0x340298030808f 0xc6020800a801b 0x224201ac0af0069) (w 0x360c41940318062 0x202418c898d0636 0x1224447862916f2 0xc444880dd00a2)) (q (w 0x12c02c40318016 0x3605f800c809b 0x5a018c0311129 0x2c029c329010e) (w 0x2312018c0090062 0x302018c031023a 0x2a3461c8931064e 0x227c2248641028a))) (q (q (w 0x16601084590652 0xf44071842f1109 0x370404a81dd0722 0x16c137868f0312) (w 0x19e00480dd0166 0x226413682d90151 0x382c67d80471066 0x20245038945131a)) (q (w 0xd4318802f0ffe 0xe7c02d80671136 0x3740598897061a 0x2514007402f8012) (w 0x1ffc2628319122a 0x18a4164802d1002 0xc340028b13024e 0x5140178009112e)))) (q (q (q (w 0xc4010845900b2 0x14a007c8950016 0x14343bf402d8012 0x3c0168894805f) (w 0x2e44e88930016 0x213c44f8191123d 0x1ea2007c4990916 0x23b2016c4fb014a)) (q (w 0x2445488c700ca 0x2c4c0a8802c8063 0x2234224889f1122 0x35c24a848b0062) (w 0x224c004800b001e 0xb6589806a801f 0x225a007c00f1129 0x6a444740318012))) (q (q (w 0xc442681511136 0x35c31183970932 0x2c0078893092a 0x223400580071132) (w 0xaac062400f912a 0xd640528d4a806b 0x23a424588cb028e 0x15dc47b885d11c2)) (q (w 0x188c01a800501ae 0x122c45940478012 0x22e446088bb032e 0xb2029c009000e) (w 0x23ca016c0090892 0xb40c788e7010a 0x1c029848b1122 0x11c3118035092a))))) (q (q (q (q (w 0x2254004800b001e 0x16240948348805b 0x289433d863f02ea 0x1a2c18680d70122) (w 0x3343d48e84808f 0x11c26280311122 0x2264210830d01ae 0x20f2023c88f000e)) (q (w 0x19ec0ad85890266 0x1442b830d144a 0x14e00488dd06b2 0x1d6c66d82871079) (w 0xc3402984c5019a 0x23741ac800510ae 0x237c44788c50012 0x1a2c245889b008e))) (q (q (w 0x188c24a8035005a 0x3c00580d7000e 0x21c426400f9126 0x2e24c800a805b) (w 0x24005802d001d 0x12540d5400b912a 0x243118007019e 0x2e0058892801f)) (q (w 0x12cc073801d0119 0x22c44e401d858e 0x1ddc04e402d8016 0x266c76b88bf0006) (w 0x1dd44938a07131a 0x202418e85c31256 0x2de412c88010ffe 0xe320850f0c52)))) (q (q (q (w 0x17c31440478062 0x1ec419888f02a6 0x36c44c801d00ee 0x11c42680971136) (w 0x2c016889d111a 0x263478b879e803b 0x1ffc404892b128a 0x544001862d1002)) (q (w 0x24320888d112e 0x2274016800b003a 0x7406b8036803b 0x2c23980571122) (w 0x96c32b8e80808f 0x234037888f0c6a 0x194c06b86111c22 0x14e004804b0556))) (q (q (w 0x17dc0e0858914f1 0xf420885b70df6 0x143c0f082b31d02 0x30e43208899111e) (w 0x6412d82df007b 0x66018804b011a 0xf474087bf130d 0x226444783990702)) (q (w 0xc4499801900aa 0x54415580d7000e 0x223405686410942 0x11c00e889b0016) (w 0x227a00cc04700ba 0x233200ec00b00fa 0x7d400e88a3036a 0x1464053401d8016))))))) (q (q (q (q (q (q (w 0x266c3ff894510de 0x24ac3208809131a 0x76a01ec62d1002 0x28bc0018f17002a) (w 0x266c01e832d112e 0x2634437890917c6 0x2024495894515be 0x2c31688010ffe)) (q (w 0x223444e80090c82 0x2272001c01d0032 0x22ba00ac151007a 0x64001801502c2) (w 0x2a001c01d0016 0x25f44664015812e 0xc2c68641002a 0xe0058473003a))) (q (q (w 0x227c252804910b9 0x4447940158006 0x12403f4011800e 0x2c00a84a10022) (w 0xa008c0030032 0xec44c4015815a 0x2c00a84a1111e 0x4400180070032)) (q (w 0x4c1204003911a 0xe446800b0006 0xc01681610041 0xda008c89d0016) (w 0x11cc02b88910046 0x4e00580030022 0x226c1cf80530069 0x5140dd40158aee)))) (q (q (q (w 0x226402887911066 0x5434a8023000e 0x5644d85770042 0x15dc1cf80050961) (w 0x44009801508e6 0x2232001c00b0006 0x14dc4cd89c91e2e 0x263410e8bbd0d62)) (q (w 0x2de412c892b128a 0x20043ff88091c5a 0x22742c586410c62 0x26443ba40118062) (w 0x1ac429b899b1392 0x25144c6821d177a 0x2de412c892b124e 0x20043ff88091c5a))) (q (q (w 0x22742c586410c62 0xb400880028027 0x244f988ea8023 0x4405d889e802b) (w 0x1164313895a8033 0x1c2888044803b 0xb8c0d7401d803a 0x162c0a68155191e)) (q (w 0x54449981771132 0xc42c584a10086 0x7432080070bae 0x2c00180110032) (w 0x6625081aa8023 0x4400ec2410015 0xde0b98890806b 0x46008805d0069))))) (q (q (q (q (w 0x6406740358082 0x227c186868b00e6 0xd401680070046 0x2400880030bae) (w 0x8400980308033 0x6400880030016 0x22642888ad08033 0xc0058019000e)) (q (w 0xe0a00ec01d0033 0x2844a2885f1b32 0xbbc05180b91022 0x3b44298191084e) (w 0x2432980050652 0x140098014800b 0xc0088019003a 0xdc00240138016))) (q (q (w 0xc0088019003a 0x4c00388990016 0x21342498003912a 0x123c00140059126) (w 0x460a1801e8017 0x1624200838d1131 0x27c06f860f0c1a 0x2244589888f09d2)) (q (w 0xc44f868d090e 0xc43158801122a 0x2242009c00b0012 0x251400184870022) (w 0x4c002862b0ffe 0x13c00140119aaa 0x3740ac889e8027 0xe40014015911a)))) (q (q (q (w 0xd843e4846a8033 0xc34068815f09d2 0x223c5f68411113e 0x34ac00a888d0032) (w 0x202456f80110006 0x1400980310c56 0x46008888c8033 0x12f457c81411815)) (q (w 0x2d4200ecea917da 0x1a640af805104be 0x44001826f01ba 0x223c1ac801c8023) (w 0x6460f80110016 0x25fc4a28adf0026 0x20043ff88090dc2 0xc279862b1016))) (q (q (w 0x226c4498031000a 0x224c0018491113a 0x11ec5f8802a8023 0x18b43ff8945124e) (w 0xfc13487750022 0x200449589150a1e 0xc431687ff0c82 0x21bc00d40138022)) (q (w 0x444b5894d17e2 0x6430287748033 0x249c400801317f6 0x4431687ff128a) (w 0x22c00840138062 0x1ffc4a28ba90033 0x187403a401b8c56 0x6e00d8016803b)))))) (q (q (q (q (q (w 0x401482070325 0x6004804b0262 0x227400c80130035 0x666fb80028027) (w 0x1b4447401b8026 0xc40788c5f1122 0xaac24e84a701ae 0x44009801b0d26)) (q (w 0x129c009401f8006 0x127400940218006 0x9406440238006 0x1b46ef820f0aaa) (w 0x223c44c8b130886 0x8411386411122 0x4423980310046 0x6c00f8013000e))) (q (q (w 0x7402640118012 0x4e004805109c6 0xca008c0111135 0x442eb800309e6) (w 0x11fc424401b8652 0x245400184e900c6 0x2c4c191862b1002 0x227c005801b1122)) (q (w 0x6e44e80090062 0xbac243816d1121 0x38b440085c105c6 0x2b0431582590ce2) (w 0x442eb8003112e 0x227400d80090c82 0x6c24880028037 0xc00a801b9126)))) (q (q (q (w 0x22341b5889e802b 0x4400a862b035a 0x76001801b0062 0x1a403c861316f9) (w 0x20bc419837b0006 0x223c17e8b1309de 0x3ac01388990016 0x7400b888d113e)) (q (w 0x189c31587ff128a 0x4400a88930bae 0x5e00480030036 0x227c44e800f1119) (w 0x5444985d7002e 0x2232007c01b0022 0x20402740158036 0x18ac400800b111e))) (q (q (w 0xc00a80dd0062 0xba00ac00f0022 0x1845f6851f0bba 0x2c17e888f1626) (w 0x3ac44c84871122 0x189c2eb800304b2 0x2b7c48a880b0e0e 0x6b440387811012)) (q (w 0x3c31788010b16 0x5401880050022 0x1600181f10012 0x3400982d9016d) (w 0x1d2005c15f01ba 0x14449400d8936 0x2ea4007c08b000b 0x4e31587ff128a))))) (q (q (w 0x2234272800b1131 0xb7c12c85b70b72 0xc018858b0ce2 0x3c00284730022) (w 0x1874006400b8026 0x2234272815f0002 0x2ef417782df098a 0x18bc400892b0062)) (q (w 0x11cc00880030016 0x24009800f000a 0x12740014001913a 0x90400240038002) (w 0x2e00c80008013 0x4444880ab1131 0x24003800b000a 0x30002)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h27 h28 h44 h47 h52 h58 h59 h63 h64 h78 h91 h108 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2692074 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1104 85),(R Z1983 u47 47),(R u57 Z2924 57)⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z4040,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u121 Z1280 121),(R u108 Z2201 108),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩,⟨Z566,(R u78 Z1536 78),(R u108 Z2472 108),Z3510⟩,⟨Z922,Z1773,Z2696,Z3710⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1156 85),Z2028,(R u121 Z3027 121)⟩,⟨⟨Z404,Z4067,Z404,Z404⟩,Z1331,(R u108 Z2263 108),Z3317⟩,⟨(R u78 Z654 78),(R u63 Z1562 63),(R (R Z2563 u52 52) u58 58),Z3564⟩,⟨Z968,Z1819,Z2790,Z3747⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3911,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1193,Z2064,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z473,Z4112,Z473,Z473⟩,(R Z1441 u91 91),(R u101 Z2322 101),Z3341⟩,⟨(R u15 Z782 15),Z1648,(R (R Z2618 u52 52) u59 59),Z3619⟩,⟨Z1017,Z1867,(R u63 Z2815 63),Z3778⟩⟩,⟨⟨⟨Z161,Z3938,Z161,Z161⟩,Z1218,(R (R Z2138 u44 44) u58 58),(R Z3182 u64 64)⟩,⟨⟨(R u78 Z502 78),Z4137,(R u78 Z502 78),(R u78 Z502 78)⟩,Z1501,Z2367,Z3439⟩,⟨Z820,Z1732,Z2679,Z3658⟩,⟨(R u21 Z1046 21),(R u101 Z1932 101),(R (R Z2881 u52 52) u64 64),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1109 85),(R u101 Z1995 101),(R u57 Z2928 57)⟩,⟨⟨(R u78 Z287 78),Z4046,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1296,(R u108 Z2251 108),Z3302⟩,⟨(R Z587 u44 44),(R u78 Z1540 78),(R u108 Z2480 108),Z3517⟩,⟨Z926,Z1785,Z2753,Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1167 85),Z2033,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4071,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1339 u122 122),(R u108 Z2267 108),Z3322⟩,⟨(R u78 Z719 78),Z1606,Z2586,Z3570⟩,⟨(R (R Z983 u81 81) u91 91),(R (R Z1839 u44 44) u52 52),Z2794,Z3759⟩⟩,⟨⟨⟨Z141,Z3922,Z141,Z141⟩,Z1197,(R u57 Z2076 57),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z480 u14 14),Z4117,(R Z480 u14 14),(R Z480 u14 14)⟩,(R u21 Z1456 21),Z2332,Z3373⟩,⟨(R u15 Z786 15),Z1654,Z2639,Z3637⟩,⟨Z1026,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2829 u53 53),Z3784⟩⟩,⟨⟨⟨Z172,Z4022,Z172,Z172⟩,Z1222,(R u108 Z2145 108),Z3188⟩,⟨⟨Z512,Z4144,Z512,Z512⟩,Z1513,(R u78 Z2371 78),Z3467⟩,⟨Z894,Z1750,Z2683,Z3665⟩,⟨(R u85 Z1062 85),(R u101 Z1937 101),Z2887,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3873,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1129,Z2011,(R u121 Z2938 121)⟩,⟨⟨Z332,(R (R Z4054 u27 27) u91 91),Z332,Z332⟩,(R (R Z1312 u28 28) u58 58),(R u108 Z2255 108),Z3306⟩,⟨(R (R Z591 u28 28) u44 44),Z1544,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3524⟩,⟨(R Z931 u81 81),Z1796,Z2767,Z3722⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3901,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1171 85),Z2045,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4077,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1433,(R u108 Z2271 108),Z3328⟩,⟨(R u78 Z723 78),Z1620,(R Z2592 u122 122),Z3603⟩,⟨Z995,(R (R Z1844 u44 44) u52 52),(R Z2802 u117 117),Z3763⟩⟩,⟨⟨⟨Z151,Z3928,Z151,Z151⟩,Z1202,(R u121 Z2100 121),(R (R Z3155 u117 117) u127 127)⟩,⟨⟨Z488,Z4124,Z488,Z488⟩,(R u85 Z1475 85),Z2343,Z3399⟩,⟨Z796,Z1658,Z2644,Z3644⟩,⟨Z1030,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2851,Z3791⟩⟩,⟨⟨⟨Z179,Z4026,Z179,Z179⟩,Z1227,(R Z2168 u122 122),Z3199⟩,⟨⟨(R u15 Z519 15),Z4151,(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z1523 u14 14),Z2413,Z3496⟩,⟨Z898,Z1757,Z2687,Z3680⟩,⟨(R u21 Z1077 21),(R u101 Z1941 101),Z2902,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3877,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1140 21),Z2020,(R u121 Z2942 121)⟩,⟨⟨Z375,(R (R Z4058 u27 27) u91 91),Z375,Z375⟩,Z1316,(R u108 Z2259 108),Z3310⟩,⟨(R u108 Z611 108),Z1553,Z2548,Z3548⟩,⟨Z943,Z1808,Z2771,Z3742⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3907,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1188,Z2054,(R u108 Z3095 108)⟩,⟨⟨Z459,Z4106,Z459,Z459⟩,Z1437,(R u37 Z2284 37),Z3335⟩,⟨(R (R u15 Z747 15) u47 47),(R (R Z1631 u28 28) u64 64),Z2610,Z3615⟩,⟨(R (R Z1013 u28 28) u52 52),(R u108 Z1855 108),(R u63 Z2811 63),Z3773⟩⟩,⟨⟨⟨Z157,Z3932,Z157,Z157⟩,Z1214,Z2117,Z3178⟩,⟨⟨(R u78 Z497 78),Z4130,(R u78 Z497 78),(R u78 Z497 78)⟩,(R u85 Z1487 85),(R Z2354 u14 14),Z3433⟩,⟨(R u78 Z816 78),Z1726,Z2675,Z3652⟩,⟨Z1039,(R u37 Z1908 37),Z2862,Z3816⟩⟩,⟨⟨⟨Z186,(R (R Z4034 u27 27) u91 91),Z186,Z186⟩,(R u57 Z1245 57),(R (R (R Z2193 u44 44) u47 47) u59 59),(R Z3209 u122 122)⟩,⟨⟨Z542,Z4165,Z542,Z542⟩,(R u78 Z1529 78),(R (R Z2457 u44 44) u47 47),Z3505⟩,⟨Z903,(R Z1763 u97 97),Z2691,Z3697⟩,⟨(R u21 Z1083 21),(R u37 Z1962 37),Z2909,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1106 85),(R u101 Z1985 101),(R u57 Z2925 57)⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z4041,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,(R (R Z1282 u81 81) u91 91),(R u108 Z2205 108),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨Z567,Z1537,(R u108 Z2473 108),Z3512⟩,⟨Z923,Z1774,Z2697,Z3712⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1157 85),Z2029,(R u121 Z3028 121)⟩,⟨⟨Z405,Z4068,Z405,Z405⟩,(R Z1336 u122 122),(R u108 Z2264 108),Z3318⟩,⟨(R (R Z670 u69 69) u79 79),(R u63 (R u15 Z1563 15) 63),(R (R Z2565 u52 52) u58 58),Z3566⟩,⟨Z969,Z1822,Z2791,Z3749⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3914,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1194,(R u57 Z2067 57),(R u57 Z3111 57)⟩,⟨⟨Z474,Z4114,Z474,Z474⟩,(R Z1444 u91 91),Z2325,Z3351⟩,⟨(R u15 Z783 15),Z1651,(R (R Z2619 u52 52) u59 59),Z3620⟩,⟨Z1020,(R u37 Z1873 37),(R u63 Z2823 63),Z3780⟩⟩,⟨⟨⟨Z162,Z4017,Z162,Z162⟩,Z1219,(R (R Z2140 u44 44) u58 58),(R Z3183 u58 58)⟩,⟨⟨(R u78 Z504 78),Z4138,(R u78 Z504 78),(R u78 Z504 78)⟩,Z1504,(R u78 Z2368 78),Z3446⟩,⟨Z822,(R Z1734 u33 33),Z2680,Z3660⟩,⟨(R u21 Z1050 21),(R u101 Z1933 101),(R Z2882 u52 52),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1111 85),(R u101 Z1996 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u78 Z288 78),Z4047,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1305,(R u108 Z2252 108),Z3303⟩,⟨(R (R Z588 u28 28) u44 44),Z1541,Z2485,Z3519⟩,⟨Z927,(R Z1787 u33 33),Z2764,Z3718⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1168 85),Z2034,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4072,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1340 u122 122),(R u108 Z2268 108),Z3323⟩,⟨(R u78 Z720 78),Z1608,(R Z2588 u122 122),Z3598⟩,⟨Z989,(R Z1840 u44 44),Z2796,Z3760⟩⟩,⟨⟨⟨Z146,Z3923,Z146,Z146⟩,Z1199,(R u57 Z2080 57),(R u121 Z3137 121)⟩,⟨⟨(R Z481 u14 14),Z4120,(R Z481 u14 14),(R Z481 u14 14)⟩,(R u21 Z1458 21),Z2335,Z3376⟩,⟨(R u15 Z787 15),Z1655,Z2641,Z3639⟩,⟨Z1027,(R u101 Z1889 101),Z2838,Z3786⟩⟩,⟨⟨⟨Z173,Z4023,Z173,Z173⟩,Z1223,(R u108 Z2147 108),Z3192⟩,⟨⟨(R u15 Z513 15),Z4145,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1515,(R u78 Z2374 78),Z3488⟩,⟨Z895,Z1752,Z2684,Z3666⟩,⟨(R u85 Z1066 85),(R u101 Z1938 101),Z2889,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1130 21),Z2016,(R u121 Z2939 121)⟩,⟨⟨Z333,(R (R Z4055 u27 27) u91 91),Z333,Z333⟩,(R Z1313 u58 58),(R u108 Z2256 108),Z3307⟩,⟨(R u108 Z601 108),(R u78 Z1545 78),(R u121 Z2516 121),Z3525⟩,⟨(R Z932 u81 81),Z1797,Z2768,Z3724⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3902 u27 27) u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1180,Z2049,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4103,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1434,(R u108 Z2274 108),Z3329⟩,⟨(R u15 Z727 15),(R (R Z1628 u28 28) u64 64),(R Z2593 u122 122),Z3604⟩,⟨Z1001,(R u108 Z1846 108),(R Z2803 u117 117),Z3764⟩⟩,⟨⟨⟨Z154,Z3929,Z154,Z154⟩,Z1203,(R u121 Z2102 121),Z3158⟩,⟨⟨(R u78 Z491 78),Z4125,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u85 Z1478 85),Z2346,Z3412⟩,⟨Z797,Z1712,Z2645,Z3645⟩,⟨Z1031,Z1905,(R (R Z2856 u117 117) u127 127),Z3810⟩⟩,⟨⟨⟨Z181,Z4027,Z181,Z181⟩,Z1228,Z2170,(R Z3205 u122 122)⟩,⟨⟨Z521,Z4152,Z521,Z521⟩,(R Z1524 u14 14),Z2435,Z3498⟩,⟨Z899,Z1758,Z2688,Z3689⟩,⟨(R u21 Z1078 21),Z1958,Z2906,Z3831⟩⟩⟩,⟨⟨⟨⟨Z61,Z3878,Z61,Z61⟩,(R u21 Z1142 21),Z2022,(R u121 Z2943 121)⟩,⟨⟨Z400,(R (R Z4061 u27 27) u91 91),Z400,Z400⟩,Z1319,(R u108 Z2260 108),(R Z3311 u127 127)⟩,⟨Z612,(R u15 Z1556 15),Z2551,Z3557⟩,⟨Z946,Z1811,(R Z2776 u53 53),Z3743⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3908,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1189,Z2056,(R u108 Z3097 108)⟩,⟨⟨Z462,Z4107,Z462,Z462⟩,Z1438,(R Z2299 u47 47),Z3337⟩,⟨(R (R u15 Z748 15) u47 47),(R (R Z1632 u28 28) u64 64),Z2613,Z3616⟩,⟨(R (R Z1014 u28 28) u52 52),(R u108 Z1858 108),Z2812,Z3774⟩⟩,⟨⟨⟨Z158,Z3933,Z158,Z158⟩,Z1215,Z2124,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u78 Z498 78),Z4131,(R u78 Z498 78),(R u78 Z498 78)⟩,(R u85 Z1490 85),Z2358,Z3434⟩,⟨(R u78 Z817 78),Z1727,Z2676,Z3653⟩,⟨Z1040,(R u37 Z1910 37),Z2863,Z3817⟩⟩,⟨⟨⟨Z187,Z4035,Z187,Z187⟩,(R (R Z1256 u17 17) u27 27),(R (R Z2194 u44 44) u59 59),(R Z3210 u122 122)⟩,⟨Z547,Z1530,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3506⟩,⟨(R Z906 u17 17),Z1765,Z2692,Z3703⟩,⟨(R u21 Z1085 21),(R u37 Z1970 37),Z2910,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3861,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1107 85),(R u101 Z1986 101),(R u57 Z2926 57)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4042,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1288,Z2222,(R u63 (R (R Z3237 u47 47) u59 59) 63)⟩,⟨Z570,(R u78 Z1538 78),(R u108 Z2474 108),Z3514⟩,⟨Z924,Z1775,Z2698,Z3713⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1159 85),Z2030,(R u121 Z3039 121)⟩,⟨⟨(R u1 Z408 1),Z4069,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1337 u122 122),(R u108 Z2265 108),Z3319⟩,⟨(R u78 Z714 78),(R u63 (R u15 Z1569 15) 63),(R (R Z2567 u52 52) u58 58),Z3568⟩,⟨Z972,Z1825,Z2792,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3915,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1195,(R u57 Z2070 57),(R u57 Z3112 57)⟩,⟨⟨Z475,Z4115,Z475,Z475⟩,(R Z1445 u91 91),Z2329,Z3352⟩,⟨(R u15 Z784 15),Z1652,Z2630,Z3632⟩,⟨Z1021,(R u37 Z1875 37),(R u63 Z2824 63),Z3782⟩⟩,⟨⟨⟨Z163,(R (R Z4018 u27 27) u91 91),Z163,Z163⟩,Z1220,(R (R Z2141 u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z505,Z4139,Z505,Z505⟩,Z1507,Z2369,Z3449⟩,⟨Z823,(R Z1735 u33 33),Z2681,Z3661⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1934 101),(R (R Z2884 u52 52) u64 64),Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3866,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1112 85),(R u101 Z1997 101),(R u121 Z2935 121)⟩,⟨⟨(R Z296 u69 69),(R (R Z4050 u27 27) u91 91),(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1310 u28 28) u58 58),(R u108 Z2253 108),Z3304⟩,⟨(R (R Z589 u28 28) u44 44),(R u78 Z1542 78),Z2488,Z3521⟩,⟨Z929,(R Z1788 u33 33),Z2765,Z3719⟩⟩,⟨⟨⟨Z87,Z3895,Z87,Z87⟩,(R u85 Z1169 85),Z2035,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4075,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1431,(R u108 Z2269 108),Z3325⟩,⟨(R u78 Z721 78),Z1609,(R Z2589 u122 122),Z3601⟩,⟨Z990,(R (R Z1842 u44 44) u52 52),Z2797,Z3761⟩⟩,⟨⟨⟨Z149,(R (R Z3924 u27 27) u91 91),Z149,Z149⟩,Z1200,(R Z2086 u33 33),(R u121 Z3138 121)⟩,⟨⟨(R Z484 u14 14),Z4121,(R Z484 u14 14),(R Z484 u14 14)⟩,(R u21 Z1461 21),Z2340,Z3378⟩,⟨Z794,Z1656,Z2642,Z3641⟩,⟨Z1028,(R u101 Z1891 101),Z2839,Z3787⟩⟩,⟨⟨⟨Z175,Z4024,Z175,Z175⟩,Z1225,(R u108 Z2154 108),Z3193⟩,⟨⟨Z516,Z4146,Z516,Z516⟩,Z1518,(R u78 Z2375 78),Z3491⟩,⟨Z896,Z1754,Z2685,Z3668⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1939 101),Z2894,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1131 21),Z2017,(R u121 Z2940 121)⟩,⟨⟨Z336,(R (R Z4056 u27 27) u91 91),Z336,Z336⟩,(R (R Z1314 u28 28) u58 58),(R u108 Z2257 108),Z3308⟩,⟨(R u108 Z607 108),(R u78 Z1546 78),Z2541,Z3534⟩,⟨Z936,Z1799,Z2769,Z3733⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3903,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1182,Z2051,(R u108 Z3084 108)⟩,⟨⟨(R u65 Z450 65),Z4104,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1435,Z2276,Z3331⟩,⟨(R u15 Z730 15),(R (R Z1629 u28 28) u64 64),Z2594,Z3613⟩,⟨(R Z1010 u28 28),(R u108 Z1849 108),(R Z2804 u117 117),Z3765⟩⟩,⟨⟨⟨Z155,Z3930,Z155,Z155⟩,Z1206,(R u121 Z2106 121),Z3166⟩,⟨⟨Z495,Z4126,Z495,Z495⟩,(R u85 Z1481 85),(R Z2351 u14 14),Z3417⟩,⟨(R u78 Z814 78),Z1723,Z2646,Z3649⟩,⟨Z1037,(R u37 Z1906 37),(R (R Z2858 u117 117) u127 127),Z3811⟩⟩,⟨⟨⟨Z183,Z4030,Z183,Z183⟩,Z1235,Z2185,(R Z3206 u122 122)⟩,⟨⟨(R u15 Z525 15),Z4162,(R u15 Z525 15),(R u15 Z525 15)⟩,(R Z1525 u14 14),Z2450,Z3500⟩,⟨Z901,(R Z1760 u97 97),Z2689,Z3690⟩,⟨(R u21 Z1080 21),(R u37 Z1959 37),Z2907,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1144 21),Z2023,(R u121 Z2944 121)⟩,⟨⟨Z402,(R (R Z4062 u27 27) u91 91),Z402,Z402⟩,Z1325,(R u108 Z2261 108),(R Z3314 u127 127)⟩,⟨(R (R Z643 u5 5) u14 14),(R u63 Z1557 63),Z2560,Z3559⟩,⟨(R (R Z957 u17 17) u27 27),(R Z1813 u97 97),(R Z2777 u53 53),Z3745⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3909,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1190,Z2057,(R Z3100 u122 122)⟩,⟨⟨Z463,Z4110,Z463,Z463⟩,Z1439,(R u101 Z2311 101),Z3338⟩,⟨(R (R u15 Z749 15) u47 47),Z1636,(R (R Z2615 u52 52) u59 59),Z3617⟩,⟨(R (R Z1015 u28 28) u52 52),(R u108 Z1859 108),Z2813,Z3775⟩⟩,⟨⟨⟨Z159,Z3936,Z159,Z159⟩,Z1216,Z2126,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z499,Z4133,Z499,Z499⟩,(R u85 Z1493 85),(R u78 Z2359 78),Z3436⟩,⟨(R u78 Z818 78),Z1728,Z2677,Z3654⟩,⟨Z1041,(R u37 Z1911 37),Z2869,Z3818⟩⟩,⟨⟨⟨Z189,Z4038,Z189,Z189⟩,(R u121 Z1268 121),(R (R (R Z2195 u44 44) u47 47) u59 59),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩,⟨(R (R Z564 u79 79) u91 91),(R u78 Z1532 78),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3508⟩,⟨(R Z908 u17 17),Z1770,Z2693,Z3707⟩,⟨Z1102,(R u37 Z1971 37),Z2911,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1108 85),(R u101 Z1987 101),(R u57 Z2927 57)⟩,⟨⟨(R u78 Z284 78),Z4043,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1294,(R u108 Z2250 108),Z3301⟩,⟨Z576,Z1539,(R u108 Z2479 108),Z3515⟩,⟨Z925,Z1782,Z2699,Z3715⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1166 85),Z2031,Z3052⟩,⟨⟨(R u1 Z415 1),Z4070,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1338 u122 122),(R u108 Z2266 108),Z3321⟩,⟨(R u78 Z718 78),(R u63 (R u15 Z1573 15) 63),Z2580,Z3569⟩,⟨Z981,Z1831,Z2793,Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3916,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1196,(R u57 Z2074 57),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z479,Z4116,Z479,Z479⟩,(R u21 Z1449 21),Z2330,Z3372⟩,⟨(R u15 Z785 15),Z1653,Z2636,Z3635⟩,⟨Z1024,(R u37 Z1879 37),(R u63 Z2826 63),Z3783⟩⟩,⟨⟨⟨Z164,Z4019,Z164,Z164⟩,Z1221,(R (R Z2143 u44 44) u58 58),Z3186⟩,⟨⟨Z509,Z4141,Z509,Z509⟩,Z1511,(R u78 Z2370 78),Z3460⟩,⟨Z883,(R Z1737 u33 33),Z2682,Z3663⟩,⟨(R u85 Z1060 85),(R u101 Z1936 101),(R (R Z2885 u52 52) u64 64),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1128,(R u101 Z2000 101),(R u121 Z2936 121)⟩,⟨⟨Z300,(R (R Z4053 u27 27) u91 91),Z300,Z300⟩,(R (R Z1311 u28 28) u58 58),(R u108 Z2254 108),Z3305⟩,⟨(R (R Z590 u28 28) u44 44),(R u78 Z1543 78),(R u57 Z2490 57),Z3522⟩,⟨(R Z930 u81 81),(R Z1791 u33 33),Z2766,Z3721⟩⟩,⟨⟨⟨Z88,Z3900,Z88,Z88⟩,(R u85 Z1170 85),Z2043,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u65 Z437 65),Z4076,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1432,(R u108 Z2270 108),Z3327⟩,⟨(R u78 Z722 78),Z1614,(R Z2591 u122 122),Z3602⟩,⟨Z992,(R (R Z1843 u44 44) u52 52),Z2799,Z3762⟩⟩,⟨⟨⟨Z150,Z3925,Z150,Z150⟩,Z1201,(R u121 Z2093 121),(R u121 Z3150 121)⟩,⟨⟨(R u78 Z486 78),Z4122,(R u78 Z486 78),(R u78 Z486 78)⟩,(R u21 Z1462 21),Z2341,Z3380⟩,⟨Z795,Z1657,Z2643,Z3642⟩,⟨Z1029,(R u101 Z1895 101),Z2842,Z3789⟩⟩,⟨⟨⟨Z177,Z4025,Z177,Z177⟩,Z1226,(R u108 Z2158 108),Z3198⟩,⟨⟨(R u15 Z517 15),Z4150,(R u15 Z517 15),(R u15 Z517 15)⟩,(R Z1521 u14 14),Z2409,Z3495⟩,⟨Z897,Z1755,Z2686,Z3670⟩,⟨Z1076,(R u101 Z1940 101),Z2900,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1133 21),Z2019,(R u121 Z2941 121)⟩,⟨⟨Z363,(R (R Z4057 u27 27) u91 91),Z363,Z363⟩,Z1315,(R u108 Z2258 108),Z3309⟩,⟨(R u108 Z610 108),Z1548,Z2547,Z3545⟩,⟨Z942,Z1801,Z2770,Z3735⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3906,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1187,Z2053,(R u108 Z3088 108)⟩,⟨⟨Z455,Z4105,Z455,Z455⟩,Z1436,(R u37 Z2281 37),Z3333⟩,⟨(R u15 Z736 15),(R Z1630 u64 64),Z2606,Z3614⟩,⟨(R (R Z1011 u28 28) u52 52),(R u108 Z1853 108),Z2806,Z3769⟩⟩,⟨⟨⟨Z156,Z3931,Z156,Z156⟩,Z1213,(R Z2112 u97 97),Z3168⟩,⟨⟨(R u78 Z496 78),Z4129,(R u78 Z496 78),(R u78 Z496 78)⟩,(R u85 Z1482 85),(R Z2353 u14 14),Z3432⟩,⟨(R u78 Z815 78),Z1724,Z2674,Z3651⟩,⟨Z1038,(R u37 Z1907 37),Z2859,Z3813⟩⟩,⟨⟨⟨Z184,Z4031,Z184,Z184⟩,(R u57 Z1242 57),(R (R (R Z2191 u44 44) u47 47) u59 59),(R Z3207 u122 122)⟩,⟨⟨(R u15 Z530 15),Z4163,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1527,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3501⟩,⟨Z902,(R Z1761 u97 97),Z2690,Z3694⟩,⟨(R u21 Z1081 21),(R u37 Z1961 37),Z2908,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1145 21),Z2025,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z403,(R (R Z4063 u27 27) u91 91),Z403,Z403⟩,Z1328,(R u108 Z2262 108),(R Z3315 u127 127)⟩,⟨(R u78 Z650 78),(R u15 Z1561 15),(R (R Z2562 u52 52) u58 58),Z3563⟩,⟨(R (R Z962 u17 17) u27 27),Z1818,(R Z2778 u53 53),Z3746⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3910,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1191,Z2058,Z3105⟩,⟨⟨Z469,Z4111,Z469,Z469⟩,Z1440,(R u101 Z2320 101),Z3339⟩,⟨Z777,Z1646,(R (R Z2616 u52 52) u59 59),Z3618⟩,⟨Z1016,(R u108 Z1862 108),(R u63 Z2814 63),Z3776⟩⟩,⟨⟨⟨Z160,Z3937,Z160,Z160⟩,Z1217,Z2135,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z501,Z4134,Z501,Z501⟩,Z1500,(R u78 Z2365 78),Z3437⟩,⟨(R u78 Z819 78),Z1729,Z2678,Z3656⟩,⟨(R u21 Z1044 21),(R u37 Z1913 37),(R (R Z2880 u52 52) u64 64),Z3820⟩⟩,⟨⟨⟨Z191,Z4039,Z191,Z191⟩,(R u121 Z1271 121),(R u108 Z2198 108),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z565,Z1533,(R (R Z2461 u44 44) u64 64),Z3509⟩,⟨Z920,Z1771,Z2694,Z3708⟩,⟨(R u85 Z1103 85),(R u37 Z1974 37),(R u57 Z2923 57),Z3858⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
