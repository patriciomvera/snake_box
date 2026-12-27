import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2670142 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 15906218149) (lf 999917328870719638) (lf 3277083)) (node (lf 7379454317793297612932) (lf 136901614280873) (lf 53332690051105) (lf 3342673)) (node (lf 118207768879239) (lf 117111747289221) (lf 1941613) (lf 83572547584016)) (node (lf 55528894275589) (lf 6376005711) (lf 1153058410315186360) (lf 1753174))) (node (node (lf 13221601413) (lf 12819226767) (lf 14698569883) (lf 3195179)) (node (lf 7674638256168252833928) (lf 68723570860085) (lf 1153045214430625952) (lf 3375457)) (node (lf 828750302635278484) (lf 118210990497927) (lf 1007715) (lf 126454038577176)) (node (lf 3154452519) (lf 53331750395977) (lf 1711436586065559612) (lf 3154452519))) (node (node (lf 13355786375) (lf 3959857203) (lf 14832853205) (lf 3473719)) (node (lf 46732801155093) (lf 16980091053) (lf 8707908163813707907236) (lf 3539303)) (node (lf 990895282450497676) (lf 114912455614661) (lf 2056419) (lf 116560312827956)) (node (lf 26940786663433) (lf 6107603027) (lf 25636585566) (lf 26940786663433))) (node (node (lf 92918464454791) (lf 103916265447573) (lf 53332690001999) (lf 3211591)) (node (lf 12147925125) (lf 9445602263833815416992) (lf 8781695141208057757862) (lf 3449251)) (node (lf 53330676293649) (lf 5436448837) (lf 16443416757) (lf 116561655005256)) (node (lf 483375) (lf 1531274456545656852) (lf 3326211) (lf 483375)))) (node (node (node (lf 9798992004) (lf 3288719399) (lf 9076798001593970114710) (lf 3522847)) (node (lf 13758472325) (lf 136902151184537) (lf 1585320401457348640) (lf 3473749)) (node (lf 13745439023113) (lf 1026932878649892996) (lf 1639378441399271468) (lf 117657408552976)) (node (lf 125905692598437) (lf 7449731143) (lf 8389615707) (lf 126458870415456))) (node (node (lf 7231862348606289805445) (lf 35737416622097) (lf 68725987057755) (lf 3326251)) (node (lf 12013707411) (lf 68723570810925) (lf 1876069) (lf 3514795)) (node (lf 1270064576834265106) (lf 127008023044231) (lf 811059) (lf 98967321215016)) (node (lf 56627600613383) (lf 123709085573321) (lf 141304224719037) (lf 56627600613383))) (node (node (lf 13355901063) (lf 12148170899) (lf 15101305045) (lf 3244349)) (node (lf 10268876947) (lf 175926223011888) (lf 1892455) (lf 3342701)) (node (lf 1288081172622163982) (lf 1044949476249747652) (lf 1859763) (lf 1474612)) (node (lf 1333091880732491784) (lf 14430150867) (lf 141304224751809) (lf 1333091880732491784))) (node (node (lf 110512261111943) (lf 9002857885867424759956) (lf 6510338127) (lf 3408201)) (node (lf 1237015) (lf 46734143692805) (lf 136904835916005) (lf 3187075)) (node (lf 12953329809) (lf 7315497029) (lf 2039929) (lf 1638472)) (node (lf 1532079) (lf 1098999269653364884) (lf 3514795) (lf 1532079)))) (node (node (node (lf 4630585349) (lf 7449468967) (lf 8255152219) (lf 3309863)) (node (lf 113811198713999) (lf 4094124083) (lf 141302345490641) (lf 3424599)) (node (lf 1261025489527685128) (lf 56630687899719) (lf 138554371571884) (lf 92369177608216)) (node (lf 125906229502117) (lf 16040730831) (lf 8255135803) (lf 1867876))) (node (node (lf 1543626759) (lf 11215908654132681342992) (lf 68725987057741) (lf 3375413)) (node (lf 14161240211) (lf 12685107381) (lf 1603336999258325028) (lf 3391845)) (node (lf 10805797013) (lf 1646665) (lf 2056437) (lf 117659019165736)) (node (lf 96218610196615) (lf 114912724066449) (lf 9445872513900345131228) (lf 96218610196615))) (node (node (lf 40133852209159) (lf 33538661720085) (lf 139103053717709) (lf 3408193)) (node (lf 14295408787) (lf 106115691389105) (lf 1612349146651181094) (lf 3342703)) (node (lf 4362346521) (lf 1044949476249731208) (lf 16712114405) (lf 116561118134336)) (node (lf 101716168319113) (lf 14430134419) (lf 141303889002688) (lf 101716168319113))) (node (node (lf 92919001325701) (lf 20804157478) (lf 778319) (lf 3539273)) (node (lf 204823) (lf 11953868503918762827780) (lf 136904835915945) (lf 3416479)) (node (lf 123708011454609) (lf 15906513101) (lf 3080313) (lf 123159530176596)) (node (lf 7315267629) (lf 1761367) (lf 3178773) (lf 7315267629)))) (node (node (node (lf 10000343173) (lf 11879702671) (lf 14832853147) (lf 3457321)) (node (lf 7674566190327676371080) (lf 12550824091) (lf 1013431976714698912) (lf 3277149)) (node (lf 101715094462601) (lf 118211393167559) (lf 1648378493358686254) (lf 116558433779736)) (node (lf 1026919682631073957) (lf 16040714383) (lf 2072701) (lf 138553901154406))) (node (node (lf 4765048839) (lf 106114751733905) (lf 123709890978005) (lf 3522869)) (node (lf 46730922074131) (lf 16980123837) (lf 128108474179749) (lf 3539301)) (node (lf 14832607393) (lf 12101424440460528091144) (lf 2056439) (lf 136350717116456)) (node (lf 95668787273862) (lf 941365585509941392) (lf 9335178535360133824700) (lf 95668787273862))) (node (node (lf 40133852274697) (lf 1387141674136010772) (lf 1826911) (lf 3547567)) (node (lf 14295441557) (lf 141300197695649) (lf 127008828350631) (lf 3252619)) (node (lf 6510092321) (lf 1695949) (lf 16980549845) (lf 126456722931776)) (node (lf 8560118009301034123400) (lf 51132995510293) (lf 3227907) (lf 8560118009301034123400))) (node (node (lf 110512261177481) (lf 106115288703145) (lf 123160269373646) (lf 3260747)) (node (lf 188435) (lf 125908377215173) (lf 128108474212521) (lf 3383707)) (node (lf 29139809902597) (lf 15906611405) (lf 1153058410315284712) (lf 138552693194836)) (node (lf 11879686309) (lf 1540282755446259734) (lf 3424537) (lf 11879686309))))) (node (node (node (node (lf 1106053) (lf 15906349229) (lf 1108007568553951382) (lf 3326235)) (node (lf 9731940485) (lf 136901614280857) (lf 53332555735073) (lf 3375445)) (node (lf 83573018345606) (lf 125907840311429) (lf 68726792429645) (lf 92368640737296)) (node (lf 10773348923201055662084) (lf 7449747535) (lf 1153058410180968632) (lf 136353804124246))) (node (node (lf 11074183301) (lf 16040452239) (lf 9224371956933029675162) (lf 3244331)) (node (lf 1543675923) (lf 35738221977645) (lf 6913040483) (lf 3408225)) (node (lf 828746454143238280) (lf 127007083520135) (lf 1007699) (lf 1245208)) (node (lf 56628003282983) (lf 53331750395921) (lf 14020088513050138345532) (lf 56628003282983))) (node (node (lf 11208351879) (lf 483379) (lf 16980353243) (lf 3506487)) (node (lf 46732801122309) (lf 12819316910) (lf 9003056068993060733092) (lf 3178861)) (node (lf 990895282853150860) (lf 114912455614601) (lf 2056403) (lf 117659824472116)) (node (lf 1333091880732508196) (lf 5704933395) (lf 25636487262) (lf 1333091880732508196))) (node (node (lf 110510650499207) (lf 101716973625493) (lf 6510338135) (lf 3227975)) (node (lf 14295408773) (lf 1613893) (lf 9076843046387410583718) (lf 3473785)) (node (lf 10805780625) (lf 6241787981) (lf 16712130791) (lf 117661166649416)) (node (lf 163831125229612) (lf 117112149942421) (lf 3350935) (lf 163831125229612)))) (node (node (node (lf 1089541) (lf 3288719375) (lf 1794139) (lf 3178789)) (node (lf 1171471) (lf 136901614182553) (lf 12986944728738600452128) (lf 3490133)) (node (lf 18143619751945) (lf 1026937276964839556) (lf 139104127590605) (lf 123154966773776)) (node (lf 99517145063557) (lf 7449862223) (lf 8389615675) (lf 1835104))) (node (node (lf 1105927) (lf 35737416605737) (lf 68725718605909) (lf 3457327)) (node (lf 10403111059) (lf 11658900736126696767532) (lf 59930162274341) (lf 3539297)) (node (lf 12550627475) (lf 963883583378350214) (lf 679987) (lf 105564391079976)) (node (lf 6912598055) (lf 114912858284177) (lf 141304224653533) (lf 6912598055))) (node (node (lf 13356032135) (lf 12550824083) (lf 139103322218701) (lf 3326269)) (node (lf 99516071190675) (lf 175926223011872) (lf 61029808365607) (lf 3211631)) (node (lf 1288081172622131214) (lf 936859236700815496) (lf 1728691) (lf 136351522422836)) (node (lf 101716168335525) (lf 14698586323) (lf 141304224555201) (lf 101716168335525))) (node (node (lf 84122371432581) (lf 9002839869819446395028) (lf 794719) (lf 3424585)) (node (lf 1677910035) (lf 55530236715013) (lf 128108608659657) (lf 3219847)) (node (lf 15100813457) (lf 7315628109) (lf 3080313) (lf 136352864600136)) (node (lf 12483674284) (lf 1098995421161226388) (lf 3547567) (lf 12483674284)))) (node (node (node (lf 2483200005) (lf 11142328842871013425166) (lf 6241869851) (lf 3375401)) (node (lf 44533509398543) (lf 8254890043) (lf 141302345490593) (lf 3490135)) (node (lf 1261025489527668744) (lf 56629748359175) (lf 1957999) (lf 98966247473176)) (node (lf 125905692565637) (lf 14966972615) (lf 16980599003) (lf 136354743648356))) (node (node (lf 2617368583) (lf 106114751783081) (lf 68725718556749) (lf 3391797)) (node (lf 7748434236364146507923) (lf 139100906021045) (lf 1603340847750348836) (lf 3424613)) (node (lf 12684894363) (lf 44535120453701) (lf 2007267) (lf 123156577386536)) (node (lf 127005338443943) (lf 123709085556881) (lf 9445872513900345131196) (lf 127005338443943))) (node (node (lf 22541666164741) (lf 1387141674136125476) (lf 14832804045) (lf 3440961)) (node (lf 117110136283283) (lf 106115557171361) (lf 1612345298024710182) (lf 3482023)) (node (lf 6509830169) (lf 647245) (lf 16712114389) (lf 117660629778496)) (node (lf 8560118009301034123428) (lf 14698569875) (lf 3162371) (lf 8560118009301034123428))) (node (node (lf 110511187370117) (lf 20804157462) (lf 123710025195735) (lf 3162443)) (node (lf 5838675991) (lf 117111747322053) (lf 128108608430249) (lf 3441021)) (node (lf 1351717) (lf 14832738501) (lf 3080313) (lf 126458065109076)) (node (lf 4094009381) (lf 1540282755446358086) (lf 3277077) (lf 4094009381)))) (node (node (node (lf 11074084997) (lf 16040468655) (lf 14967070931) (lf 3506473)) (node (lf 7674638247921714299016) (lf 1548349) (lf 1153045214564941984) (lf 3293533)) (node (lf 101715631349909) (lf 127007486189767) (lf 131407143362735) (lf 117657945423896)) (node (lf 1026915284316102788) (lf 1712209) (lf 68726792364093) (lf 2031736))) (node (node (lf 9597689991) (lf 864788446912544936) (lf 139103322218715) (lf 3359031)) (node (lf 46732801122323) (lf 12685058221) (lf 130307497435301) (lf 3359079)) (node (lf 846764701211852940) (lf 1477220814650114056) (lf 2023651) (lf 138549740404776)) (node (lf 126455515504774) (lf 1008921229322190992) (lf 9445872510601273245884) (lf 126455515504774))) (node (node (lf 40134926016521) (lf 101716973740197) (lf 53332690034775) (lf 3178821)) (node (lf 99516071190661) (lf 7121298999747529801888) (lf 131407143297191) (lf 3375481)) (node (lf 35736342700049) (lf 1794253) (lf 16980549813) (lf 1572928)) (node (lf 8560118009301034107016) (lf 1531274456545771588) (lf 3252619) (lf 8560118009301034107016))) (node (node (lf 110512261243017) (lf 106115288703129) (lf 123160269340878) (lf 3293515)) (node (lf 188423) (lf 117111478853765) (lf 136904835670185) (lf 3408255)) (node (lf 55528894308389) (lf 15906480269) (lf 9445854497302812360888) (lf 123159664394326)) (node (lf 15906250925) (lf 12617996332616565440534) (lf 3473689) (lf 15906250925))))) (node (node (node (node (lf 1204357) (lf 15906218125) (lf 1108003719927611542) (lf 3359007)) (node (lf 11611021453) (lf 106115288604825) (lf 1585320401457348688) (lf 3391829)) (node (lf 117657878806662) (lf 125908377182341) (lf 68726792429613) (lf 109960827043856)) (node (lf 10773348927599370608644) (lf 5436465167) (lf 2056315) (lf 138552827412566))) (node (node (lf 13221666949) (lf 1450033) (lf 1810525) (lf 3260715)) (node (lf 1812127763) (lf 68723839311925) (lf 194620404039779) (lf 3440993)) (node (lf 828750302635278472) (lf 127008023109831) (lf 1007667) (lf 136349643374616)) (node (lf 2751782919) (lf 53331750363153) (lf 141304224768237) (lf 2751782919))) (node (node (lf 13355835527) (lf 417811) (lf 123709890928845) (lf 3522871)) (node (lf 10182981044251920580612) (lf 1581121) (lf 9003074083391570215076) (lf 3244397)) (node (lf 6375612439) (lf 128107132035269) (lf 2056371) (lf 123157382692916)) (node (lf 1333088032240467976) (lf 6107619411) (lf 210014909087838) (lf 1333088032240467976))) (node (node (lf 92919001325703) (lf 6936804533563976614036) (lf 6510338135) (lf 3342663)) (node (lf 14295670933) (lf 46734412161093) (lf 9076870068535266164902) (lf 3506553)) (node (lf 12953329817) (lf 7315529805) (lf 16712130775) (lf 123158724870216)) (node (lf 1433773) (lf 1098999269653364932) (lf 3416479) (lf 1433773)))) (node (node (node (lf 1409359877) (lf 7449485359) (lf 6376104027) (lf 3195173)) (node (lf 9961593105863934074886) (lf 864792845361676440) (lf 1585320401457250336) (lf 3539285)) (node (lf 1261025489527685140) (lf 1630279) (lf 139104127590573) (lf 1179664)) (node (lf 125906229469349) (lf 14027448519) (lf 1007707) (lf 136354475212896))) (node (node (lf 2617319431) (lf 35737416572945) (lf 53332555767885) (lf 3178801)) (node (lf 12013723795) (lf 11658900734477227950124) (lf 1603340847750594628) (lf 3342691)) (node (lf 14698111123) (lf 1035941177416278150) (lf 1666398938913718322) (lf 109962437656616)) (node (lf 6912532487) (lf 123709085573265) (lf 141304224653501) (lf 6912532487))) (node (node (lf 1122313) (lf 102266662445202) (lf 15101305037) (lf 3350935)) (node (lf 117108257235091) (lf 175926222913568) (lf 61029808136231) (lf 3285391)) (node (lf 1318945) (lf 1044945627757707400) (lf 9224480056518695862450) (lf 138550545711156)) (node (lf 101716705222823) (lf 14295916691) (lf 141303956119745) (lf 101716705222823))) (node (node (lf 92918464454789) (lf 9002857884217955877012) (lf 778331) (lf 3457353)) (node (lf 1677910035) (lf 55531042086981) (lf 128108608659625) (lf 3375485)) (node (lf 15101075617) (lf 14027432133) (lf 3080313) (lf 138551887888456)) (node (lf 3288703013) (lf 9003002017000365523092) (lf 3383707) (lf 3288703013)))) (node (node (node (lf 4630683653) (lf 11879702695) (lf 14967087323) (lf 3408169)) (node (lf 44533509398537) (lf 12685107355) (lf 141302345474209) (lf 3539287)) (node (lf 101715094462613) (lf 12027664488512367419398) (lf 7449927759) (lf 105563317338136)) (node (lf 125906229436549) (lf 16040714439) (lf 16980598971) (lf 138553766936676))) (node (node (lf 2617434119) (lf 106114751783057) (lf 12839492374438441861196) (lf 3424565)) (node (lf 1220629) (lf 12953559221) (lf 130307766132933) (lf 3457381)) (node (lf 12684894357) (lf 40136939708425) (lf 2007251) (lf 125355600674856)) (node (lf 127004935774343) (lf 123709085524113) (lf 9445872513900345000124) (lf 127004935774343))) (node (node (lf 40133852209157) (lf 1387141674136125460) (lf 16980353237) (lf 3506497)) (node (lf 10268876933) (lf 141300197728433) (lf 1612349146650951718) (lf 3359091)) (node (lf 4362346513) (lf 745551) (lf 16712114357) (lf 123158187999296)) (node (lf 8560081976655523119240) (lf 981902380739747986) (lf 3187075) (lf 8560081976655523119240))) (node (node (lf 92919001391241) (lf 170427658059798) (lf 123710025162959) (lf 3195211)) (node (lf 1677910023) (lf 125907840344261) (lf 136904835899593) (lf 3539325)) (node (lf 29140078370853) (lf 15906480325) (lf 3080313) (lf 1736788)) (node (lf 7315234853) (lf 1540282755446358038) (lf 3375385) (lf 7315234853)))) (node (node (node (lf 13221568645) (lf 11745419407) (lf 16846151899) (lf 3522857)) (node (lf 7674638256168252850316) (lf 35738222026805) (lf 9445746397716005126304) (lf 3342685)) (node (lf 6789122479188201341064) (lf 113812943986823) (lf 16040902862) (lf 123155503644696)) (node (lf 1026919682631049348) (lf 53331750412361) (lf 1711436586065690716) (lf 2064508))) (node (node (lf 10134560903) (lf 1466419) (lf 15101305051) (lf 3408183)) (node (lf 29138736029701) (lf 139100905971885) (lf 9003074085041039229124) (lf 3424615)) (node (lf 990879889287708812) (lf 1477224663142154248) (lf 2023635) (lf 105565196386356)) (node (lf 1384489) (lf 1728595) (lf 210014909087838) (lf 1384489))) (node (node (lf 40134926082057) (lf 101716973740181) (lf 6510338139) (lf 3227973)) (node (lf 117108257235077) (lf 9445602264933595545760) (lf 9076870068535266394310) (lf 3408249)) (node (lf 53328528744465) (lf 1794255) (lf 16443547861) (lf 136352327729216)) (node (lf 385069) (lf 1531274456545771540) (lf 3260675) (lf 385069))) (node (node (lf 6198790635083801870468) (lf 136902151184565) (lf 122610177982670) (lf 3342667)) (node (lf 712727) (lf 125907571875973) (lf 1117020816129425576) (lf 3441023)) (node (lf 55528088969221) (lf 1695823) (lf 1153058410315284664) (lf 125358687682646)) (node (lf 12684992677) (lf 118211661586583) (lf 3490073) (lf 12684992677))))) (node (node (node (node (lf 1204359) (lf 1433647) (lf 1108007568553853078) (lf 3408159)) (node (lf 13758505101) (lf 136902151184553) (lf 12986944728738600452128) (lf 3424597)) (node (lf 1253401) (lf 954875284611965060) (lf 1639370194458083372) (lf 116557896908816)) (node (lf 99517413531813) (lf 6375989319) (lf 1024123) (lf 125359358771296))) (node (node (lf 13221798021) (lf 35737416622121) (lf 53332555817045) (lf 3309867)) (node (lf 10134659219) (lf 68723839311917) (lf 15504023779) (lf 3490145)) (node (lf 828750302635262088) (lf 127007486173319) (lf 811091) (lf 138548666662936)) (node (lf 6912548903) (lf 12396576851988690042896) (lf 141304224768221) (lf 6912548903))) (node (node (lf 11208417415) (lf 12550840499) (lf 139103322218709) (lf 3178813)) (node (lf 10182981059645083369476) (lf 1441187618913386528) (lf 9003074085041038983332) (lf 3309933)) (node (lf 1288081172622163990) (lf 128106595131529) (lf 1859795) (lf 125356405981236)) (node (lf 1333091880732508168) (lf 6107586579) (lf 141304224751841) (lf 1333091880732508168))) (node (node (lf 110511187370119) (lf 9002857885867424759972) (lf 6510338127) (lf 3375433)) (node (lf 117110136283269) (lf 55531042054213) (lf 9076870067985174806694) (lf 3539321)) (node (lf 15100813465) (lf 6241755205) (lf 16577781975) (lf 126457259802696)) (node (lf 1532077) (lf 990909030104334484) (lf 3449251) (lf 1532077)))) (node (node (node (lf 2483101701) (lf 3154436111) (lf 6241869907) (lf 3211559)) (node (lf 113809185431687) (lf 1116998273120764072) (lf 1585320401323032608) (lf 3359063)) (node (lf 1261021641035644936) (lf 56630151028807) (lf 130307430383788) (lf 136349106503696)) (node (lf 125905424130181) (lf 14966989007) (lf 1007675) (lf 138553498501216))) (node (node (lf 4764803079) (lf 11215841098488869093392) (lf 68725987057749) (lf 3244337)) (node (lf 12013756563) (lf 106115557187765) (lf 1603340847750594596) (lf 3375461)) (node (lf 119859250946194) (lf 1035945575865442438) (lf 2023669) (lf 116559507521576)) (node (lf 10847144907794660253702) (lf 123709085556937) (lf 139104127525053) (lf 10847144907794660253702))) (node (node (lf 22541666164743) (lf 1482805) (lf 16980386013) (lf 3375425)) (node (lf 12147925139) (lf 1441187618913386528) (lf 1612349146651181126) (lf 3309935)) (node (lf 2214797329) (lf 1044949476249747592) (lf 16980582645) (lf 109964048269376)) (node (lf 101716168335497) (lf 14698602707) (lf 141304157438144) (lf 101716168335497))) (node (node (lf 110510650499205) (lf 9002857885867424645268) (lf 778327) (lf 3490121)) (node (lf 1677910023) (lf 55531042021381) (lf 136904835915977) (lf 3391869)) (node (lf 123708011454617) (lf 14832771277) (lf 3080313) (lf 117661971955796)) (node (lf 4094042157) (lf 1098999269653250196) (lf 3293455) (lf 4094042157)))) (node (node (node (lf 4630814725) (lf 12819243183) (lf 16846135515) (lf 3424553)) (node (lf 6493974569610265067656) (lf 12819325083) (lf 1153045214564942032) (lf 3178845)) (node (lf 101715631349911) (lf 12027736550504854511622) (lf 7449927727) (lf 109961363914776)) (node (lf 810742502202318980) (lf 16040845519) (lf 138555311210682) (lf 1884262))) (node (node (lf 4764917767) (lf 106114751766697) (lf 12839492372788973043788) (lf 3506485)) (node (lf 29138736029715) (lf 139101174472885) (lf 130307766132901) (lf 3506533)) (node (lf 14832378005) (lf 1477224663142154308) (lf 2007219) (lf 1376296)) (node (lf 127005338427527) (lf 1008921229322191048) (lf 9445872513899808129212) (lf 127005338427527))) (node (node (lf 22541666230281) (lf 1387137825643986964) (lf 16980353229) (lf 3522881)) (node (lf 12147957909) (lf 141300197728417) (lf 128108608413863) (lf 3539315)) (node (lf 6509830161) (lf 181425459019852) (lf 16980549861) (lf 125357211287616)) (node (lf 8560118005452542083208) (lf 1744981) (lf 3195139) (lf 8560118005452542083208))) (node (node (lf 110511187435657) (lf 20804059158) (lf 123160269373654) (lf 3244363)) (node (lf 5838675991) (lf 112713432342661) (lf 136904835899561) (lf 3359103)) (node (lf 55528357437477) (lf 13758931085) (lf 141303956185273) (lf 136353669906516)) (node (lf 7315365933) (lf 1540278906820018198) (lf 3408153) (lf 7315365933)))) (node (node (node (lf 11074117765) (lf 16040452263) (lf 14967070875) (lf 3162411)) (node (lf 7674638256168252850312) (lf 68723839311931) (lf 1153045214564843680) (lf 3318163)) (node (lf 720660063086346376) (lf 127008023060679) (lf 16040706222) (lf 125354526933016)) (node (lf 1368103) (lf 53331750412305) (lf 1711436586065690684) (lf 138555109113976))) (node (node (lf 11208302727) (lf 434227) (lf 139103053766869) (lf 3424567)) (node (lf 46730922074117) (lf 16980091061) (lf 9003074085041039229092) (lf 3457383)) (node (lf 990895282853200020) (lf 1477224663142137864) (lf 2023603) (lf 109963242962996)) (node (lf 26940786663461) (lf 5839167571) (lf 25636585582) (lf 26940786663461))) (node (node (lf 84122371432583) (lf 103916265447589) (lf 6510338139) (lf 3293509)) (node (lf 117110136316053) (lf 9445602264933595480224) (lf 9076870068535266394278) (lf 3424633)) (node (lf 53330676293657) (lf 14631420108) (lf 16443547829) (lf 138551351017536)) (node (lf 483373) (lf 1531270608053633044) (lf 3293443) (lf 483373))) (node (node (lf 7379454313395251101828) (lf 101716973658265) (lf 1843297) (lf 3178833)) (node (lf 118207768879251) (lf 125908377247941) (lf 1049465172316979368) (lf 3539327)) (node (lf 55528894341157) (lf 5436465223) (lf 1121531563521933496) (lf 126458199326806)) (node (lf 11611185293) (lf 1108007568553951430) (lf 3522841) (lf 11611185293))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a923d0c4550b71 0x14dc13747a38dc2 0x3840c5826584ca 0x1e962c385c08a6f) (w 0x17023d3c3bf07e9 0x1cc00447a98a46 0x1bc435847ab80ce 0x16ec29885b68f5b)) (q (w 0x119623283f88b6f 0x16ee11f80c104a9 0x199c3d7c6f90d1d 0x134c29482748f63) (w 0x1ed637c863a8f67 0x43413987b78bea 0x1eee06087b9847e 0x1bba3dec46b0f49))) (q (q (w 0x1f0635187bf8de2 0x13062608533098d 0x60c0f181a104e1 0x17542ed860b0c46) (w 0x131e00085d30bb2 0x4f40a18295025d 0x17042928272852b 0x17a437e86430f87)) (q (w 0x1f1634886930bce 0x223e3c52b07e9 0xfa401287c981a2 0x14d41f347cb87ca) (w 0x150c1f443e787de 0x1f362ac85b107df 0x3f43e7c23f04e5 0x1f4e1df83dc8fa3)))) (q (q (q (w 0x100420185670659 0x1f5e37c86f68fab 0x74613681d104d1 0x11bc3ecc7c507e9) (w 0x101a3edc3bf01fa 0xc64200c4010a7a 0xbec1f5440788ea 0x11923efc0e70fbb)) (q (w 0xa2c395446581e6 0x1bdc2e147e18eba 0xa042bf47e38bda 0x17242e387548fcb) (w 0x1e3c2e6875e8fcf 0x14e42d847e98fce 0x9fc13d872a8fd7 0x1bdc37c86da8fdb))) (q (q (w 0x1b7c2b847ef8ade 0x1be434147f18bce 0x1bc432847f38d1e 0x1fde14487e08feb) (w 0x16062c1852f0b01 0x1ce22c1c6eb0ce9 0x1f863f087f7050a 0x1fde37b86f90d41)) (q (w 0x1b5429647f9891a 0x154c2bc46d58bda 0x17b437b85c08ff7 0x1b8431a47fd8c9e) (w 0x20063da86308fff 0x12c2401c4fb0b01 0x1bc434248058a4e 0x202627c84bc900f))))) (q (q (q (q (w 0x138a3f1c7e30d41 0x1aa4353480b863e 0x203624686550d4f 0x1012407c7f50c65) (w 0xa1c3924811863e 0x1f863f087110e2a 0x15f2409c5870b79 0x1b8434348158a9e)) (q (w 0x17a431b8256902f 0x148c2de48198d16 0x1c4413c87149037 0xbcc1f247118fda) (w 0x207636e85708fdb 0x2086342881f8bca 0x1002411c5870b7d 0x1be432748258642))) (q (q (w 0xb343f88652904f 0x17b432782cc8fe3 0x1ed432748298dee 0x8de11b81ea9057) (w 0x8fc12b881f0c65 0x83e1078270903f 0x9c2416c2f307cd 0x8fc12b482f8c76)) (q (w 0x109428085b89063 0x15542a7874c9067 0x20d629285be8e9b 0x20de2a785590eed) (w 0xd5c313869f0cf5 0x15942be483983c6 0x1dac2aa873e9077 0x20f612482688e7f)))) (q (q (q (w 0x2241fc4fb0afd 0xadc2da48418642 0x178c31448438ab6 0x14d4202462983c6) (w 0x18cc37886dc908b 0x21261e483e8908f 0x12c2425c7a907e5 0x156c2da484d8a52)) (q (w 0x16540f5484f857e 0x203640682cc90a3 0x122c429c7f70f49 0x11542ac83e890ab) (w 0x2166229835e90af 0xdb41a7485b8882 0x7e40f5485d869a 0x2186378863290bf))) (q (q (w 0x1a2240cc81907bd 0x12c41ef86b50da6 0x209e41386f690c7 0x1a2a414c8290b85) (w 0x10bc39348658d52 0x219e140857a8e4f 0x21a60b381650ea9 0x21ae32986e10dbd)) (q (w 0x1aea412c4731049 0x16342e046bb8df2 0x21be29285c090db 0x22438c5930845) (w 0x110c1af48738192 0x21de29583de90eb 0x213a313c62703c5 0xdcc1af4879889e)))))) (q (q (q (q (q (w 0x4b4211487b882a 0x144c2e1412d87a6 0x21fe3d483f490fb 0x22060b280d7024d) (w 0x1bca441c82b0595 0x216c3e547ff8ffe 0x221e37086f2910b 0xb2a3ffc7ff0b41)) (q (w 0x222631985e50ca2 0x38c1f3488b84aa 0xd7c004845305e6 0x223644283cb079a) (w 0x22447c4531059 0x21ca448c0dd019a 0x161c2d0489381aa 0x225e2c3859e912b))) (q (q (w 0xfa2444c88904a5 0x21ee44883eb10f6 0x22660f4841d0b2d 0x100a44dc7b50dd9) (w 0x1ef243dc3c910f6 0x9c244ec5ed0dee 0x226e2c385a11136 0x153244fc3c91109)) (q (w 0x3fc1f4824d0b4e 0x169e1e4887b022a 0x14943ea84590b81 0x1bdc13b827101d2) (w 0xb3432785ed0c76 0x20be2f6882e90f7 0x220c13848a18c62 0x1fd63fa86ee9107)))) (q (q (q (w 0x194a451c0d5024d 0x130a452c6170dc2 0x118c1f948a785f2 0x22ae2f6868f1153) (w 0x6e4456c1e90b2d 0xd5c2c186ca915f 0xcaa458c5190b07 0x212a459c04b113e)) (q (w 0x179c2f486fd0d26 0x118c138863f0c86 0x22d637086909097 0x17041f988b78dfa) (w 0x118c42585250a56 0x22e60ac82cc9097 0x1a94335c6e10cd5 0x22f60cf884a9177))) (q (q (w 0x1bf445fc6e10c7d 0x230e2e082711183 0x1762380c05b0e01 0x80428848c58db2) (w 0x76a463c4bd0986 0x232628881fb0402 0x185a45ec30d1179 0x231433b48cb8dc2)) (q (w 0x1682462c3570002 0x8fc12947c18f82 0x22ae4558682919b 0x233e34286f10cd1) (w 0x12fa468c50b0979 0x14a413848d38a16 0x235e11f827091ab 0x21d246cc46b0919))))) (q (q (q (q (w 0x5ec258487588ae 0x17862f185e091b7 0x1a141ed852b04e1 0x19a42f685e50c76) (w 0x149c25645e38cce 0x1a1435883db11bb 0x227437646b18bca 0x6e244ec5010b3a)) (q (w 0x1bec3de48df8096 0x238e354869291c3 0x96c14648e58c86 0x20f6067883c84b7) (w 0x1e9229bc5370012 0xfcc34885e70dfa 0x161c2ce43f388c6 0x239e2c9854c8d23))) (q (q (w 0x1702474c46b1185 0x158c2bc48eb88d6 0x23a2477c4d711db 0xb9c3a748e98b0e) (w 0x15442bc48f18eae 0x57c152888a91e7 0x122247ac0c1047e 0x7340dc47c18f82)) (q (w 0x1fd42cf41cd842a 0x2396472827491ef 0x118c07b823f07f2 0x19be354866e91f3) (w 0x44c2ffc5eb0bfd 0x23f611f88e891f7 0x154c3a088ff833e 0xcf2480c8ef0aaa)))) (q (q (q (w 0x57c166490380ba 0x241e17383da920b 0x1d22484c5550e91 0x1554433490b8502) (w 0xf8440b86f290cf 0x130c28082e30b3a 0x148c1ee4817897e 0x17a4379868b0b42)) (q (w 0x18d631a86370bce 0x17662ed85d90001 0x219c2edc8ff0e91 0xf72345c4d70ac6) (w 0x1bcc29585e70d0e 0x1a1e31a85a104aa 0xf72433c5510979 0x23ca455c3bf1156))) (q (q (w 0xcea486c4d70ac6 0xb9c39b805d0bc6 0x178e217819f0f22 0x178a487c46b0911) (w 0x2404345830d121a 0x12ac0e245e38e46 0xf6c244859d0216 0x184c34186a10dda)) (q (w 0x22ac454868f0bda 0x161c3a183bf08c6 0x1cfc3948747063e 0xc342b485550aa2) (w 0x178c2bc842f033e 0x158c480868b11fe 0x65a085c72309ae 0x17419d44ab804e))))))) (q (q (q (q (q (q (w 0x30415286868bc7 0x1b2c37585d68d0f 0x119c2ebc5190002 0x9dc2e085bf01ea) (w 0x1a3e1b4859c8d17 0x185a394c0b507c1 0x17ac30e473f8f46 0x19162f586448c3b)) (q (w 0x20c23a3c8db0e6d 0x17ac31c47a38182 0x18e634687a30bd7 0x1532454c5010b39) (w 0xf44124835b115e 0x12fc0138009060e 0x22ae2a8804b10ce 0x22762c3842f1139))) (q (q (w 0x227425f818d1155 0x136426b85630bb6 0x15442cc831f07ae 0x22ae45d848e913b) (w 0x304292863504a9 0x78a31ac687054a 0xb9c3c846238c46 0x1cdc3b485e30d0f)) (q (w 0x22be34285e50cd2 0x1da233bc67706ad 0x10bc45783e10d0e 0x1a1c15a85368d0f) (w 0x176c2aa85cf04fa 0x1c8c025847f061a 0x22740858599063e 0x9a411e88e88d0f)))) (q (q (q (w 0x11fc2e7827d056a 0x22762aa8599033e 0xac615d82b103d5 0x2d4085889d0bb5) (w 0x148c2d0410b8d0e 0x179434286ef07b6 0x1a1e2a2826c8bb7 0x1bc42fb489d909e)) (q (w 0x72c12d46f18c66 0x22be3d6866884b7 0x66612f81fd0331 0x26a12fc54f11dd) (w 0x9c1b683770102 0xb9c337833691df 0x26c0e2839b0c36 0x66c3c8801b003e))) (q (q (w 0x8b438688ef10ce 0x57c3b4805d10f6 0x1cdc18681730eb6 0x6e40f2821d042a) (w 0x158c2a6859306be 0xc9426c84d70096 0x17240e5825b0a9e 0x1c8c0cf831f04be)) (q (w 0x66443a85b88c37 0xf44004802710ce 0x135c025861b0a86 0x72c2a7832509b2) (w 0x186e3d686148333 0x17417381c50966 0x142c3b487370f22 0x16942a683cf06be))))) (q (q (q (q (w 0x72c12d81990a02 0xc7c26c819f0ac6 0x5cc2a78723064a 0x70a0ccc25f0b92) (w 0x96e32985e70c2e 0x1e8a12fc1fd04d1 0x185e3a4823f1142 0x135c2b181990afd)) (q (w 0x3c43dd41998a9e 0x185e0cf861690eb 0x8341ef85230b7d 0x18b40c1822f05ce) (w 0x42e985d50c16 0xb34007876900b2 0x193c34186fd0226 0x3b42f685e70bea))) (q (q (w 0xa8c31d863f01ea 0x8fc44182710f76 0x1d6c0af80c1037a 0x1c8c18f8617033e) (w 0xa1c2bd45e78e92 0x179a30bc54f0b92 0x135c30b854f0fca 0x1b4c33645e78ac6)) (q (w 0x2be057824c8c2f 0x9c231fc54f0afd 0x18ec37b866d90de 0x123435085ed0fcb) (w 0x54c43a487b82be 0x23be04181429143 0x236247fc6530599 0x16438148d982a6)))) (q (q (q (w 0x143425f490180ba 0x24460788276921b 0xc7c3b449138c76 0x3d421388c4922b) (w 0x44424480b9017e 0x17b42fa86a10226 0x21ec1d0839d0fca 0x1edc08847e582be)) (q (w 0x1f54074887b84ee 0x57c02e87e508b2 0x15e42e4875b0e6e 0x135c025819f0ac6) (w 0x24542a78325063e 0x1a2a3eac7230bce 0x1bdc1388525048a 0x178c33385ed0c76))) (q (q (w 0x234c3c8873705ce 0xf3c004835f0016 0x6e410387d507a2 0x153c0cc85e7122a) (w 0x12c0cf84c9061a 0x1c8c19284d909ae 0x179e40385f68333 0x244a345c42d07b5)) (q (w 0x174c00046f7833e 0xa0429b45d38baa 0x42c0cc879c8a6f 0x179434283dc8217) (w 0x190c13b41998bee 0x18622eac6930bd2 0x18662fd85e98da6 0xfca342c8e507ed)))))) (q (q (q (q (q (w 0x15fa1f9c3bf061a 0x1bbc44a469384fa 0x1f5616586510bca 0x3d408847e582be) (w 0x17e637085f891cb 0x212c3a149138ca6 0x119407985d48e87 0x1e04391819f061a)) (q (w 0x118c3e2410b8216 0x24560a688748bab 0x1e0248bc10b0ee9 0x11543e589198792) (w 0xc34425854f0096 0x227a3e5c917033e 0xc14261489f864a 0x22f645e87809237))) (q (q (w 0x227e2aa804b113e 0x24762b185cf0af1 0x122248fc05d0221 0xac429b492188c6) (w 0x44229bc5550366 0x1bdc2f685f501e2 0x1dbc18f876100ba 0x57c0cf830d1096)) (q (w 0x12c29b872f0e46 0x1a4a29bc89f0216 0x1d442aa84d70ac6 0x42e085889f0a6e) (w 0x71229bc0bd0225 0x12c44245ed82f6 0x245c19283c90aa6 0x23f447c87848d27)))) (q (q (q (w 0x67c39187cb0d26 0x22341954693861a 0x168237bc5530096 0x18cc37782550a4a) (w 0xc7c45945e58bca 0x1cc2319c5530dee 0x1a4c3a146ef88c6 0xc94085830d033e)) (q (w 0x2d447d86aa8217 0x42c31946938912 0x21c1db410b922e 0x1d2204bc097013e) (w 0x18ce08583b78506 0x15fa37bc163013d 0x1d3426b85630c66 0x1d0e2a9857e8c67))) (q (q (w 0x12f23e5c23f1185 0x142c46984ab8956 0x65c18384c2910b 0x164c2a6824d000a) (w 0xd7a446c88506be 0x2214446889f879e 0x14843578746910b 0x11ac31d87cb0df2)) (q (w 0x1e443b488d705ce 0x7940f485a7110a 0x67c02581b9049e 0x1dd42bf828b0af2) (w 0x6e40f485790b4e 0x93c2bf828b0096 0x136426b8563064a 0x136645e86330216))))) (q (q (q (q (w 0x1d422d3c45507d1 0x1e02319c7530fb6 0x1364186884b063e 0xa242bf44d9833e) (w 0x135c2b1847f0b9e 0x158c2bc84d90216 0x153c3ce44d989ae 0x23a226cc4d90c77)) (q (w 0x136611f84d9033e 0x100a3a3c28b0e85 0x1ec09347cb8792 0x8b416748858516) (w 0xa0c2aa857e911b 0x158c45ec7491167 0x42e26c810b09ae 0x9da26bc80104a9))) (q (q (w 0x12fa26cc2cd1056 0x18740e148d386ea 0x23ee00d835091f3 0x21ea47ec3c907d5) (w 0x12dc133491781e2 0x15f429c853f0b66 0x99a25bc5550b02 0x7ec2d9854503f2)) (q (w 0x24962a9857c9247 0x158c27484a709c5 0x24a62e6883a924f 0x221c359492b8aaa) (w 0x24be23a83fe925b 0x24c61e7847307fd 0x1fce3d387f307b9 0x24ce02e80570e09)))) (q (q (q (w 0x79c123819b04cd 0x24de1ca851e926b 0x24e628a85171071 0x16fa49dc4ef0afd) (w 0x24f635e86e10dfa 0x36c093801b04d5 0x250623787a4927f 0x250e22583af0941)) (q (w 0x1ada359c6e10d65 0x1b4c35f46b78d52 0x11cc21e849a8d7f 0x251e03988a2928b) (w 0x168e259892d0b45 0x48235ac6d30d69 0xf9a4a4c1250032 0x15442bf494b884a))) (q (q (w 0x253e2b184e9129b 0x1b7a4a8c0d704c9 0x1b7e2b585a1110e 0x22dc3d348878b0e) (w 0x254e3f787a4916f 0x255600c801b04c9 0x250242fc21710bd 0x3f423788b7916e)) (q (w 0x256602084e292af 0x9a4137824710bd 0x37c1f5426f85c2 0x14cc2a4826692b7) (w 0x14cc2a4826a92bb 0x15841e4895a92bf 0x258e1b884a092c3 0x10022f0c5e10001)))))))) (q (q (q (q (q (q (q (w 0x128c268496588e6 0x25a6191834e92cf 0x41212fc25f04d5 0x1c32082c0050006) (w 0x1254093496b845a 0x195e32c865692db 0x17f24b7c2f90335 0x1b8435e46b78d6e)) (q (w 0x1b8622383e88d7b 0x18223f9c3bf0fe5 0x150426246098cb2 0xb724b8c5b10cb3) (w 0x66a137c2b704de 0x1fea4b9c01f03fe 0xa6405749758aca 0xa662b28742815f))) (q (q (w 0x229a440c27b1101 0x155c48648a78aba 0x246e2ae891a921b 0x256a49dc5631275) (w 0x3f413b495b8ac2 0x25c62ab897092ef 0x245a15ec2bd1245 0x177c000492382a2)) (q (w 0x62ee80008bbf 0x78a2eec61f03c5 0x18940f1461f8c42 0x84e315821283c7) (w 0xd5a310c67306ad 0x19e41ab46258cea 0x19ce33d83568c57 0x12921abc67d06ad)))) (q (q (q (w 0x1b5c29644a58d5a 0x181637c86048a5b 0x17f2109c6d30425 0x1ba42ee45fd8d52) (w 0x188637486208bbb 0x187a306c6eb0c19 0x1bac312461f8dd6 0x197636c865c8c4b)) (q (w 0x2331c6d90cc5 0x1b340f140018d9a 0x18ae366862a83c7 0x197a2f7c69f0bdd) (w 0x1a7c34d465f8d3e 0x177e34f85de8ceb 0x180a339c69f0ce5 0x193432546038c9a))) (q (q (w 0xaf62ad82bc8c97 0x1eb40bd884d04a5 0x3f4139464d90c2 0x1bfc32282728cf3) (w 0x143c10185b48cf7 0xf9c1ba85430cfb 0x111c3e6855907d2 0x15b442382548d37)) (q (w 0x21ac165469f847e 0xda441c46a98ade 0x1ab625784b103e2 0x2233ec67d0b61) (w 0x3c413946cd879a 0x1b5e07484048da7 0x91c36cc02304cd 0x196c17846e9926a))))) (q (q (q (q (w 0x9944b981428cb7 0xf0c1e088c48dd7 0x44c2f383e08df3 0x211e455833e8bcf) (w 0x149c13281730961 0x21361f083db016a 0x2132435c2010a1d 0x21aa455c8070f5a)) (q (w 0x16d4133837986f2 0x24d629c853f0b66 0x2184403887704a9 0x16d40fd885092f3) (w 0x159449241fb8b6e 0x8c100819a90a3 0x16d42a2826704d2 0x1ba4134497b8b6e))) (q (q (w 0x3b42ec46e9848e 0x21b622e886c92fb 0x259a4bfc5430809 0x117c2444981834e) (w 0x260e07887c288bf 0x1f5c373864508d6 0x1ddc2bac5750db6 0x177432382ac930b)) (q (w 0x2e407a85e0930f 0x26260898111017e 0x262e07680b90219 0x2636029804f0bc1) (w 0x12224c7c98b1312 0x117443687f78fee 0x3b41394991884e 0x68431485e10486)))) (q (q (q (w 0x71c0be8177034a 0x91413949938392 0x26344c9499581da 0x3ac086498d932a) (w 0x117e213845e9327 0xf744cbc52b04e5 0x17dc2fa88070f6a 0x16d24ccc0f1021a)) (q (w 0x42f9499b8b2a 0x17ce07283e88003 0xf244cec55b08aa 0x188434b8436933f) (w 0x268e23585c29343 0x26324d2c98d06ad 0xfa24c6c6450c3a 0x149413849a781ce))) (q (q (w 0x174173833e9353 0x20c03780a09357 0x23ae2c788ea935b 0x25f2472c04f11c9) (w 0x18240a3497d81ea 0x1f5c3e149af8dfe 0x1aac35086451363 0x123a4dac48b1367)) (q (w 0x8418449b7885e 0x15842f949b986ee 0x162c2d049bb8792 0x26fe2a583e8937b) (w 0x1a424e0c6a7121d 0x15843ef49c38f7e 0x27161e485f28fbf 0x170a4e3c20d0b7d)))))) (q (q (q (q (q (w 0x54c48749c9841a 0x18843618508921f 0x15cc4e086e49397 0x27360f889ca9383) (w 0x273e10489a9138d 0x8c44e8c5dd0c59 0xe9c310867e8463 0x159c18f83fe8cff)) (q (w 0x14260f8850893a7 0x134a4eac24304e1 0x82413b49d78a52 0x140c17686b093b3) (w 0x26f614f89bc8d63 0x134a000c001018d 0x8244b34037806e 0x2fc08940c7841a))) (q (q (w 0xbb437c49db80a6 0x133a176c3dd07c2 0xda4eec3870716 0x17fc3734037806a) (w 0x18be2ec862e93bf 0x12b24f0c3650a11 0xdac4e649e38946 0x27961c185c2939b)) (q (w 0x15ca4f3c58f0b81 0x156c44e49df93be 0x27a62b08778913b 0xfb24f5c31f09b9) (w 0xe0c2de43ed8792 0x12324f6c467091a 0xa7c1654385870a 0x27c61d2833e93df)))) (q (q (q (w 0x7124f9c1a70389 0x11ac4a949f58026 0x27a62ad89e893ef 0x43405a88490ee9) (w 0x11644a949f981e2 0x27a64f489f893f7 0x27a24fcc52113d9 0x15c437385ff13ee)) (q (w 0x279424649e9884a 0x176433b846713cb 0x1b9435386db0fae 0x15c437385ff11ca) (w 0x1b9c2ff89db1316 0x27a421684270ae2 0x3a4200498b82a6 0x27f62a5840293d3))) (q (q (w 0x262e0a9898b1381 0x141a4e0c58f0b7d 0x14624ffc6730d8e 0x8ac31346d18da2) (w 0x262c3c04a01844e 0x123445d833e9317 0x26f43fa89ee9177 0xb3445281c69407)) (q (w 0x281e32b82ca940b 0x1702504c1a11409 0x6a426947f78fee 0x1ff63fe82ca8353) (w 0x20e2505c6ff0b81 0x17fc4c74a0d93ce 0x28341ab89a10dfe 0x1b4a506c22b044e))))) (q (q (q (q (w 0x232c4d24a0f847a 0x244c08948cb8f6a 0x26963da89b09227 0xcfa4d8c2cd0c9e) (w 0x712508c5fb0c2e 0x128c0d384b10c36 0x284e42984888c37 0x17142f786cf0a31)) (q (w 0x69c0d08525011a 0x52c48882730066 0x17d430287b50fae 0x12b2019c0f10222) (w 0x140c1b0859d125a 0x26041c484d2811b 0x1a8a1b0c1a70946 0xf244e945c59156))) (q (q (w 0x3a418684008bdf 0x274e1ac8478925b 0x1ef24c5c98b0f35 0x285e4888a159182) (w 0xfa41f583730611 0x286e00280d31433 0x100c1ff80490206 0x28762b285550792)) (q (w 0x191416681c11221 0x1edc4ca41c18cae 0xd5c2ec898f143f 0x244c166498f8cee) (w 0xa9c28285a29227 0x161c3e045a382ee 0x41c50e47c188d6 0x288632286c0943b)))) (q (q (q (w 0x19ca47bc8f70595 0x2822511c46708ba 0x117433b4a09844e 0x287c0884a2588ce) (w 0x280250fc97d0bb2 0x199c4c687d71382 0x146418b85e30ce2 0x28941ab86cf0cc6)) (q (w 0x198e22e84671446 0x199e2c782431185 0x181435283850295 0x3c408885f50bf2) (w 0x17e411688fe870b 0x3c41c281110066 0xd5c2c485a28067 0x2fc2ef85e10c4e))) (q (q (w 0x179c1ce83a10172 0x280c173842f108e 0x26aa1c2ca09085e 0x1eb430b84ad13c2) (w 0x90c138863d0c82 0x5f450f86c50c46 0x3d417384a30c36 0x20bc30946c590f6)) (q (w 0x188c0e38243105f 0x5f450f81770d8a 0x21ec07a82e70c36 0x71c45282c68d8b) (w 0x1b140f08227055a 0x5f40bb8a1f0c92 0x21ec07a82e70c36 0x22ec1ce8a0c83c3))))))) (q (q (q (q (q (q (w 0xe14173842d0cc6 0xe8405f898e855b 0x264442385e7073a 0x194c1ce88ca858f) (w 0x198c16688bb0c9e 0x2644163842d055a 0x109434942ad85ce 0xb1e1e483e507d6)) (q (w 0x1b5a30dc7d70cd9 0x178e2f18111061a 0xca324c6ff0b85 0x1864088466388b2) (w 0x19b602e87688c33 0xe1415681a703c1 0x3d40d2887a83c3 0x1dd41278a0903c2))) (q (q (w 0x1d6c4c58791143a 0x1d6a0f0c7690cda 0x7860f0866d0cc6 0x117c244842d131d) (w 0xe161d1848e855b 0x198e074830d0811 0x9a4088833b0a96 0x22ac05a85f70cd2)) (q (w 0x138a336c2e70bce 0x1e72204c4090a8e 0x1e4402e866d085e 0x1dd415a86938ed2) (w 0x287413e85650aaa 0x1b160f0898b0b92 0x262c13e88510ee9 0x109433687908daf)))) (q (q (q (w 0x1740de869312f6 0x1b143b486d7056a 0x78413e85650aaa 0x10944e2466d9316) (w 0x19ac2f146938aaa 0x122435586a50bfe 0x17416382e30d26 0x15942aa83c90ed2)) (q (w 0x171424442c788b2 0x1e7417382b5085e 0x172413e85c58eea 0x116416387690f22) (w 0x17162e28790858f 0x9942a283790b65 0x17fc08980b504d2 0x25ec21284890d56))) (q (q (w 0x1da402e85c5056e 0x19b422c82c710a2 0x15540de81e104fa 0xa6c2ed41e19316) (w 0x54c0f042c79156 0xde618c835e83c3 0x11fc1e4899d0b9d 0x1bfc4f282ac8b8b)) (q (w 0x14c02781c10d56 0x1d6c23587750066 0x9ca027c5c50067 0x1f7a0e0c64f0f6a) (w 0xbdc1a842ad8792 0x1fd416742f78762 0x171618f8400859f 0x18e1908063069d))))) (q (q (q (q (w 0xd322f1c3ab069d 0x6e2336c85d0616 0x1a4e27184dd043e 0xbda352c5f911fd) (w 0x21741dd406f80de 0x69c50b42f7869e 0xbdc1c7834e8777 0xd3c00e834885ef)) (q (w 0x1b5e18583488d8b 0x20a23efc1a71409 0x69c26c47f588d6 0x1b6636c8268908f) (w 0x1e7243dc03d0695 0x13bc452c7970776 0x15542b2804f0af2 0xca027c98b03c2))) (q (q (w 0x22019c04f133e 0x1724452404f87a2 0x9f42bf84ef0afa 0x78401985650aaa) (w 0x50a019c1531316 0x173c2be41e1810e 0xce0198780914b 0x27c2465c3910a3d)) (q (w 0xdd418448ff80b2 0x262e4ee848c92f7 0x9c201cc0390629 0x6b413a498d8356) (w 0x188c2ef897d131f 0xdfc267499f8c4e 0x12324c5c98b0706 0x2fc1f0446988d2)))) (q (q (q (w 0xa942cf49ab85de 0x111421c835e938b 0x2786055812e93bb 0x122a4f2c6a70dc9) (w 0xea424f448b8746 0x20562e3881493e3 0x49a501c55307d5 0x9ba504c07301b6)) (q (w 0xf9a137c5cb0ab6 0x12d433e4a0d888e 0xb9c163881c943b 0x207601f8958858f) (w 0x122435087af07e9 0x287e28084ac92b3 0x15f2035c06b024d 0x22513c54f0b92))) (q (q (w 0x13d44a64a2980ce 0x100c1c9832c9457 0x28b62b283d1080a 0x28be02680e90245) (w 0x28c602f81010249 0x28ce01384b90335 0x28d6090803d024d 0x9c09382d704c9)) (q (w 0xbec4b742d7803a 0x28de12f819a92df 0x27942424a3984d6 0x158c2bd4a3b8ad6) (w 0x137408584de8af7 0x28f61e484048217 0x42a4b7c96f07cd 0x28fe2b184e9094e)))))) (q (q (q (q (q (w 0xd22520c5c910a1 0xf241f24a43863e 0x291e17c83e4948b 0xf82524c4470b6d) (w 0x128c2574a4b85ce 0x116c1e28958949b 0x1fbc2df43c58852 0x3dc1fb445b8b0e)) (q (w 0x1fbe41083da87ef 0x15bc410c7b50db5 0x8fc528c273149f 0x2956253854c94a7) (w 0x8fc12a4a578aa2 0x296e2e6849a94b3 0x29761f2802507d1 0x11ac4d74a5f8aa6))) (q (q (w 0x1c44514a618f7a 0x29960af810c94c7 0x299e07182fb07cd 0xa52534c0e914a5) (w 0xea424c40898112 0x159c4f54a6b88ea 0x29be0b2812094db 0x65a538c5670809)) (q (w 0xae42db4a738402 0x29de074827294eb 0xfaa408c5671021 0xc7c1a64a7985f2) (w 0x1e862ac87a094f7 0x1b4a36bc6c50dad 0x8fc2b786e70c8a 0x23e647c86b894fb)))) (q (q (q (w 0x21e2406c46b1019 0xeb424f48798b8e 0x29fe2f586b8893f 0x2a0620183930809) (w 0x1222541c5650805 0x2a160af80f11366 0x1b4a543c27d04d1 0xa2441d4a89847e)) (q (w 0x1f4632287d09517 0xfee23783fb0d2a 0x1b8234ac4ef11d9 0xdcc1f546e18a9e) (w 0x1bd444a4a8d87d2 0x2a4615287d4951f 0x29ba0e0c1c10595 0x8b41664a6f8512))) (q (q (w 0x2a560d388d69527 0x2a5e18f84ef10b9 0xb3254cc4e911d9 0x19145444a9b82a2) (w 0xffc0248402953b 0x2a862b283c9153f 0x13740db83970a3d 0xe3c44f4aa389c6)) (q (w 0xd3c42e84050802 0x217601f80470aca 0x138c0238aa30801 0x101244fc5650652) (w 0x232c1a74aa5808e 0xcec3d883f6954f 0x207433643f780ba 0x15e429985530aa2))))) (q (q (q (q (w 0x158c00184ef0646 0x14f425a85788f63 0x2a1a554c7cd141a 0x69c4614a878aaa) (w 0x212e0d3884a9557 0x294253cc55d14f1 0x3642d34a518a4a 0x2ab61e485a78ab2)) (q (w 0x2abe08f82d90245 0x2ac629c8543153d 0x10024b1c9630b6d 0xebc24c4ab393f6) (w 0xebc17a834a956b 0x5b415a813e956f 0x2aee0a882ca9573 0x128255ec2f907cd))) (q (q (w 0x20941af4abf82ce 0xf341f44825880e 0x2b0e1e488109583 0x4041908ab71049) (w 0xf3453c4ab780ce 0x2b1e2398870958b 0xdc41f285430b61 0x1f3a564c55906da)) (q (w 0x80c2884acb81ee 0x2b3e1e78a9e959b 0x1922568c4f10afd 0xf4440846498c8a) (w 0x1a4c42e84e295a7 0x2176277831f0aca 0x21723fcc7f90b85 0x3644244ad5894e)))) (q (q (q (w 0x19143e74ad78aa6 0x2b6e18d834e95b3 0x1004033838f0695 0x37c4244add8202) (w 0x2b8617c8a4495bf 0x100a4e9c35b13a5 0x29cc25e4ae3879e 0x29ce29a85470986)) (q (w 0x492562c0cd1589 0x105423c4ae580ce 0x111c2ac83e495cf 0x37c2b0826a95d3) (w 0x2bb603d812495d7 0xc2a0ffc1ff032d 0xd261a486c506ea 0x13a577c7c704e9))) (q (q (w 0x159c20084030652 0x226c24088c2809f 0x147a578c5871106 0x91c1334af38436) (w 0x8cc11b4af5831a 0x18fe2b1863e846f 0x178257bc5551075 0x176a57cc0bb0186)) (q (w 0xf3c5634afb885e 0xebc1af4ac78876 0x9ca57fc3a915fb 0x1ebc3da80f70f8e) (w 0x30422a87749603 0x2b862ae8ae09607 0x2c161d281570919 0x21fa3f6c4450fd9))))))))) (q (q (q (q (q (q (q (q (w 0x191447186ff08c6 0x238c3d34b078c86 0x5644d84b098c86 0x1b2e36585189363) (w 0x244e02b822d1225 0x43a585c2e70961 0x206c1fa4b0d81e6 0xb6e0b482da9037)) (q (w 0x9aa587ca4f04e1 0x143c2d94b118a96 0xf2453c45b38896 0x27ae25389ea9627) (w 0x20ea58ac369066d 0x16fa41dc5550506 0xdd41834b179182 0x205e05a88169633))) (q (q (w 0x2c6e3a1853f15d5 0x16f62c384630b79 0x2bd23e9c42f0fa5 0x2bd613c855f055e) (w 0x138a490c1531241 0x143a58ec1b50646 0x16d21bdc37b040a 0x1ec08f4b1f88aa)) (q (w 0x2c8e1c784a09643 0x235a592c363086d 0xa945784b278c8a 0x2ca61448a2695e3) (w 0x2cae2b6882111ad 0x1f72569c0ff15a5 0x112c4b14b2d8792 0xf9c2ae89b892c7)))) (q (q (q (w 0x21224dcc3e90286 0xf245414b2f8aa6 0x2b7e2b08ade9507 0x291a085c5630215) (w 0xdbc5644a478aba 0x295e2b18a5686df 0x18fa4d3c561134d 0xa0c58d463f89de)) (q (w 0x286e2b08a1a9593 0x28b2358c4330d61 0x14bc49a4a2d800e 0x2361b1808c926b) (w 0xb5a3fac1590fe9 0x56c48942d7804a 0x11dc1ae847a9227 0x138429d84e488ef))) (q (q (w 0x13861e68a1a88f7 0x19b216bc27b05ad 0x207a272c34d004a 0x10b41ab4a1b82f6) (w 0x128c46d4b1b884e 0x3941f7884e91b7 0x1c5a598c55908aa 0x50a380c9330e02)) (q (w 0x69c593493386f6 0x31c41781c2964f 0x28c2ef40c7834e 0x12c413a8015006e) (w 0x21843d687b504ae 0x128c11f86150c26 0x14b230ac1a702f6 0x177c17885890786))))) (q (q (q (q (w 0x4419a83690a12 0x1ae425884af0d5a 0x7140e1802f164e 0x177432f86c30c2a) (w 0x69c26983610c4e 0x5ec11f80c70946 0x16441e3852c818f 0xbc437c852c878f)) (q (w 0x19dc4e5865d0b16 0xf0432d42f186d2 0x16441e3852d0ba6 0xda40f880c705e2) (w 0x1ae425884af066a 0xbc0e18361164e 0x128c0d384d3038a 0xbc60c08256818f))) (q (q (w 0xcd62c98443109d 0x2bba1b0c3750b6d 0x12c21b4c7b50f5e 0x8ba1e3c25714fe) (w 0xa4413845098c5e 0x14b646a84d08523 0x12e41844591841a 0x185654684b9804e)) (q (w 0x196e2b589e5091d 0x201c219868f07b5 0x7b40c2465d8f7e 0x1ae06d806a830b) (w 0x197e07f80cb0241 0x37c2b08a3715d5 0x1be6237887e8d5b 0x20be3d787d701fa)))) (q (q (q (w 0x1da2427c56b0db6 0x8fc57848d5874a 0x2796591849a9397 0x168251bc44f0b71) (w 0xc7c4984a7f854e 0x29442df4aef8ace 0x12341b1848894a3 0x2c8e28a879695e3)) (q (w 0x11ac43781591115 0x177c30881ae9667 0x2c9431586988c23 0x51c0188148966b) (w 0x2c9405d8af90252 0xd5c31086030d2e 0x12242468af10706 0x1954353864f0c0a))) (q (q (w 0x51e27589ea8063 0xb2a302c5df0c4d 0x17042c78b330062 0x170c0ac87a510da) (w 0x304445403188d6 0x188657c83568b1f 0x5640188a070dfd 0x1a5e03281248063)) (q (w 0x6ac28b8b1711ad 0xd861b9836093d7 0x8fc1b9c17b04ad 0x76400d81d2940f) (w 0x2c5e0b784a083b3 0x2c9610282030285 0x2cce027832d0801 0x159c0da832909c5)))))) (q (q (q (q (q (w 0x14661068518966f 0xf9a59cc2e51189 0x1b6259dc2fb01ba 0x2c3a36cc52f0a7e) (w 0x49a587c23f034e 0x244259ec125014e 0x1adc2564b3f834e 0x1e9423689388d6f)) (q (w 0x53c0884b418b7e 0x2d160d381c69687 0x28aa5a3c0c1021d 0x1ed454a4a2b8aca) (w 0x13d42c04b498c26 0x2d3607f81209697 0x12ba5a7c1a704ed 0x2d240e148f991f2))) (q (q (w 0xda25a8c17b034e 0x12ac25f4b5381ee 0x2d5602381b88957 0x26c623180fd1361) (w 0xfe623185d507f1 0x2d5e0b18893023d 0x1b9c36d86450c35 0x29725acc56f0c37)) (q (w 0x2d6e22385590792 0x12ba5aec25107c1 0x18a25afc1f303ee 0xb225b0c29d0546) (w 0x1764512480f901e 0x69c4eb827096c7 0x1b6c35d86e70c8a 0x236e17388da93af)))) (q (q (q (w 0x2d962c4842b0b39 0x71c30987b5167d 0x14bc29f82668c27 0x293e527827696cf) (w 0x169a552c04b1549 0x19ec2e14b698a7a 0x118c07b85d50f8e 0x2db6152803096d7)) (q (w 0x15f24e5c1a71395 0x288c4614b6f8b9a 0xcda5b8c2a10c4e 0x482457c4ad115e) (w 0x1f1c33d4b7381b2 0x3dc3d287c50f8f 0x252e171894a96eb 0x13525bbc17b04a5))) (q (q (w 0xb9c1ef44d59442 0x2de622483e69443 0x94a163c42f058d 0x17743614b7b8482) (w 0x5f417784b08d87 0x21262ac884896fb 0x8bc02a80510c5d 0x2dfe1da84988c5f)) (q (w 0x2e0631181a50bb1 0x2e0e2c582a10b3d 0xd9c31586990869 0x1a66216848e8c57) (w 0x6be0d7861f0c1d 0x1b9a307c01d024d 0x2e162b687d18fa2 0x29d25c3c01d07cd))))) (q (q (q (q (w 0x1f2a5c4c5cb089e 0x148426847cb8ace 0x2e361c188389717 0x191e2ee86470555) (w 0x48a1c2c4310709 0x6fc1294b8f81ba 0x19142f582c911ae 0x8fc53b41bf8cae)) (q (w 0x2dce0b28b729723 0x2a4a402c2e71009 0x155c25f4b9382c2 0x7560ce81d4972b) (w 0x1b525cbc0c30bb1 0xe2440944118822 0xd561aa84349733 0x167a21ac3871731))) (q (q (w 0x6140e34b998a0a 0x7bc3234185838a 0x2e661538b989737 0x9ec06b82b50dd5) (w 0x21f643e847a973b 0x2e7e15b85cb05c1 0x27d25cec1651739 0x4c0e449f5801a)) (q (w 0x5d42634ba1801a 0x19da263c17b047e 0x2dea5d1c4330856 0xd4c1aa4b7b8542) (w 0x7e00f81fe86a7 0x65a0ffc2a30591 0x7dc28343558a1a 0x2e9e0748120974b)))) (q (q (q (w 0x7ec57a85950b65 0x2e7c11982bd046e 0x189a119c55b056e 0x1d1211bc29d0546) (w 0x12c22d9c71d0182 0x3043a44af58946 0x21c2874b9f8e46 0x2ea60a185b9010a)) (q (w 0x33e06780e10011 0x2ce2070c5cb0465 0x2fc2f0423385d2 0x14641644b398172) (w 0x271c1644bab8b7e 0x7640ce81d2975b 0x7661b18336833b 0x1fca5d7c93709bd))) (q (q (w 0x15ea3f9c463085e 0x624486457b89e2 0x22de23188b6921b 0x25425d8c3b306bd) (w 0x11f424b4951857e 0xd641ad83711767 0x137a5dac67d0b62 0x22da5dbc5bf0a26)) (q (w 0x158c56848b781ee 0x12fc0128b1895a3 0x14fc13580258986 0x20d41394b198a76) (w 0x12fc17a8acc906b 0x10f4226835e9773 0x2ef610885be9777 0x46087801107bd))))))) (q (q (q (q (q (q (w 0x442352c6a50221 0xc1c4634a119422 0x10ec225835e977f 0xd441c6832e9783) (w 0x144c23d432f869a 0x25e600b89789787 0x2f16297853b0985 0x6ea4b3c93d12cd)) (q (w 0x10ac41c41bb842a 0x13dc4a642158866 0x1b0e3618506929b 0xf7440386a31241) (w 0x248606083bf085e 0x16025e3c1510219 0x5443dd4bc989e2 0x2f3614588029797))) (q (q (w 0x19e25e1c30d1785 0x18ac1ee46799612 0x113c24e4b0987be 0x191e0f98646893b) (w 0x2f1a5e7c07903b5 0x1aec06340f381e6 0xf1c31882ef178f 0x5ec2518b4904ae)) (q (w 0x5e42634bd1847e 0x85e10b81fa898f 0x1a1239fc73f0391 0x137c26e819f061a) (w 0x2f4e27785788d0b 0x1ae4357861d178d 0x8fc251817b095e 0x2f562948862978f)))) (q (q (q (w 0x172413e82b71269 0x19e6237867897af 0x15e25ecc5130215 0x25cc3434bdb89ea) (w 0x25ce0fe81968d0f 0x19e611f80fd0cf1 0x130a5d3c0b5174d 0xd562ab84bd06aa)) (q (w 0x2f7617e81950985 0x31a023c04709c5 0x1eb42f486bf16fa 0x5ec251863d0c82) (w 0x2ebc2714b7d847e 0x2f862ab879297bf 0xc2468c2f511a1 0x2df454a4be38536))) (q (q (w 0x2f9e4008a9497cb 0xb2c413c82710dd 0x7f425f48839106 0xc0cb41fd8956) (w 0x2f0e0cf8bc297d3 0xd7a188c3111095 0x2fae33e884b8b26 0x28404c82190475)) (q (w 0x8662ef82368133 0x8ee28584570b61 0x115e272832316ad 0x13962d883710cf9) (w 0x14183c30706a9 0x2fbe58085f497db 0x23ba0bac17504a5 0x209c44548ef81aa))))) (q (q (q (q (w 0x2c421083d4904f 0xf562b288148163 0x2a620a3c567028d 0x15445ed44218aa2) (w 0x2bb61458aec9533 0x8ea5edc55f17b9 0x159c204423b8aae 0x38613c80e08813)) (q (w 0x2f2a58cc52f1631 0x6ac2c84bcb81e2 0x31e0bd80c68b23 0x20f62ad82bf1079) (w 0x156c22a89bf04d1 0x16024dfc2bf01ca 0x14f41f28375143a 0x249429c84470b62))) (q (q (w 0x1a525eec5c70a9e 0x18fa5f8c54f0b8e 0x174586463f8506 0x2fce1c684dc961b) (w 0xc463c583110f2d 0x2fd62c9843b1769 0xb2a5fbc17904ad 0x6dc4934827904e)) (q (w 0x56c3524bf98646 0x107c09e46a580ae 0x50c3438a36827b 0xafc227855b1266) (w 0x145c324898c883f 0x1a1e11589868c93 0x7aa51bc0c30431 0x266e2ad82bf1336)))) (q (q (q (w 0x2fee391807b0ed1 0x1ccc3fdc5c70ff5 0x25ba5fec7390e5e 0xd5410085ab0046) (w 0xbe4453857910ce 0xd540118a0c92df 0x129c27582f9114e 0x3441e6885686ab)) (q (w 0x158c41b8bd2941b 0x29d622a8a7497a7 0x7ea5ffc02307cd 0x229a0fdc2df046a) (w 0xb8211ac4a709d6 0xd7a10bc2dd042e 0x752228c43f08a2 0x13c43fd41d583ca))) (q (q (w 0x17242bd4c018ac6 0x63c48d4c03850e 0xdb41844c05894e 0x30261208254980f) (w 0x11941b48bc31035 0x1d74600875086d3 0x2ebe5d789269037 0x2f0e2fa87b50f9d)) (q (w 0xda2079c0f701e6 0x118c07b87af0fae 0x30060a9810c86d3 0x13c43aa83690bea) (w 0x3dc079875d1036 0x282a079c7db109e 0x2b2c237881b8c8a 0x172c41b85b50b0a)))))) (q (q (q (q (q (w 0xae43ed8777088e 0x282c143857a9417 0x15ee3ed88370b96 0x3002417c82f0be9) (w 0x15ec3c68a0b81ee 0x15ec3c6846317de 0x213c41b80f31806 0xda42fa40f38fb6)) (q (w 0x1fec39e874514ca 0x1d042b184f11806 0x20dc07b80f30e96 0x1e4a079c7db109e) (w 0x2c343b5835506e6 0x18f432188610bfa 0x1ce43ed8777047e 0x29921aac0f70f9e))) (q (q (w 0xd543c6857b9786 0x1dd239cc0f70eba 0x3dc5e1473d97ba 0x1d1627787428e83) (w 0x1dc43a08b0d0eca 0x15ec2b187db0e66 0xa3439c873d01ee 0x1d6c3ed884f01e6)) (q (w 0x1e343a08c008af7 0x3cc42780f706aa 0x27941d98bea86ab 0x1c0c22384e90942) (w 0x1640a6872f17fa 0x3dc087810d161a 0x11fc2b187db106e 0x3cc427882f0ed2)))) (q (q (q (w 0xd545f8857b0b92 0x161440d8aca8e73 0x1cbc15c84550b6a 0x1ccc2e484630fb6) (w 0x1cf43a08b0c8e7b 0x3cc3ed884f106e 0x3ce39c83550af6 0x282a39ecbd30ec9)) (q (w 0x3cc39e846317de 0xd542e487db109e 0x3ce3a487390af6 0xd7a1aac7d10e25) (w 0xd542b7457b9286 0x3cc39143558e4a 0x1ce617f835e81e7 0x85a326c2e30c99))) (q (q (w 0x238c37c473d82da 0x1f3c32286ff0c86 0x1d063a486f981ee 0x1cf615c85cb0e79) (w 0x1d2e2e384210d35 0xfa419182fb0d99 0x1e4e277834f06a2 0x151c1e6881d0011)) (q (w 0x1e4c1f483e7003a 0x1cf23c9c56309de 0x2c1c3e7473d889e 0x4b6096835e8fa3) (w 0x3162e985f10189 0x3121aac74106a9 0x3f43e840a38146 0xd543a5871d0e26))))) (q (q (q (q (w 0x3cc05a87db0e32 0x68446b40f38e82 0x17c64b5873686ab 0xd7a389c5cb042d) (w 0x1b423e8c36d0722 0xc2457446d18c52 0x2ed41b785431037 0x37408d84e90942)) (q (w 0x1fec22385c717e2 0x15642b1874b17ba 0x1fee1458ad08237 0xf92407c80f16ed) (w 0x10fe2ac843f0796 0x79e0f281e70585 0xdca161cb691651 0x1ae430e85eb13ea))) (q (q (w 0x8fc0bd8bc7149a 0xae458f46b9834e 0x12dc5eb482f8ab2 0x156415b827d0afa) (w 0x238e2a183e4906f 0x5f60be82eb0961 0x111c2ac8a5d1035 0x12c6121860485d7)) (q (w 0x125a40dc593105d 0x135c565482f8752 0x282e2a182ea89af 0x1394526c2d30941) (w 0x29341b04a658b6a 0x150c17583e506de 0x2936223855914ca 0x16d44bd854315d1)))) (q (q (q (w 0x156413080e71492 0x282a532c44704c3 0x111c2ac84e506de 0x156455486e086df) (w 0x2e6c5d046e1888e 0x89c16640c5818a 0x1f143e3887e9417 0x279c26340fd81fa)) (q (w 0x1f1623180fc898f 0x1f1e2ac88e30b69 0x1e8207ec46f01f9 0x14da43fc4551266) (w 0x58c43f48e380a6 0x3641f3487f81b2 0x1ec27c83509553 0xb42ec4acb85f2))) (q (q (w 0xeae1d58ada95d3 0x229a56dc2370595 0x5ac5bf48a789f2 0x2c365af8986960f) (w 0x151c29e84f31639 0x16e4435826c963b 0x7f62d681fc90d7 0x131225dc4bb04d9)) (q (w 0x1cda58fc195060a 0x8ba188c7690622 0xd6423e49d193a2 0x2ed424b854305d6) (w 0x111c2ac836f17ea 0xbac2e3879a85d7 0xbae188884f07e2 0xfe2188c84f0f35)))))))) (q (q (q (q (q (q (q (w 0x1cfc24643f981ee 0x1f143c6447d80b6 0xe9423e473f909e 0x21aa1d2c161045a) (w 0x150c2a587a106ea 0x39415f899d07ce 0x3cc23ec55908aa 0x2f8c43f486b85d6)) (q (w 0x1d240bd83a50e1a 0x169c2a1847d0f22 0x1e2c435873708c6 0x2ca407943a58ed2) (w 0x1f143f38755106e 0xbac39f8563074a 0x299408d80f2874b 0xfc42e38bdd0e96))) (q (q (w 0x213c3cd83a505d6 0xc7c27984e28237 0xf1c295886285d7 0x2e3a1d2c17b05ce) (w 0xf241ff473f80e6 0x1bd432b8aba8e97 0x1f9e4e282a50f8b 0x296a41bc53507fd)) (q (w 0x13bc26e486382da 0x21fe0d08b8090d7 0x1d4a4b3c1ab12cd 0x237c26e4a5b92ae) (w 0xba440c48df89be 0x4c40144a6582f2 0xd0c00482050402 0xffc54f850f0682)))) (q (q (q (w 0x16d42db852f0aae 0xee2055c0ab0266 0x1392098c35b06ba 0x10ec2c98131148e) (w 0x2b8a098c5590796 0x14d421187810156 0x1f6c1ad867d0a5e 0x2b1c3c040ab8b26)) (q (w 0x2ac2ab85b50266 0x126c24b87db0b26 0x155c28740ab8876 0xd060b583b88267) (w 0x125c1ad835d0156 0xd02055c43b0936 0x125c24d835b06ba 0x4c43ba43418876))) (q (q (w 0x125c0558341076a 0x1643b040ab8876 0xc641ff41318e0e 0x108e23a882e8683) (w 0x278a417c50b0b6d 0x2da63d68ac785ce 0x11d41a04b778cd2 0xf7c28088dc8683)) (q (w 0x237640387ad0b6e 0x1c0648087010e59 0x2d0a396c47513e1 0x5b44a149f180ae) (w 0x108e22784229287 0xd7a273c54709cd 0x258c1dc4b43871a 0xee62e589e50572))))) (q (q (q (q (w 0x258a545c54f1515 0xee458b4b7f8572 0xecc22785cb02de 0x11cc4f28b1706be) (w 0x113c2e5816f0936 0x127e23a849e8773 0x2aa3f5c52f0fd5 0x14bc41b40ab88e6)) (q (w 0x1cb4055857a906f 0xee62e5816f0772 0x172c055842306bd 0x15ee29c897e8847) (w 0x15ec3f588450b61 0x172c4a184228af7 0x16c600181028847 0x1004202841b08f1))) (q (q (w 0x444006810c8837 0x44404a848c8fd7 0x3dc58085f50d42 0x1fac5748110812b) (w 0x19142ff899504ee 0x11841ab83850d56 0x8a43118629012a 0xb2c16682a7053e)) (q (w 0x231204ac0f7078a 0x1fac0888385005a 0x1a9c4ca827708c2 0x19543da8b010bf2) (w 0xf1404a864f0ca6 0x5c404f409581ee 0x129c27484dc8453 0xaa40ba43858ac6)))) (q (q (q (w 0x6544af891a82eb 0x11862148356878b 0x1fc42b7882113b1 0x90c01686049043) (w 0x9cc13b87eb0222 0x19144ca85ff1042 0x2aea016c56f0dce 0x13a426148218ca2)) (q (w 0x22360ad888c908b 0x135a462c01d1191 0xcc39844d7847e 0xe942938a209193) (w 0x5ec5f388cc9287 0x25fe2748bae92bf 0x762574c44907c9 0x1f5c41a41d986ce))) (q (q (w 0x1efc44b48358c8a 0xc22580c56b0dba 0x113455a4b81951a 0x484590828e956b) (w 0x2e5e05d8b96971f 0x2ec5cdc3c307b9 0x250e06089429743 0xe62688039099d)) (q (w 0x270e2b989c30db9 0x1734401c2871005 0x5ec31c8942975f 0x2f405b86048c73) (w 0x126c16985b4816f 0x25fe2b1897e9287 0x4d4524897b0f8d 0x111c34d836f0942)))))) (q (q (q (q (q (w 0xdbe1d980a0826b 0x26ea175c56705d5 0x15941ff49bb8892 0x2ed621585a09493) (w 0x265413980510961 0x17e445f81110fd6 0x2e405f85de8963 0x22fe10f851e8fd7)) (q (w 0x2d1a5e1c4e309ba 0x8fc33d4b4780ba 0x2f4e2778692978f 0x2f4a574c55315d1) (w 0x11d454f4bd38ac6 0x2a7e2398a9e97af 0x2fbe277831b0dad 0x99454684b91405))) (q (q (w 0x1b8434d44b98aaa 0xdd450e85788d37 0xf9c3e6853d0a86 0xf6a370c55907d2) (w 0x1f3640387ad100a 0x20162a98b8112b5 0x7223a2c5630e89 0x10c424746198c32)) (q (w 0x128c47c4a1d8742 0x18541f548f9834e 0x2e060138bfe8c2b 0x29ce53c82f914e5) (w 0x2e025fac2a51111 0x25b606e801b12da 0xf2401380231405 0x10541c98738804f)))) (q (q (q (w 0x159c1e4804f080a 0x13741cb83fe8727 0x1744f94bfd8ace 0x11e023869293e7) (w 0x24be2b38325125d 0x2ffe0bd84a3078d 0x2b8a526c5cb1499 0x129c4224c0188e6)) (q (w 0x11041f448458aa2 0x2de606c8b789807 0x15841e680d307d1 0x2f862a78be09817) (w 0x29741f584950c1d 0xfa400e86cc8c1f 0x11245bc8a35024e 0x2baa366c0d902ce))) (q (q (w 0x241a380ad0c2a 0x12540908a35024e 0xf9a1a3c3e912b6 0x2bac51a8a33092a) (w 0x152c1e6800904be 0x2c44307425f868e 0x2a4a12fc25f12da 0x288c313434782aa)) (q (w 0x3fc20244959416 0xd641c88bee8c1f 0x25da30ac86b1786 0x10024a0c9411182) (w 0x279424b8117071a 0x1134044438d88ea 0x35408f408986b6 0x24f649e898092b7))))) (q (q (q (q (w 0x1ace37986b3158d 0x1bce08080ff0011 0x224b6c0d90cd9 0x26a449e40498092) (w 0x26043608645034e 0x25de1438a26927b 0x29d2483c7a9120d 0x11541f28a5d12f6)) (q (w 0x14b24c0c5c90792 0x4d2296c6450d7a 0x284209ac5c716b6 0x73c55346bd829e) (w 0x6ce49381470366 0x184a4d4c2871791 0xdd4462461380ae 0x63e0c784bf0986))) (q (q (w 0x21fa462c055067d 0x154c34a4a118486 0x1bfc29686fc9467 0x14cc2bf452d8b7e) (w 0x672549c5630216 0x118c5ba419d83ca 0x2ce12580b2958f 0x2a4201841d0a99)) (q (w 0x2b42a640a9814e 0xfa41f584170726 0x159c2ae83c90152 0x1442ec40a9894e) (w 0x157418440ad80aa 0xfae2358a3a8727 0x215220bc5670e95 0x57c04a441d88d6)))) (q (q (q (w 0x1d2e2b2874a812b 0x138a01bc037131d 0xc7c25384eb043e 0x147628e851f0ace) (w 0xcda345c2e50d15 0xe7424243898712 0x13b459b485588ce 0xca4538498f894e)) (q (w 0x37606e8b869477 0x22538c9d30611 0x2a0e5508a83014e 0xf92550c44506bd) (w 0x2a0c5974aeb8aa6 0x11a2541c3c914be 0x3540444469873a 0x2432044c167000a))) (q (q (w 0x43a486c4a709da 0x80c13647018e02 0x6462af8191097e 0x22101c91b0011) (w 0x239a101c203032a 0xc443c048e7879e 0x1d6c446870c9237 0x544089488d8e6e)) (q (w 0x1c643ed871a96b7 0x1cbc3ed873096eb 0x2e1e4b5875a96f3 0x12f62ae87390979) (w 0x2f263bb87db0f05 0x22c2456c8ad126d 0x16fc106838b081a 0x1b9c32b82c90b82))))))) (q (q (q (q (q (q (w 0x27141b586db0fae 0x1efc15288950b0e 0x5c424f49c58dba 0x2eac1b5858297df) (w 0x10342c388870b3e 0x1b9c32b85870b42 0x1b6c3eb86dd0f7e 0x116c4a9838b0ada)) (q (w 0x221e2ae8a548b07 0xa9c16481f10b3d 0x1a441b28b1494ab 0x19bc36e87bf03b2) (w 0x30120ecc56b0dca 0x1724545469189da 0x2c562b288b29517 0x23ba495c27d1255))) (q (q (w 0x155c46848ef82c6 0x2c7e2af8b1e91a3 0x21aa1e2c0e70789 0xf3c54f486b8ac6) (w 0x1a6e2e3869a953f 0x1e4a307c3d10c1d 0xc945fe47938aa6 0x31e11f80c69757)) (q (w 0x25fa0fec5a903f9 0x37c40245a9894e 0x1f3617387cc900b 0x1a924bfc5531301) (w 0xd8c59a46a5845a 0x250e2e5894286c7 0x25ba380c1070e01 0x30c532496f8aa2)))) (q (q (q (w 0x18562b186149303 0xaa444b81f51199 0x1b743df86e70bd6 0xa042aa883e94cb) (w 0x10342d0483f8aca 0x2b44c44b358b12 0x2b62338a2506ae 0x264a34cc3a10d31)) (q (w 0x15402885e11672 0xd1425040519312 0x17340b6844915d2 0x140038080868b) (w 0x13ac17e84c28103 0x2626080800885fb 0x159c25384eb1015 0x264e0688ac09017))) (q (q (w 0x43a140c28115a1 0x21fa05fc053017e 0x914121852514aa 0x127c5d884a0944b) (w 0x2b060b5849f928a 0x127e0b5844f093d 0x2ec61d684750931 0x2ac41ff83af0659)) (q (w 0x150c29c8359092e 0x9cc51282769563 0xe0c1c08812944b 0x2996532856e8707) (w 0x15f25e7c239179d 0x1d243a68bfd8506 0x1de43ed87848e9b 0x30361df8a20980b))))) (q (q (q (q (w 0x17ca607cb3d0011 0x1cc4ad4c118892 0x304e0d3892292b7 0x190402986bf018d) (w 0x5ec5a48275038a 0xdcc05e80c680a7 0x1afc2f4863d10c2 0x9f42be46bf8c82)) (q (w 0x305e1e5835e982b 0x306631887b51511 0x2f5440c4c1b86e6 0x2f562248a669033) (w 0x1b6c32286bb0f65 0x69c2b687b38dce 0xf2c21c8a46983b 0x14f427486928873))) (q (q (w 0xc5df4a478a8e 0x129c5e1869306b2 0x30861958692983f 0x28120bbc17711f1) (w 0x28d400448f9845a 0x20142a586ac9847 0x1e12356c745129e 0xf0c119480581fa)) (q (w 0x8ce1f083dd0782 0x139a1e0c10115c9 0x139e4088567063e 0x2d6a41dc5cf1075) (w 0x258c1af4ae58bfe 0x164c612c9e516b7 0x2d7c44b4c278b96 0x225e3df87ad0a0a)))) (q (q (q (w 0x26da521c4ef1485 0x2cf402449b782be 0x702024c125128e 0xf9a59ec29f0486) (w 0x1fac31343018602 0x56423587f68c4f 0xc8403b8b568fd7 0x8ac1678b9896af)) (q (w 0x173c21042cf854e 0x2c4057854c96bf 0x2c60288356815f 0x1b241ab850716c9) (w 0x19941bf83168a9b 0x42459c833b067e 0x1a6423480b0862f 0x10943f5437f88be))) (q (q (w 0xdfe0a9837e8ccb 0x134a364c6290a99 0xef429382750cc6 0x24b413b44d38a56) (w 0x1b9c32281a713ae 0x9240658a868cc7 0x12340f78b8c925b 0x272443689e715e2)) (q (w 0x1f5c35382cb1346 0x1b9c36d86e50cae 0x133a4e4c1590fe2 0xd9c3474387870e) (w 0x2a7c5eb835e899f 0xc0622283008d1f 0x28425b2c1011475 0x5941704a11848a)))))) (q (q (q (q (q (w 0x2d44112895f0536 0x13bc3c887370f2e 0xa242c08b4b179a 0x7c42818b70971b) (w 0x69c35c895f13d6 0x7c62c3823f16a2 0x217430a83f30f01 0x13bc49d87750a66)) (q (w 0x6f40f887970e8a 0x1e742e6878b0512 0x7c62548b8d0b92 0x22144a3804912d9) (w 0x7c439b84fb17f6 0x59414481070952 0x1fcc3ba41f18ed2 0x2bb405a80d901d2))) (q (q (w 0x69c47443f3910a 0x1e0411f83f30e6e 0x1e444a78a2b0f2e 0x1e2c3ce816503e2) (w 0xa245c685cd0b92 0x217c5b341f18ed2 0x15f417082dd0dd2 0xb8615a874885bb)) (q (w 0x24b400480d71469 0xa243a48a0905c2 0x172425b893487e7 0xfca25bca27056e) (w 0x7c60b2876903e2 0x1cda1f9c7db0f01 0x20fc51586e98066 0x9f445b87810fe7)))) (q (q (q (w 0x17345a582dc907f 0x155441f878b175e 0xad413e84b70f3a 0x1fca16ec7230e92) (w 0x3f43c044b787e2 0x12de13e84b70fe7 0x24942c0853d0689 0x1dd425b878b0b9a)) (q (w 0x9f43b4872305ba 0x1e4216ec1f10e92 0xd7c13a84390d7e 0x12844f281a7075e) (w 0x1dd451984490f2e 0xb7411f80f70cf2 0x1cdc2e681f10e46 0x1a4a1a2c769175e))) (q (q (w 0x1ec434a831f0a66 0x11cc57e443989de 0x1ec6396849b0942 0x1e04396883f9776) (w 0xd163b485cd068a 0x7141aa80570461 0x2d4435f829103ee 0x15e35c895f1692)) (q (w 0x5ec162823f034e 0x10e43cb41c58e6e 0x2a643c88803038a 0x1be43c041c58aca) (w 0x1dd20e2c723038a 0x10e63c082318fb6 0x5ec1b98b7b016d 0x6843cb8ad50f22))))) (q (q (q (q (w 0x8fc0ba81a7034a 0x3f43c08a170e6e 0x2de2e4879d1832 0xbb621789ab05d9) (w 0x1e2c3b480b70389 0xb740f88723068a 0x1ae607187dc816f 0x21d237cc6a3121d)) (q (w 0x5cc5e7870d02ba 0x1e0414c87750f46 0x57627d828701fa 0x304251803705d9) (w 0x1e443ba87971646 0x8fc51582991526 0x13343cb40378a26 0x1e041b48b5308ca))) (q (q (w 0x1ebc3da8813006e 0x16fa176c7d70d76 0xbb42318781006e 0x1ed435d87d710ca) (w 0x161c0ae86310c6e 0x13ec14385c90f3a 0xd143c581c5016e 0xb740f887690e46)) (q (w 0x14e0d38052806f 0x235a05bc0fd0edd 0x57611f81a70d7e 0x69c11f817b00ad) (w 0x71611f8aaa80af 0x217216eca151511 0x24e436842ed8a66 0x256429187f6868b)))) (q (q (q (w 0x12dc391446588c6 0x12dc0b6878a896f 0x12de0f88769006e 0x53414c88750ee9) (w 0x18c63f9828709f6 0x7c425b87410e45 0x28ac16c8a988c6f 0x8fc02946bf8aca)) (q (w 0x15fc16c869480a7 0x1594277885d0a66 0xb6402b879685b3 0x18dc3c086bf0f22) (w 0x12dc3a486310e6e 0x7c401b87690e46 0x16441094037858a 0x15e10785170356))) (q (q (w 0x84a16cca7d0f35 0x83c28b81ab139e 0x2ac3968b5a841f 0x12de01b82d88427) (w 0x162e150858b0dbd 0x164654488c10f49 0x1e6a318c84f0f01 0x18de3ce803713ee)) (q (w 0x191a33cc6790f01 0x8fc3eb820f11d6 0x1cdc1aa8646841f 0x2422c8b1d13ce) (w 0x1e5c5698811009e 0x9cc074895b041e 0x1f5c3918781047e 0x256c514811e841f)))))))))) (q (q (q (q (q (q (w 0x2b4c54a87968d7f 0x1afe59086bf0e6e 0x2d440f820f14b1 0x1e042cc8b910d7e) (w 0x191437186db109e 0x1c8c2b786e70bd6 0x83e39182c502ca 0x3fc4488b2d0011)) (q (w 0x83c31b46bf8202 0x12dc3b480370f36 0x18de18c883e841f 0x3a4557895b10e5) (w 0x1cdc0d3856d0f66 0x1e5c1868049050a 0x11cc21e84990686 0x126190831f02de))) (q (q (w 0xde41a1c9fb1569 0xee43ce86370092 0x126318878b02de 0xee43ce8a691565) (w 0x1c8c024884f0f02 0x1e6c25b820f0f16 0x20b2024c769006e 0xf04004420f888a)) (q (w 0x18c431bca090cbe 0x18c63a4827b02de 0x265a188c0370621 0x15bc37387ef0c8a) (w 0x10f41af840701d2 0x74439b46df884a 0x3a452782b5034e 0x101c1a587970a5e)))) (q (q (q (w 0xd7c1d4892f0682 0x1b7c171843d06f2 0x26ec3ba83d10492 0x2ce432e835683a3) (w 0x6b4238810d0a56 0x24443d2814f04e6 0x1f5c386858701e2 0x1b6c1da86450bfe)) (q (w 0x1e5c24c86e70dba 0x2bbc239856f0f3a 0x1ec41af85cb0816 0x26ec3ba81d114d6) (w 0xd0c3ce41d18e46 0xadc2e582128687 0xd0c06781d08427 0x9e436c41d18426))) (q (q (w 0xc3460e82b50e6e 0x2bbc60089650f2e 0x3c41a1840706be 0x84c0e880090206) (w 0x1c8c3a483110f02 0x1e6c3b480490c62 0x442f041d1806e 0x11b432e83571672)) (q (w 0x9cc3d2852b08e2 0x17fc40387d7132a 0x1b7436d85870c8a 0x26ec3ba856f0dce) (w 0x1c8c07882130f3a 0x1fcc01586310e92 0x1e6c3b4804903a2 0x246a008c16d006e))))) (q (q (q (q (w 0x9ec31b41d1806e 0xade2ba87228427 0x1e2c3b481d10426 0x1d2401b879b0022) (w 0x59415b40498092 0x4401b879b0f16 0x8541ee40498092 0x84e44b883883a3)) (q (w 0x96215bc55d07d9 0x1f5c2de41f583ea 0xd0e2c387e68623 0x211425f82ff0a21) (w 0xbfe27484a70aa2 0x11c51d43a9832e 0x147c46f43ed8652 0x12aa203c51103ca))) (q (q (w 0x1a0a21ec51f03ca 0xf82188c7d30622 0x282c56d45bd919e 0xb1423f8b5e8c63) (w 0x1b661e98a568c6f 0x2aa36fc5110955 0xc0c1af472d8b8e 0x3cc2e3877a8607)) (q (w 0x1e8e3ed877a81e7 0xf9a3d7c7e30911 0xecc25047b181ca 0x101408c82f68f67) (w 0x217418f854707fe 0x109446e42f78ac6 0x1f4e08985e70bee 0xaec14a80810131)))) (q (q (q (w 0xecc043844d0286 0x151c023409982d6 0xc9423a892f0802 0xaee176893a808f) (w 0x18a212fc0df04bd 0x18e43b142ed854e 0x2de43be8b750ede 0x1df62e788508c53)) (q (w 0x20323eec455165d 0xcc3a447e382b2 0x17a62f485ec8fcf 0xe961d285271031) (w 0x1c722f6c5471021 0x54441347ef82a2 0x30418887528fef 0x5ec1d2431191ea))) (q (q (w 0x216c52e43a585ce 0x20362e689a89007 0x2f4c10f803f154d 0x23b210fc4a7124e) (w 0xa02409c54f0b8e 0xd242dc42818aaa 0xa321a4c4250736 0x206659d83e701ce)) (q (w 0x2912413c28715a1 0x200c50c482d8aa6 0x1c8c3a38774907f 0x67c3eb8bb68e8f) (w 0x161c44a889b0dda 0x13c42b1874690bf 0x244498b4c8e8f 0x1e044ab874690cb)))))) (q (q (q (q (w 0x2b44299885e90e7 0xa9411f84f10ac6 0x153c3fd8b7490bf 0x1d1c1eb88730f3a) (w 0x3a45e385c290e7 0x22161ff840508b2 0x92e2ca824b14ad 0x94c12b80fb146d)) (q (w 0x8fc32285eb0f9e 0x3a40cf84089137 0x16c2204c7cf11ae 0x136c0ce48b7800a) (w 0x22c20cec93715e6 0x1bfc5d685bf0716 0x230c3da86450c9e 0x67426f819f11ae))) (q (q (w 0x217c2c384330856 0x13245e1879d054a 0x253c3a4823f0ac6 0x2eac278854f0a66) (w 0xa2c3fd85330a6a 0x1d1c27882810e46 0x6745e144db90e6 0x158c3a3ca93033b)) (q (w 0x136c3f0894f162a 0x14d45d581bd0ad2 0x13c439187fb0a66 0x3fc201485f90e6) (w 0x230c53184590012 0x161c26f819f02ce 0x253c2b18755033a 0x136c0de85690fc2)))) (q (q (q (w 0x14cc29a8bab166e 0x13c458a8749047e 0x1fec2a7885f0f3a 0x4820cec8730e46) (w 0x5944498a630de6 0x1fec2998b37033a 0x21cc26d87e10e46 0x6762b481bd09e2)) (q (w 0x2dec07c80c310fd 0x235c139837302ea 0x5ec11f86450bd6 0x183c4c4840489b7) (w 0x136c3388339061a 0xe6c1d9870d00b6 0xd7c2268089162e 0x17342b182e7128a))) (q (q (w 0x24bc495874902de 0x4414489290a6a 0x1cdc144894f0f22 0x46391819d0f16) (w 0xce600889570ef5 0x19e43a485551829 0xce42e680110ac6 0x154c1448b6e8023)) (w 0xce63ba87230f16 0xce2307ca7716e5 0x8c5630022 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3099287203109908037636),(8,9187518986332540764184),(15,98967322140813),(18,604184865318429938479321612437),(19,1121514519010779269),(22,4464404824004894072854),(24,53330676514869),(25,8412530502476195242009),(27,16711688264),(28,886463599641378489965073776712),(35,74357498236005118887190696),(36,1581128),(39,1040453574142902404),(40,15090697706924220350489),(41,3800484171886341857302),(43,15681344921750932439087),(49,8560257638483815964807),(53,6789217058628868120709),(55,1044947826981871749),(64,900812294652584073),(68,123708816695429),(70,4612235513113841639501),(74,4612122915424360931345),(75,554659404659050867546205044872),(76,37388959454360224471923606444741656721),(81,3099161103420054618116),(84,69823915677937124003438724),(85,1153060607929049303),(86,46524947481439421195116757617077329938),(87,619044377583625476291826188443),(88,693273625967052098187840192537),(89,7748474768760792842387),(91,14363033684),(95,10330559509787341668357),(98,3300679083394717191427630425040271639220207622),(99,108209781791927237704228868),(103,12147925126),(110,990909026278645893),(112,9335065917328211648672),(121,636377653938295084474554318944),(126,87),(130,14362534021),(133,9187550532977523703905),(141,9335079439123485098071),(150,9224371956932157210771),(152,7822320286348798533641),(153,1139545411805610156),(154,76473745596118427185619144),(158,8228238769199743402124),(163,1071983720276877513),(174,463926290513469465),(186,11363757328498919055401),(187,3984960646211441106985),(190,13134536697924534214661),(194,732948758531360015135107252228),(199,623995532835148849701878833285),(200,70126147164347284642439316),(204,1265562078530912276),(206,136904701190168),(212,13208332681418425835527),(215,30829748429675369062522886),(217,5050894465311410011925446670098601),(221,126455716831366),(223,15975173134797156794409),(224,292766964483620886),(226,549495785696698409),(230,101716705206406),(232,6896328775944088573362408406745108),(234,4706083583113257596556229586518148),(236,563016479042773062),(240,8117490733720645304465),(241,220455974060076),(243,1564845),(248,136902150922312),(250,11363685274753373151252),(253,5192923329947298464133601450786961),(254,636377653311096785366848798888),(255,1441187618443624493),(257,70126147164364877029589126),(263,1013427027905683604),(265,8458074320261560824329414818349102),(266,37782363340203724858834988),(267,633901773675207332047424520352),(268,19647295310230786880356356),(271,616566381442171058615678976168),(276,68009752068149049088393352),(280,1736791),(281,102762089251001896586608646),(282,1040457422299799716),(283,1819489987679658030),(285,1153060609606852813),(293,76473745609631424755228819),(301,1445681871416770596),(303,5213183453305881551281800925741209),(304,42540427879315699914552581945036284053),(306,846777897163456660),(311,76472859994754359898669204),(320,136904701288617),(328,170428396429350),(330,8117549265121833009292),(332,1121523864994226360),(342,968391031363379333),(344,12685058222),(347,8449599695888791928980),(349,9187518998432269664424),(350,9445872477612233072813),(353,1139547609218162841),(355,455616642962588512647180361801),(359,37783433323410446352719904),(363,9482513769128321556613),(364,16643432473),(365,7121298999747529801873),(366,68725986730009),(368,12953559092),(373,8523413693780588830886),(374,15089999637986056552494),(376,11363649242107861958661),(379,41376927459829559660418733687012794512),(382,73752998423703006441930885),(383,76171514154727767662756004),(384,1013427027905249413),(385,1031444175261311109),(387,42041541452770861791971978035911262340),(392,529896369865665727575628357657),(395,54500416845912502383722443525431926790),(407,70126184003803232857030790),(410,140754468692149),(416,9076811512392852299977),(417,563009331411722265),(418,33551012259561783586832428),(419,175926222856209),(420,344407298648340420031793389435770876174417),(425,1567320846489067599),(426,170427859460137),(427,224306412503116),(432,1153060606586691772),(433,4575211414528975315022),(436,15238055566997742870553),(439,68009641311114617072746632),(441,11363649242107862130708),(444,981902929958609095),(445,15906668685),(447,12987768889119206875161),(449,210015110176847),(450,1121527164602982598),(451,13208364209366475989071),(452,12101564055897871294532),(454,77379554481079565893968025),(457,9039863975001919627396),(466,3726625148993387438100),(468,5111783784083700717107889122377860),(469,8560329695528098078856),(475,136901614051380),(476,1139534415212847257),(477,563006584780038169),(480,7933005276386017091719),(482,8560320691626237665413),(483,30528992813381748808515604),(490,1139547610023649464),(499,120960574849172),(501,66526963794000),(502,609136625549358437523694878855),(503,1130537661654278292),(505,1753173),(507,26297162171447533185081369),(508,53332152991769),(509,391858252256026646),(512,122060220711062),(515,5111776358256964495802710089105576),(516,93700311349837536414974005),(520,15237452008780970213426),(523,1040453574143418566),(525,9076807008792956420246),(526,563003285909930016),(527,76472970819332340091977876),(528,140754200355045),(529,1139534415212912833),(538,210015110160455),(540,1753300),(542,4949499749964969673176426942464168),(543,139102919499972),(552,139103053717710),(555,38552297678945742248931568111037063304),(557,8389599342),(559,1585320401255964704),(560,15053106167432971141196),(562,436899747228549142),(564,1585320400450560032),(571,15034212566),(573,1071984270166769830),(574,139103523479733),(581,106389051217826614702506001),(586,6490611262250948313148962162155552),(590,9445872500154973159584),(591,1153060607929016465),(594,224307217989731),(597,604186074354943536044875022504),(600,127242135946264256494903318),(603,106107704352793),(604,5050896935750621350584222043512980),(605,604186376475573839181181763732),(606,71335183677961896652873934),(608,1062977070777794724),(611,945879885233277262964088520710),(615,1711436586065436741),(617,886458768956150412175601197094),(618,1400679964164538406),(619,391846156487041044),(620,292760366608547862),(621,15975443373316934901801),(624,1026937826452086931),(626,77380587633871626778149073),(627,8781690628810659381398),(644,121332028120386467543837097988),(652,1648378493358686257),(654,1076486219453022409),(662,67077592113190),(667,10330415389651463372805),(678,1010273924621870119213886701612),(698,8120967193),(701,77380587570808036982833302),(704,140754200363192),(705,563016480720429116),(709,563016480049291317),(711,25692072013785570260287513),(712,68725785403417),(721,309521885785499986357414895657),(723,139102516822169),(724,1121523316177617062),(728,83573018345605),(729,8264952076524132671509),(731,1153060608667254972),(733,1387155418501259289),(734,1481734860644581396),(738,1040453574143320214),(745,213856219611140),(746,188572754436118),(747,33551454981403057256972292),(748,218254266122244),(749,15385147558010427047996),(750,213858904293420),(751,222652312633348),(752,224851335888900),(753,8560221605838304977032),(754,15385147558008749203476),(755,27808430103891370167140360),(756,15680187355355293204488),(757,3547445),(758,1040456322922389654),(759,1040453574143418569),(760,92368640942129),(761,1098999269653364917),(764,3449113),(766,3514649),(767,3547417),(769,3350811),(770,2140029502323630850052),(772,3547423),(774,3219749),(775,11437940698535773282354),(776,30829305680793252013326340),(777,3800245474508820127761),(778,616564265785079732419792806086),(779,3481929),(780,14508622630536774728990728),(781,25300811814),(782,3547433),(783,216057927548972),(784,27203967239144242988359686),(785,217707194990636),(786,216060075294796),(787,25691813696313194063241222),(788,564565343267803087562349396021),(789,4575224926977527496773),(791,1480737233094692327419541605974025),(792,14906410399175761272864),(793,117661972824128),(794,4612100396326712680473),(795,9298280536465791000641),(796,3726625148993387438105),(797,16712114300),(799,9335174024611331743897),(802,3547447),(803,4575080794195117850661),(804,56631157473327),(805,3350845),(806,15385471822129722204201),(811,3547457),(812,9261364533069014925476),(813,544988887400448032),(814,15385147574503101579341),(815,7932928713543084351635),(817,1697979119738609705),(818,121504222945345),(819,6308716582),(821,3449161),(822,70126110207819738898301060),(823,3514697),(825,222657145061452),(826,3318109),(827,217709342736460),(829,25703104534),(830,77380587633871626778149068),(831,3320778767723590647824),(834,4990062092083231716573771790172182),(835,307028777038107060260615602217),(837,12544222866021097775177),(839,9076811512392852275335),(840,1040457422299537541),(841,74357498236005667501834374),(842,1153058410180960457),(843,6789163015433339715719),(844,12986944723789791436832),(845,1139547610023633044),(847,66524480446484),(850,292756517445353489),(851,3514721),(852,66524816048160),(854,616563962889343858983386161284),(856,1878069770868924493),(857,14056905429558061867081),(858,3481957),(859,1265570875697807428),(860,1098995421161267333),(861,3383655),(862,24181209923185865121734664),(863,9002979499001624338583),(865,4021840609816753848364),(866,1044949476249747589),(868,7707625164623737894349496530616364),(869,1765472083670319150),(870,1099002018432221337),(872,4095636594410358423596),(873,20804157465),(874,1860053722890649650),(875,70126110207823587592184006),(876,75567051244920453478105235),(879,5111771404985539376768787257065640),(880,9445872513348978516116),(884,8412530541509596594201),(885,564567155771016743521914978452),(887,963862685744357416),(888,2531609),(889,118207768879236),(891,7674638252319962153096),(892,228704928890905),(896,84632186827337429963423764),(904,833265441161150488),(905,626471412655424642681423724704),(915,9297843613625530097688),(916,1531305793096949828),(918,1139547610023682263),(924,1031444175731146949),(926,1139544861244399800),(927,7859218300090709098629),(928,12080308249),(929,1121531562716471480),(930,1121523315104096440),(931,338962115920216121035060859309780517593185),(933,1121518367436087494),(934,9445854497296704569396),(958,76171514123194873689931960),(969,75264155657681749908463764),(976,1139548160517644476),(977,123159664394325),(978,25636610142),(979,1540282755446382614),(980,25636356179),(981,110511187443849),(982,3416421),(983,495449291633688608),(984,120960574849205),(985,9445746396615486472337),(986,3383607),(987,2547993),(988,238708374114582548),(989,382835107532316694),(990,25636610145),(991,3416445),(992,563003285909766176),(993,210027525423126),(994,209461327659033),(995,9445872497405590012092),(996,117107988676740),(997,1040453574143418518),(998,15385039471619370197028),(999,20804182038),(1000,131406270963909),(1001,42540427780243015090040092231427325960),(1002,563000535318757408),(1003,3383679),(1004,51682885648406),(1005,712789),(1006,1139547609352544404),(1007,3800322039550977507336),(1009,53331683188784),(1010,4612122918173140287513),(1011,8412152194057900466201),(1012,1157562001754161216),(1013,67076719607873),(1014,9003024534998502449353),(1015,1008889885857685537),(1016,66524815949856),(1017,214),(1018,60479649620016),(1019,3468280652822080593940),(1020,495449291633590304),(1022,549490835948273696),(1023,1391681012522254396),(1024,2548021),(1025,1098995421161308293),(1026,16913186940),(1027,3416405),(1028,73753182891143743537709225),(1029,1040457422434017446),(1030,1121523315909337257),(1031,30527775292244086959243305),(1032,1040449725517078678),(1033,1139547610493542625),(1034,1139547611433017528),(1035,40546159957512829663820024801894563925),(1036,544758000001935728682904912005),(1037,1153060607526346945),(1038,9076843046387410083975),(1039,66524010545172),(1040,228702781145113),(1041,25636610158),(1042,8302003219252859027591),(1043,1121530463137570985),(1044,495447640419729440),(1045,2629943),(1046,1121517267924459716),(1047,9445872502353862172860),(1048,169328347742228),(1049,9335178535356911689821),(1050,238071984275478),(1051,134705074331846),(1052,3320765255823988736044),(1053,76171514123194872280555673),(1054,139100570427539),(1055,73752887671172174389510292),(1056,968384434159108228),(1057,9445872513898734166197),(1058,1121523316177797284),(1059,3800322039550977507350),(1060,1139531666433941652),(1061,139105066926284),(1062,7221379674953011468425913254453316),(1063,991319),(1064,1153058408234655928),(1065,23690453086),(1066,1585320401323024457),(1067,139102516822164),(1068,121510666346702),(1069,14832804046),(1070,9187519004480523280552),(1072,3416373),(1073,1121520017173348545),(1074,7932928701997742342276),(1075,9187541525778134745284),(1076,88520954478656),(1077,9187550532427432140998),(1078,25636380763),(1079,25636356147),(1080,9335052421375286984858),(1082,46732801212441),(1083,1531270607113969684),(1084,1139548161390158005),(1085,7674750867053080666247),(1086,14094357434434529312862),(1087,2140020493476518051844),(1088,106115020038280),(1089,423374103127572512),(1090,9076766473646993424437),(1091,75566940564456010818404530),(1092,2398346974700297814048),(1093,2398346974700297781268),(1094,11806780990671209070617),(1095,117111747322004),(1096,117108257235078),(1097,10268876934),(1098,208915598639164),(1099,1878069770869030957),(1100,138555311251631),(1101,130869356212539254710239250),(1102,77380587498732848476881044),(1103,9187523510829668032647),(1104,53332018634777),(1105,828750302635163781),(1106,76171514222290009148883128),(1107,8449626716386238996644),(1108,1711498158918287452),(1109,1032498819066746063026261762116),(1110,1135045110847455431),(1111,32644723813294625893433412),(1112,4095636601008770613294),(1113,1121531562716209305),(1114,3449175),(1115,10201784453),(1116,175928370536496),(1117,29319919473868721810046984),(1118,1121531562715979828),(1119,16040706215),(1120,3137847),(1122,12101424440460393521157),(1123,76171329691790631067287748),(1124,68916667739741308687400985),(1125,16040730798),(1126,169328817643556),(1128,9335097462319832735945),(1129,73753035317191154129739940),(1130,109957673000977),(1131,20804182054),(1132,193520556703769),(1133,107598198429891477224464425),(1135,74357719601440902301991080),(1136,27918311521),(1137,10330415394599735599109),(1138,1261030437799796743),(1139,76473634987712128990503090),(1141,25636380731),(1142,1153058410180968679),(1143,990895282383364229),(1144,8412616123095850721344),(1145,1153058410315186405),(1146,4612122914324849532953),(1147,4612235516959917572128),(1148,2398261398059832451080),(1149,8560226109437798293637),(1150,1098996520874180756),(1151,12101501001654058819601),(1152,756683907134595081),(1153,12101424440460527869977),(1154,1441205211434975257),(1155,115464960014082454265176137),(1156,16712114228),(1157,136901614182452),(1158,1139537714687090857),(1159,193520556802073),(1160,20804059161),(1161,292756517445337105),(1162,88516390723609),(1163,20892868616200),(1164,14295916630),(1165,2031830),(1166,76171514213276213294399680),(1167,10330505466592283009046),(1168,4612122915425703338009),(1169,35736678244360),(1171,1121523316177813670),(1172,9187577550725923217592),(1173,1121520016703365301),(1175,1040455223410835663),(1176,1108009218089869510),(1177,8744783632612264771732),(1179,16040648878),(1180,4095641104608263618604),(1181,1121530463137636536),(1182,60480052568105),(1183,73751264213560904599675013),(1184,8389320742),(1185,626473226745152873369351758009),(1186,1153045214363574432),(1187,905324690909896837),(1188,828750302635278469),(1189,117107921231941),(1190,1121531562514907305),(1191,136904701681848),(1192,1139511872942538905),(1193,8389599326),(1194,846777897163235461),(1195,8389320789),(1197,905311496300576901),(1198,1022420481855627428),(1200,968391031027835033),(1201,9445872500153832145056),(1203,549499634591768623),(1204,8560329696077853819015),(1205,79169199677481),(1207,42041886295825899222089921275677278376),(1208,77380587570812985120686244),(1209,851279296895164548),(1210,1153058409375523029),(1211,1139547611432755369),(1212,126033652911562739270451205),(1213,1067478469435760772),(1214,218254736023556),(1215,76473745596112929493156033),(1216,25692699261630871540932613),(1217,210027525423129),(1218,1117009262330675225),(1219,4575067281746565644332),(1220,968358042658816132),(1221,108211847827261846859669536),(1222,170431214927919),(1223,1040457422433755271),(1224,53332421550112),(1225,134155184283795),(1226,20803952659),(1228,414377897109954580),(1229,9445872497403442348204),(1230,139102516822197),(1231,6287802010311379885769544899379204),(1232,4575211414528975290444),(1233,25636487265),(1234,27716730902),(1235,990909030104211589),(1238,7674750854956036792453),(1239,1724930336477102102),(1240,53332152950832),(1241,23690199062),(1242,3579091739247529689110),(1243,106390084249001693230407705),(1244,66498779337645890406187156),(1245,123709488275637),(1246,1711436584052072507),(1247,139102516609205),(1248,25636487227),(1249,68727597793372),(1250,1697925785841049653),(1251,210014908588079),(1252,1697923586482487361),(1253,4612149942519683522601),(1254,4575283473772683313201),(1255,210027525054511),(1256,2140043014223769698320),(1257,15034212557),(1258,20804231206),(1259,207264854622249),(1260,170427591024662),(1261,10330559509787811454981),(1262,123709890928846),(1263,2302073),(1264,119859250946199),(1265,1603340847884836932),(1266,1153045214430617760),(1267,25636356155),(1268,122060220710935),(1270,14094897806459651350560),(1271,1441220604597854240),(1272,1261030437330010129),(1273,10920936402532599889945),(1274,1333088032240345093),(1275,8389599329),(1276,14094897793815267631136),(1277,14966300793),(1278,1108007568553697430),(1279,4021840617514677665836),(1280,1819489987478298665),(1281,1121513419298078868),(1282,2398292924906894262280),(1283,1387164214124421140),(1285,1441187618040913952),(1286,16980287635),(1287,20805214233),(1288,229707773003489284),(1289,563003286044246048),(1291,68725986607129),(1292,73752887671172173986431108),(1293,544991083806138388),(1294,12987070831176427577376),(1295,1603411766250586180),(1296,12544240880419607224340),(1297,222657614962764),(1298,940931155360002490647533764612),(1299,1139547611432755384),(1301,1121522215726686392),(1302,9187514494832574906515),(1303,828746454007996425),(1304,7932928701997742432391),(1305,1153058409308397769),(1306,828750302635262087),(1308,604183654732200676539210301572),(1309,1040449725516660871),(1310,1108003720128938134),(1311,1121527164602982497),(1312,9335174015816044126392),(1313,9187518998432739565764),(1315,75264155698213046371811462),(1316,1121518367436062918),(1317,12544240884268099248148),(1318,76472970819349934425776313),(1320,210014841978902),(1321,8120606742),(1322,14020966716627682336813),(1323,9224493560170953719986),(1324,169328817643540),(1325,963875881762857024),(1326,1098999269653364869),(1327,1121517267790217349),(1328,563003281882955798),(1329,828755250907390085),(1330,68727597342765),(1331,120960574890117),(1334,8781695141208057897161),(1335,1121502420356219028),(1336,8412724226537056411780),(1337,574473397090807682966138028164),(1338,1153060608667197633),(1340,1031441426750709908),(1341,8560329699926145007752),(1342,8120606745),(1343,14020088513049064382509),(1344,1108003719927685270),(1345,1121518367771648213),(1346,436900847075991577),(1347,9187347846801680384148),(1348,20804182041),(1349,1139547609352380569),(1350,1098995421161300116),(1351,237502900961340),(1352,563000535318700064),(1353,9187550532977523359841),(1354,170431214952489),(1355,9187518998432538239112),(1356,1153058410315161801),(1357,175926222913561),(1358,29058572313),(1359,1108009218089869447),(1360,1013431426824708302),(1361,74357498236005669179801735),(1362,1108003719927357575),(1364,120960574849177),(1366,139102651064473),(1368,633901168695811224612172914893),(1371,8449622213886123122823),(1372,8302025731202339782804),(1373,175926223011865),(1374,1031445275242733716),(1375,1153045214430625945),(1376,1153045214430683281),(1377,1040449725718405270),(1378,1031441426146336915),(1379,68725987008537),(1380,9187523500931043066009),(1381,8449568166842304110745),(1382,138554371571901),(1383,1108007568822427783),(1384,1121530463137497257),(1385,1040449724912705683),(1386,9187519006129790722216),(1387,1121517267924459673),(1388,29058572310),(1390,64987400661665223802036359),(1391,990910129817165977),(1392,1031445275377049801),(1393,1108007568822427798),(1394,1950094374457212936),(1395,123160269398222),(1396,1121520016569286852),(1397,1121517267790217412),(1399,1040455223679312073),(1400,1585320401457225760),(1401,16040706225),(1402,1603338098971279396),(1403,1153058408234418357),(1404,1842018980395655174),(1405,15385147560759206117436),(1407,123709689569481),(1408,68727597793340),(1409,1139532205316579349),(1410,1585320401457192977),(1411,1013431976714641553),(1412,841836706956646873289265365012),(1413,13134536697925339783204),(1414,881450788398282498424401461294),(1415,66527366127657),(1416,9002961468658854166676),(1417,1031442526463664276),(1418,1121523864993964185),(1420,611612505554079163135789801636),(1421,1837521980522930254),(1422,1040447525889581191),(1423,8707894651364685815941),(1425,15435948111),(1426,1067474069577007252),(1427,238051180060713),(1428,1139547611432755353),(1429,8120606758),(1431,1121517267924459668),(1432,140754468642997),(1433,67103316016415098771914884),(1434,1711436584253612092),(1437,990909029500002437),(1438,562985691508899862),(1439,170431214854169),(1440,115457028008711298061123628),(1441,119860794851527),(1442,1333122117772058632),(1443,84627943648308485461057558),(1444,163284389371945),(1447,170431214854166),(1450,95668787273879),(1451,7933005284631884513425),(1452,8120942630),(1454,102762089250996398223433765),(1455,9298280536465792041152),(1456,1842007985816510510),(1457,3579096234046903074820),(1458,1040449725516685447),(1459,1112492474403037348),(1460,15385071002865149583433),(1461,60479649800217),(1462,68725986828341),(1465,959372835851280534),(1467,12138444045892268499017),(1468,117661972627496),(1469,1387177408666705956),(1470,11474338740140002156585),(1471,9445872500153832186016),(1472,120960574595205),(1473,1711436585125765173),(1474,8120885301),(1475,105562780344361),(1476,139104060448961),(1477,1612356293946564646),(1479,614079015092344711674588217492),(1480,20804984885),(1481,1441205211434917905),(1482,9335115478367811158180),(1483,1787975784867209222),(1484,14020088513049668362285),(1485,1531274456545263635),(1486,8412706195644597207193),(1487,98966247743509),(1488,1531274456545533971),(1489,1783494178157273166),(1490,1639370194458083389),(1491,828750302634237973),(1492,5132068673496403010081378203238545),(1493,8560329705974398599375),(1494,14094753691269427855407),(1496,8302025743298712567953),(1497,77379554481081215631360206),(1498,14020088513048997437500),(1500,5111771404985539376767139130613924),(1501,15101305038),(1502,210014908571687),(1503,5111771404985539376773186914418820),(1504,139103322218702),(1505,9076843046387410649286),(1506,1112516666678870180),(1508,136353804877944),(1509,46733606690841),(1512,3800484189479333339156),(1513,75264155684696749931561094),(1514,123709353959557),(1516,9187523510829667180641),(1517,8560320698774204096645),(1518,1139547610023633080),(1519,9076843046387410387110),(1520,139104663568484),(1521,103910358917173),(1522,463926292661051433),(1523,169881459138601),(1524,810742502202318983),(1525,77380587606841232383918284),(1526,42041541452770861791971978035911262355),(1527,9445746393866841890961),(1528,1139547610426384585),(1529,74357719601440902302277839),(1530,4611978781543580860448),(1531,11363433067675876753413),(1532,9187519006128850985095),(1534,9445854497302811943065),(1535,31133566403653505653219348),(1536,1108009218089869462),(1537,1098998719897550996),(1538,138552828133500),(1539,1026935627428962436),(1540,1387141674538803220),(1541,120960574726291),(1542,12544240881519320178708),(1543,6789122479187261702276),(1544,1099002018432434357),(1545,463906498498732040),(1547,117112150016204),(1548,20737073177),(1549,3726481021160122425364),(1551,41875671944172213699624638995689423016),(1552,4990047236500344315688311944708230),(1553,6789122479188067106948),(1554,77380587521268441283002528),(1555,76473819369581172886044832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2670142,get4 s2670142 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2670142 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c8a19cc7a30ee1 0x158c008879d1652 0x1084130828c8023 0x2fc4223869b17ba) (w 0x24dc10f42618b8e 0x13a4253856311be 0x9cc50882768cf3 0x1e8e2aa8bfc8d37)) (q (w 0x8fc0df47e18e92 0x89c4078506837f 0x19cc45886c703ba 0x16fc206836b0716) (w 0xce2206c59f0f4a 0x139424b45078e86 0xc942a1835f0896 0x126a272c4010806))) (q (q (w 0x45e2728117089e 0x126e14d816712c5 0x128440783b312d5 0x2faa24dc44b0936) (w 0x11d408b44e593ca 0xd7c3ba87db0f02 0x126c272843b088e 0x1cdc0b38791047e)) (q (w 0x1d3421088150a9e 0x45e2cc85630b8e 0x1bd437f840d1129 0xa9411f8587037e) (w 0x1e2c08b879d0992 0x67439b819d0e46 0x1e9c5d38c0c881b 0x1ac51880088937)))) (q (q (q (w 0x1e0432f83470e1a 0x195c40388b50936 0x1e9437f86fb0dfa 0x13a24dc4590926) (w 0x20ac1a344e59312 0x3a411e870d04e6 0x13944a4893f00d6 0x126c0b383f30cbe)) (q (w 0x1cdc3c887690eea 0x1e8c4a7893b04be 0x1d242aa82831166 0x45c3ce8563081a) (w 0x1d6c0ce87230f16 0x2ab43a940118022 0x3345b28008822f 0x97e1e48b2f14be))) (q (q (w 0x29ea206c0fd0ea5 0x13bc15d82f700ee 0x126e008847f033a 0x139627280ff009d) (w 0x2a5c2a381190809 0x4662b1885d063e 0x17ac1b980b514dd 0x8fc322827301d2)) (q (w 0x97c3978b9d0e92 0x253c0ce8425085e 0x443de86ff0512 0x1ab416b896086e7) (w 0x183a16bc28910a2 0x67416b8749047e 0x1ef437f86450512 0x21343a442d78022))))) (q (q (q (q (w 0xb5c3ba82e709b6 0x168401b87370536 0x201c3d687bf06e6 0x6743de86ff0df6) (w 0x1e442c380110512 0x308a16bc289129e 0x35c15a865f12aa 0x1e721b9c1651102)) (q (w 0x1d6c3f98a8b05ae 0x2a1c2a584b885af 0x1c8a15ac2b501ca 0x7941d442d785ae) (w 0x136e1e58c028753 0x25a2307c8d31089 0x5ec5fa465f903a 0x35c3a446ad847e))) (q (q (w 0x4423f883a81af 0x1fcc2cc82d7058a 0x1cbe41d87488dfb 0x18da2f6c5ed10b9) (w 0x18de00882d70b32 0x10bc455829b15f5 0x1ab437e87488e9b 0x1c8c39b86370f22)) (q (w 0xb5c008819d02b2 0x1ab64e983fe8c6f 0x1fd411286f712d5 0x13a44938693007e) (w 0xe4439b8791094e 0x158c2898399072a 0x1c8c00882d7033a 0xe6451f87908733)))) (q (q (q (w 0x2e4c38343998022 0x158c459843c8d27 0x10f627484a70aa2 0x11fc0ce85cf0a16) (w 0x4451f82d7058a 0x1e441af87230842 0x25bc46343998732 0x1bde2a8835b05f2)) (q (w 0x2bc23f847710e1 0xd7421e85ab0b26 0x1bdc60285510d2a 0xe6425384e91166) (w 0x67439186370ac6 0x11de0088791147e 0xbf4011801f0281 0x16ac23b83d30012))) (q (q (w 0x164c21e81fd015e 0x22cc19186f7180a 0x6742b18695043e 0xe641ae87230c6e) (w 0x28fc27484a70aa2 0x295a00fc0110f22 0x147c1e581e9049a 0xd6c1ae8593060e)) (q (w 0x22cc40284e9094e 0x4451f87230c6e 0x7c6108003000e 0xd743c884a709d2) (w 0x7e2b1819d0732 0x7a412f8bed0499 0x10f4473851f0b56 0xe641ad835d0ac6)))))) (q (q (q (q (q (w 0x4451f84a70aa2 0x13a458a819d15aa 0x1e44391801f0842 0x11fc3c884210b9e) (w 0x7e16b82c50022 0x1baa011c6370f39 0x1362057c283057e 0xa740d280fb1402)) (q (w 0x5ec1d28889172e 0x58c0578749047e 0x19cc33b870d084a 0x11a422f8b050912) (w 0x56439b84a90d32 0x3e44c0887e815f 0x1ea41388521161a 0x17044f3886f134a))) (q (q (w 0xb3416581ef044e 0x195c32287ad0fae 0x2bc35586a30d42 0x5640ce87370c6e) (w 0x11ac008801f05ae 0x8c00887690eea 0x2242057c023155a 0x35a0a0c3c916ca)) (q (w 0x1da40a08775074a 0x2d400f819d0e6e 0x50621c80af815e 0x2bc0a0811b0f01) (w 0x7c254819d0046 0x11f414640af8e46 0x12a40ce82d7058a 0x158c2778743003e)))) (q (q (q (w 0xec41a84141815e 0x150c0b18ba883fb 0x169c06c896b0536 0x1cdc4d8803108aa) (w 0x154c254819d0022 0x504459874905ae 0x7c2b180af09de 0x1e0435f85ec84bf)) (q (w 0x154c0ce814104be 0x11fc51985cf015e 0x2bc16b82c50022 0x94c40087ce8283) (w 0x2ea408f829b01d2 0x164c11f816300ee 0xbdc21c425f8886 0xa340a0801108fe))) (q (q (w 0xb140ce85630afe 0x13bc2a7824f05ae 0xd7a008c023015e 0x12a412f84390232) (w 0x1dc1d5801f0282 0x153c2bf828d0022 0x2bc27785630046 0x93c16b82c5033a)) (q (w 0x1dc08a845684bf 0xffc221813c8507 0x151c336835f0042 0x217418f81190936) (w 0xa0c12f817b16f2 0x50400f84a902c6 0xa3400880770756 0x158c011854f0afe))))) (q (q (q (q (w 0x93c16b82c5033a 0x1c8a008c0af09de 0x8c00887490c7e 0xcc3c54011815e) (w 0x155434a85c70022 0x7e1408ad507e2 0x26cc24483490919 0x7c399872b02be)) (q (w 0x15fc13e8011057e 0x13bc2aa86950b8e 0x17b4074854115aa 0x21742a383ff08b2) (w 0x7e2b1831f0502 0x242c982490db1 0x23445fc851b06be 0x129c51f8bdb0cf2))) (q (q (w 0x7c19c84ef0502 0x8e2aa86950b8e 0xce401182310065 0x442e3801f16f2) (w 0x7e2aa86950502 0x8e277821f0709 0x1dd2057caff0d89 0x7c3c08c0512ae)) (q (w 0x8c36b41198e92 0x2fc512402389de 0x50605f869a827b 0x2bcc28f82230139) (w 0x73410e809c82f7 0x1f40bd847b16aa 0xd3c0118377007a 0x124424980af1486)))) (q (q (q (w 0xffc2e78aef008e 0x217418f85ed0a8e 0x44083801f0232 0x15fc13e86950502) (w 0x1d242b1855509de 0x8e2f884d8803f 0x1d2400f85551821 0x1e4c073800880fb)) (q (w 0x151c27785630cbe 0xc6c1af40af879a 0x197c0578bd3088a 0x1f42a383cb15fe) (w 0x13bc3a482810ac6 0x173c34a407d803e 0x1554277857f04fa 0x1192057c4550ac6))) (q (q (w 0x1f4057411982be 0x206203ec749003e 0x1f4426e40af85f6 0xfa41f385470796) (w 0x158c2aa80e502f7 0x3943c9419d89de 0xc8c004419d833a 0x1f460580af033a)) (q (w 0x13bc2bf827d003e 0x1d2414085550ac6 0x1d941fb877a803f 0xfe4464407d8e66) (w 0xf9c171830500fa 0x269c07383bd0792 0xa04008830d0012 0x17541fa40af9816))))))) (q (q (q (q (q (q (w 0xce01980f708c6 0xef4523878b0e6e 0x2bc1408011134e 0x1f62057cc0b0012) (w 0xcc39886ef01ee 0x441de83c90f16 0x2862019c4e90502 0x2bc001803301ca)) (q (w 0x20b20cec55509d2 0xc0e6c74b14e2 0x28642a58a38843b 0x3f43bd421f81ca) (w 0x247c563876c8447 0x97e07b83690bea 0x1cac39d80950e05 0x66c0fc809b04be))) (q (q (w 0xac40a1826d029a 0x138c40e81b70086 0x152c2a3830906ee 0x39450c83e702f6) (w 0x4411188c90236 0x9f405780030502 0x15540ce85630afe 0x10e0578003039a)) (q (w 0x295c25f85a50b9d 0x23b41f4825d04c6 0x158c2aa857f04fa 0xf8c25d4095894e) (w 0x98c422417b8a96 0x5ec2dc41cd87ce 0x6440f585cf0566 0x150c2a581cd07c6)))) (q (q (q (w 0x129c49381b7012a 0x15fc476827d0086 0x2bc2aa8563033a 0x253c39c81cc8087) (w 0x28e413e891c812b 0x1554001854b07c6 0xb8c03e88c90236 0xca419383cb012a)) (q (w 0xef4021830d015e 0x1ec401980110502 0xbfa019c5550be6 0xf2c0f283e904c6) (w 0xc9c02587390b52 0x155460584a70406 0x13a4409894f039a 0x3c4011840c8087))) (q (q (w 0x67c24c814d02d6 0xe144938aa30722 0x227c13e80431786 0x129c2748203129e) (w 0xa0460580110ac6 0x195c44640238066 0x9b414d85bf0dfe 0x2bcc0f2809b0336)) (q (w 0x12c26f8bdf0a26 0x15dc40e8bc3008a 0x9f42aa80110ac6 0xdb41bb8bb30006) (w 0x152c2a3830906b2 0x26ec50c83e709b6 0x161c011855501ca 0x41c13e82610f3a))))) (q (q (q (q (w 0xc01982810022 0x22c2021c749003e 0x23dc59a85bf06d6 0x19443eb89a50f7e) (w 0x161c16587d50c9e 0x1140a68294808b 0xdf414d82b1040e 0x1e7400884c901ee)) (q (w 0x841af840d0f02 0xf241f3830104da 0x39c5c0854b0796 0x302c0218009134e) (w 0x41c13e82610aaa 0x7c01982810022 0x2e0458840218e92 0x8410f89a701ce))) (q (q (w 0x1d2414085550046 0x9f415a4021803e 0xce464877a8047 0x158c13e80230afd) (w 0x3dc08c40238aaa 0x44019878b0eb6 0x2a042d88a188087 0x13841af80430792)) (q (w 0x394220845316be 0x1094224802308aa 0x4408385630042 0x7c3a482810aaa) (w 0x8e1f886e88043 0x10e14080110f16 0xfc43a486e90f15 0x1d2414084e9008b)))) (q (q (q (w 0x8c4019404b8022 0x1d2414080110096 0x8c2025c4e90042 0x5cc44e407d8042) (w 0x25ac07880b50c32 0x258c0a6816b0fa6 0x113c2a1892f06be 0x171c39682bf10f2)) (q (w 0x5ac3d940958022 0x194c33583168137 0x244c35282cd01ea 0x2be4b5870d02b6) (w 0x19142ff87bf0279 0xcec33886690cae 0x24c4571830d01d2 0x1bfa073c05d08e6))) (q (q (w 0x2d422c87a515ca 0xd7c1d980990932 0x2660b581071762 0x1a3432285ff0281) (w 0xef420083db01d2 0x168c497832508ea 0x39c04c84251776 0x2543ce8587015e)) (q (w 0xa042b184c905ce 0x1e043c8801100ba 0x13a404ac7750ed2 0x8400f807d0eb6) (w 0xa0439b804b0e92 0x8421c404b8e92 0x654181884480fb 0x226445688de8133)))))) (q (q (q (q (q (w 0x2ccc12483d114ae 0x11c60080990012 0x129c44f85630502 0x165c0f488de815f) (w 0x9241ad8a57115a 0x307c2538009177e 0x101a073c5630aaa 0x65404c84bf06b6)) (q (w 0x227c05783fd01ce 0x129c2e78c1f008e 0x155447682810ac6 0xa0404a8736808f) (w 0x8c3c5875b07e2 0x12c03e80470022 0x1d24140801f0042 0xa0402280108047))) (q (q (w 0x155447685c700fa 0x11602580230e92 0xd5c023c39d0ff1 0x1f64c88051015a) (w 0x170c482822b0929 0x17f43eb86551382 0x1f204ac15f0bea 0x57c04a891f01da)) (q (w 0x282c4e0868680fb 0x195c3eb89050596 0x1f434c86ab0d42 0x28fc0af85130eea) (w 0x1143b485990022 0x1e2c011801f0042 0x1d242aa88ed0b8e 0xa0439b804b0046)))) (q (q (q (w 0x10a00fc75b0e92 0x9f42be85cd129e 0xca010c5550ac6 0x15f42e6802101fa) (w 0x158c00f827d129e 0x1d2414085550022 0x13a4253860e803f 0x23944ed86048043)) (q (w 0x17fc4f78a0b132a 0x1c32011c6570c8a 0x144c4e0403391aa 0x72c5f481b88087) (w 0x93c1ca851b124e 0x164c4434045803e 0x142c1af404b8796 0x12e126804b097a))) (q (q (w 0x1cca03ec3cd0495 0x1bc417840958c72 0x43a02ac0550a6e 0x15204cc6430bfa) (w 0x13bc1844055817a 0xca428989d308f6 0x116400485c3154a 0xf24541882d14ba)) (q (w 0x1e04056c54f0ac6 0x8fc13886450dfe 0x4400f824f0e82 0x1154506847f0952) (w 0x15f4278828c815f 0x44083856311da 0x39e2a7801f049e 0x2a2432286ff0159))))) (q (q (q (q (w 0x1f1c071897a815b 0xae434a86e114ea 0x46622a854f0b92 0x222a08dc3290439) (w 0x46c3c0413d853a 0x4412787410012 0x1154506847f003e 0x246452f411b8952)) (q (w 0x4400f824f0e82 0x75208dc4550236 0xd3c23d88cb0436 0xa3400480690646) (w 0x46c277874514ce 0x4408380af033e 0x1154506801f049e 0x2be3ba84a90232))) (q (q (w 0x3c423589b311b1 0x50625481188237 0x3cc50684550159 0x1dd40a080e70b8e) (w 0x4408384a9015e 0x1ce2056c01f049e 0x2be41680090152 0xa34228898f0d22)) (q (w 0x129c274894f1756 0x171c07987870792 0x93c008810701ce 0x29343c340f3803e) (w 0x289c2e484210d2a 0x3ce2a7856301e6 0x4662e484210231 0x2344022843f06bd)))) (q (q (q (w 0x13a4253823505f2 0x12a022c90d129e 0x147c19581e9000e 0x22003c4a71786) (w 0x2f7c0f581b500fa 0x93c2b180070a36 0x243427484a7003e 0x2ba003c0450d22)) (q (w 0xf245d5898f08a2 0x28fc1468691000e 0x1e4425384e9129e 0x4408380f30232) (w 0x2b43ba801f049e 0x1160988110800f 0x67c0d7820717bd 0x1a54314404b8992))) (q (q (w 0x1d042a788270b92 0x44083801f049e 0x7a03ec00707ae 0x2b600880071142) (w 0x9d4057c7b7168d 0x188c43f897d01e7 0x2543b24119847e 0x66438040958f0e)) (q (w 0x19f40748131884a 0x2fbc2a183bd0802 0xd7c497832508ea 0x258a0a0c0ab0182) (w 0x16ec086829b029a 0x18f432188610bfa 0x64606080f11512 0x2be07880af1511)))))))) (q (q (q (q (q (q (q (w 0x1f404a81910281 0x7c41385c90842 0x2b4003854f0022 0x39c5e587e880fb) (w 0x1c008859900fa 0x1e2a003c0ad003e 0x1e056800717e2 0x13bc18f81b315a9)) (q (w 0x23ec0cb407d929e 0x12ac17a802106e2 0x209c33c81e50dbe 0x1c00f824f0b9e) (w 0x1084253855109de 0xc445b5876e815b 0x7c0038c050022 0x50619c8bd901cf))) (q (q (w 0x64600f82dd0021 0xcc400f84b70021 0x66e00385ce8333 0x138a0ccc1990d2a) (w 0x21ac2778563117e 0x21ac36b8391033b 0x13bc05681990aa6 0x50627781408367)) (q (w 0x1dc407b83bf0d09 0x8fc2b1810b0ef6 0xfea085c011003e 0x1dec3b880f7077e) (w 0x144c16280e6836b 0x1d42085c4ef0216 0xcc4490810b006e 0xc7c0038c05036a)))) (q (q (q (w 0x42e008801f061a 0x1dbc47a80370ea5 0x30140da810b036f 0x154c0d9830d063e) (w 0x1c008801f0332 0x6dc3bd41998662 0x1c6028011003e 0x4456383388367)) (q (w 0xcc40d98007180a 0x442c8879c8367 0xffc22c8007003e 0x151c2b181b3063e) (w 0x1bfc43e41b58332 0x29c0048645154a 0x10545978a5d1512 0xffc22c801f0022))) (q (q (w 0x17a439d40a78ac6 0x67c02681cf0c82 0xe3c23d834f1512 0x1e54053835f072e) (w 0x15fc0038011003e 0xc7c1ff881109de 0x164400f40a78ac6 0xc7c1ff84590022)) (q (w 0x164405341b78ac6 0x158c18f83ff08b2 0x14cc2a38011003e 0x1dec2378590814f) (w 0x29c00f801105ba 0x1e740568199036a 0x1c3ce40a7800e 0xa1c29987468333))))) (q (q (q (q (w 0x7c1278563104e 0x29c1ac80ad09de 0xc7c23c8836815b 0x2b443a185330282) (w 0xd6c1ac84ef0ac6 0x2a5a0dac0ad014e 0x5040dcc2eb039e 0x2b405385330aa6)) (q (w 0x2b40cd4141836a 0x7f2056c1410d2a 0x56c0e0407980f2 0xbcc15280790e16) (w 0x7c11f83390eaa 0x3dc0cc80a709de 0x3de00880ad0ef6 0x209c0ce85530215))) (q (q (w 0x29c1ac877b01ee 0x14d444240f7815a 0x6e45368ad10a26 0x7c2b180f7063e) (w 0x1ab207bc0a709de 0x158c2a380a7063e 0x56c3ea410b81ee 0x1e4575870b084a)) (q (w 0xa9408581b305e6 0x14cc2a388270eaa 0x13bc00880ad01ee 0x1e600f8199014e) (w 0x158c14682bb0a0d 0x7c1278011020e 0xcc401b807909de 0x2b61988036814f)))) (q (q (q (w 0x1d0c549851301cd 0x29c056828d0576 0x93c083856300f2 0x1e62778011003e) (w 0x1c3ce8a5b0ea1 0x135c0608774814f 0x1c3ce82a50022 0x29e0538781003e)) (q (w 0x2d41f48b1d0011 0x135c2248bd51326 0xa343ad82a50f02 0x41c05385530e8a) (w 0x1e43ce824f0022 0x6da03cc01f000e 0x29e003879d0792 0x2924073c4590b21))) (q (q (w 0x7c00886150a8e 0x1f405380070f3a 0x2b42778079063e 0x24bc4ee8a8280f3) (w 0x40c540407d8792 0x158c00280031006 0xf242a98011020e 0x3a40a987b8800b)) (q (w 0x2d406880091476 0x4403c801f1432 0x29e00283c90aa6 0x173c28f88270751) (w 0x13a451f84211756 0xf2400280a7094e 0x1c00f824f0aa6 0x22843bc40a788fe)))))) (q (q (q (q (q (w 0x29c00f8011000e 0x2a442c8992814f 0x29e0c880a68153 0x2fbc4f283bd0261) (w 0x2bc00f40ad925e 0x3c435e40f78022 0x128448087030736 0x1cd4173844d0136)) (q (w 0xc944f480ac8137 0x3dc04d835f08ea 0x30403c816d128a 0x2542e68011003e) (w 0x7c008803700f2 0x254406878a812b 0x5cc60c8256812b 0xa1c0c78bbf0042))) (q (q (w 0xf5c0038079047e 0x1544008801f0182 0x8604a84e9094e 0x4401b80af0e65) (w 0x1082010c021003e 0x254010809b8b9a 0x2eac05480088043 0xf24002882707da)) (q (w 0x129c274809b0ee2 0x25601085630aa2 0x286439980b51835 0x154c1e48005104e) (w 0x7c11f87710f0e 0x25401080790022 0x1460384a08137 0x1e41e4844915d2)))) (q (q (q (w 0x26c2e6816d0eea 0x163a002c021012a 0x1dd4152823f02a2 0x1c3ce80110eb6) (w 0x1f2002c005003e 0x4400f800501ce 0x29c3c580070f3a 0x100a002c0fd0f02)) (q (w 0x171c2bc40079722 0xc53940118a9e 0x14f43d588b3065e 0xbe427a80051406) (w 0x1594498401f958a 0x1e622a8a668043 0x16d203ec47306bd 0x1d2204ac5b70266))) (q (q (w 0x1ce41f2409b84fa 0xbbc0c083c6814f 0x2b606c888e8153 0x189a073c1450f9d) (w 0x1d2207bc1ab035a 0xc6456e410b8e22 0x4ce23589c88263 0x20d436d41418ae6)) (q (w 0x3943a4415b8dce 0x63e4dd874881cb 0x1a2a0c8c2490e91 0x14c432c4199900e) (w 0x67613d87488337 0x1d220d6c1011585 0x99c3a44187830e 0x6d613587488367))))) (q (q (q (q (w 0x1d220dbc2690e91 0x37c3a441b9855e 0x706136874881bf 0x1d220e5c2650e91) (w 0x34c3a440cb8196 0x36e06d874881a7 0x1d220e6c55b0e91 0x157c3a441cf8ac2)) (q (w 0x79613c874883ab 0x1d220f4c27f0e91 0x91c3a4418b8316 0x6360c6874883f3) (w 0xa320cac1950e91 0x93c14741fd849e 0x65e12781968407 0x1d22103c2bf0e91))) (q (q (w 0xaf43a4421b92c2 0x87e4ae8748843b 0x1d22111c99d0e91 0x13843a442359156) (w 0x92655c8748848f 0x1d22125c8430e91 0xab43a4424d95ee 0x97656f874884af)) (q (w 0x1d2212fc3350e91 0x1ac3a442619592 0x98e598874880d7 0x1d22132cb670e91) (w 0x93c2d94267858e 0x33e067874884d3 0x1d22135c24f173d 0x9bc3a440e181c2)))) (q (q (q (w 0x9be58c874884db 0x1d2213cc9510e91 0x107c3a4427b937e 0x9fe41e874884fb) (w 0x1d22140c99b0e91 0xf143a44283963e 0xa3e1278b8e851b 0x1d2214acb150e91)) (q (w 0x93c4b942ad8972 0xabe4958748849f 0x1d22158c3730e91 0x5ec3a442b38e9a) (w 0xad62f9874882f7 0xaee177887705e1 0xaf63bb80050ee5 0xcf215fc84b0b69))) (q (q (w 0x207a163c383086a 0x96216bc0c302f2 0x17ac36e80c312f2 0x149c26842598dce) (w 0x26413a42eb87ba 0x3ce07880f28133 0x14b205ec0bd17ed 0x3c40ad42ef834e)) (q (w 0x172c612415b8ae2 0xf242ae80a685e3 0xbb614f82ec814f 0x28f217bca670f91) (w 0x83a17ec32110f6 0x1fb429782fd05ee 0x83e1d782f30792 0x40c60083790809))))))) (q (q (q (q (q (q (w 0x1a3c00441038d1e 0x24080882485e7 0x3361078b3b019a 0x3a416c8a530e49) (w 0x63c2b2820f104a 0x3445338009019a 0xf2406680d10206 0x1f409640cd841e)) (q (w 0x1a3c29883410012 0x83c1e483e90a5e 0x33606683e705f6 0x90c068c5871681) (w 0x4b6024875a8207 0x51a066c4490199 0x14fc0da420f8a3a 0x3ec13a42d98a5e))) (q (q (w 0x11c43684275834a 0xbf61088b2a85ef 0x144217fc1410ef5 0x35c09343038b5e) (w 0xc2606c8a78860f 0x64c26282050051 0x64e19880488053 0x64c10181050e7d)) (q (w 0xd4427a831d0012 0x1eac56582f90696 0x1e3a082c3c9158a 0x7020c9c2a50892) (w 0x4140ca82830606 0x22440048abd0052 0x152c2ae8359063a 0x2b143d5834b0a8e)))) (q (q (q (w 0x2aa41e5885905f2 0xdc4288402985f2 0x157445388090312 0x416014854705f2) (w 0xf2406c801f0f35 0xfac3c5401f820a 0xa457f839b084a 0xbe4554801f0796)) (q (w 0xd344688b42803f 0x13d448d41058a8e 0xf2417c801f020a 0x2b141e580290f56) (w 0x34c004401f8612 0x1782014cb1304ae 0x7b4466402f805e 0x8454f832c820b))) (q (q (w 0x2ac45a140218aca 0x6262a183ff092e 0x27fc361838b1381 0x14843308038832b) (w 0xe64e085bf0c3e 0x8164e382091715 0x86002835d0041 0xd646b80350f9d)) (q (w 0x702104c4f50529 0x159400842578e52 0x30c15d428389ea 0x148450f85b88577) (w 0x2d743e643038b0a 0xeb41144309900e 0x142c168822106be 0x16dc0fd82810b26))))) (q (q (q (q (w 0x155c2e587130496 0x1fca0fdc2b902e2 0x5b44f242298846 0x1cda140c4470b96) (w 0xee421c4285850a 0x1dd2168c7230502 0x1da40d3823f01e6 0xa0411482870e6e)) (q (w 0xeb424e40f385a2 0x21d40a6814f0e1e 0xb442e587770623 0x1cf423a80f30502) (w 0x1cda079cbe10fe6 0x1d9c1ea8287015e 0xb4411480050efe 0x11d418843178fb6))) (q (q (w 0xaf418b8bc90623 0xb4414085cb01e6 0x2f24188877681e7 0xc4616882810b96) (w 0x1cdc14383d50f01 0x1cf218bc7db0c72 0xaf40298737050e 0x153c0798281062e)) (q (w 0x1da416880f10622 0x29f416840538452 0xd843e3405380a6 0x3ce15c85cb088e) (w 0x172c079881b06bd 0x21d43bb40f380a6 0xb4c41784fe8503 0x15941ea89770af2)))) (q (q (q (w 0x112c2e580050a9e 0xb460a68280857b 0xb42169c229057a 0x8a4169835f0042) (w 0xdbc28742d180a6 0x142c15f42d386f6 0x1340f382d30aae 0x2e2415c810f05be)) (q (w 0x190c38785fd0472 0x2bc544814f0e6e 0x1ddc06080f10502 0x8a42e5876b1782) (w 0x53e07982d100a6 0xc45b832d0af5 0x12841b68971049e 0x13fc22589630a16))) (q (q (w 0x1cb44bb857906be 0x53c002854f0aca 0xb4402982290b96 0xaf45bf400381e6) (w 0xc392872d06be 0xe02982290b96 0x5b449980b51441 0x1c7c17384ad0a4e)) (q (w 0x16dc280850b029f 0x1eb440385cb0896 0x1c6415c87170dba 0x79e11480f30ae2) (w 0x254280850d029d 0xd7c21d85930b6e 0x1c5c38c82b903ce 0x1eb440380530b96)))))) (q (q (q (q (q (w 0x8a407985710dba 0xc2b886e7153a 0xc05b83f30007 0x309c2da400381e6) (w 0x2dc0b785cb0ab2 0xc1dc83f31782 0x2da001c2b900a6 0xfcc0ce826d01be)) (q (w 0x14e00183b902de 0x1654097808103f5 0x92413e825f164a 0x113c383824b0b6e) (w 0x53415c85cb13e2 0x17408780b50222 0x20638c87610e6e 0x3840a681710089))) (q (q (w 0x14c4ef87190102 0xc05b82af0eee 0x14c38c80f10452 0x14e1c88bf2808b) (w 0x11400185cb04c5 0xae40b682f08007 0x11622785cb0156 0x1ee2001c00307e6)) (q (w 0x235a040c15301e2 0x2563da87d7177a 0x2ae47185df0c61 0x2ed200cc01911f9) (w 0x16c47c40b78b12 0xcdc006802e80b7 0x3d42e9400d867e 0x26bc2e0402f81da)))) (q (q (q (w 0x3ce0ed873681c3 0x6da088c8330965 0xac2097c1cd0572 0x1974364414f833a) (w 0x4c6185813082e3 0x1e020c6c18d0e6d 0x152c0db414f829e 0x6440da419d8a6a)) (q (w 0x15944a641db8196 0x1040ce840483cf 0x2bd2020c1010246 0x15140db419d8f5a) (w 0x253439b41fb8a62 0x53e07e814e8453 0x28d4093801b0011 0x19603287368037))) (q (q (w 0x9264a383c110c9 0x1abc06186bb018d 0x1e5c46d8bd11692 0x31e0f88005029e) (w 0x10bc17385db11c1 0x92c18488e08497 0x7c4173814f085e 0x1407f8a2c8497)) (q (w 0x97e0808696849f 0x97e12f8a630011 0x93c144878b02de 0xcc406387370496) (w 0x31e4ab878103e2 0x161c0a7846b0389 0x79c00287370f2e 0x1e442a889290f16))))) (q (q (q (q (w 0x255c3c08289018e 0x71612f8736818f 0x1f6c3c08a8b0f39 0xb0c3ce40c7818e) (w 0x1dd20f3c0c70eea 0x19ec3de40c7818e 0x79c1448b7301d2 0x79e0a7823f018e)) (q (w 0xa240f386cd0f15 0x1cda063c0c70aa6 0x2b4c00441d783ae 0x282c5b082ca83cf) (w 0x21bc17b85be83e3 0x4c051424b8a4a 0x97e0ac87ee8147 0x5ea131c1cf0569))) (q (q (w 0x145c4b3417b839e 0x2a606180a884db 0x2eb2102c20d0409 0x33409a420d8b0e) (w 0x62629c8188826b 0x1cda13ec28b0e6d 0x8e439b4187830e 0xa0627b87368473)) (q (w 0x1cda144c4fb0e6d 0x13e439b428b89da 0xad627987368563 0x1cda143c2870e6d) (w 0x1d439b41e583ca 0x1ee03d873680eb 0x1cda038c0710e6d 0x18439b406d80da)))) (q (q (q (w 0x1a6034873680c3 0x1cda0c5c18b0e6d 0x7a439b41b18362 0xaf6485873683d3) (w 0x65a0e9c1d30e6d 0x6f427f4197837a 0xb0e0de84fc857f 0x7f203fc1bd00fd)) (q (w 0x6f410141fd837a 0x2aec0f7802c837b 0xb607881511536 0x219c2618201032d) (w 0x9f42bf41ef8aa2 0x7bc100c5510aca 0x1ec1a641ef852a 0x2bec1288a4a8407))) (q (q (w 0xb9c21788070f9a 0xb4e4e389d085a3 0x9dc12182110495 0x161c2df8b9904e6) (w 0xb7e2358a848497 0xee050803b0139 0x2dec12a80130305 0x183430f82a10482)) (q (w 0x1f3c07489488027 0x30e0618610813b 0xe4432f86c50011 0x51c27584a70a3a) (w 0x2ca0a3c31f0ace 0xafc13e40b38256 0x4ae002857d0af2 0x28f20c1c2810401))))))))) (q (q (q (q (q (q (q (q (w 0x15fa01ec321007a 0x23f2100c289057a 0x3741c942f1860a 0x274c57383e907ce) (w 0xc26569814681bb 0x86210dc3050435 0x116430d430581f2 0xc460d3830b8cc6)) (q (w 0x19143df87d70495 0x92e37386dd0db6 0xc5e06d818b0395 0x22100c9090401) (w 0xc663ee8a0d01c6 0x6d200cc01d0031 0x7a41238191031a 0x194449401d839e))) (q (q (w 0x75a123c121024a 0x4720ddc0f30376 0x54418431b80ea 0xa846044015802e) (w 0xc760a286a8802f 0x208a191c9d51401 0x5fc25743278a2e 0x61c079417f8a0a)) (q (w 0x74c0d8803f03d6 0x61e54a8798807f 0x74e03280710011 0x3218dc0b50635) (w 0x39a006c0bb07b2 0x196c2b886e70c8a 0x39e20784108177 0xd7a05dc0bb0909)))) (q (q (q (w 0xec04f8087011e 0x23e0b288a28077 0x12fc171854904ad 0xc1a12bc1d50982) (w 0x8e416d430782ce 0xdd456681ca85b7 0x75425f84c3004a 0xca6253828b031a)) (q (w 0x7820fcc1f90365 0x162c31141e182c6 0x6fa195cba10bb2 0x235c0d087cf060a) (w 0xc1611f864504ea 0x1c82012c21f0049 0xf0c36a432d969e 0x182c0c24245848a))) (q (q (w 0xbe4fa802f0212 0x16842cf84330d85 0x53c07887208213 0x8fc0ba41858eb2) (w 0xcbe15281be82eb 0x1c8a02cc0590c5d 0x1b40044335805a 0x5a404b406180c2)) (q (w 0xb632b802c80db 0x77e0ef89ff1705 0x782178c55d05e1 0x1ce415b433781b2) (w 0xf2406f8a8c856f 0xcd43ad4339839e 0xa6c3268794866b 0x36419b82b707ce))))) (q (q (q (q (w 0x2ab43c742b786be 0x4cc3ad4337854a 0x4a219fc573067b 0x2960a58149014a) (w 0x1d411c80970116 0x12341ab80330c06 0x11ac47584690d32 0x1b9430487d70d4e)) (q (w 0x1dd42b886e70db6 0x594205835d08fe 0x2ca04bc723067e 0x241e880ff0192) (w 0x24404281eb0106 0x8e401d809f0142 0x1d40b181330eb6 0x11ac246839b0066))) (q (q (w 0x1c8c2b886e50d4e 0xee3b4809706be 0x1b9c2ff837f0ee9 0x2462b986e50d4e) (w 0xcf201dc7690076 0x21c0b180a10472 0x12341cd803300ea 0x15c437286a708d6)) (q (w 0x1da4048803b0e46 0x207c323869e8067 0x21e0ac80328077 0x1a7c40f81f30555) (w 0x170a006c64b001a 0x30c01d409185fa 0x145430d803501f2 0x19144d187c305fa)))) (q (q (q (w 0x1b6c3eb89e70dce 0x10bc4f3800d1636 0x1b6c3eb84830902 0xcc2b886e50cde) (w 0xd4310400d810e 0x25e4fb803b10da 0x279c04880a18742 0x1b9c322846b090a)) (q (w 0x1a9c42a86db0fae 0x21c00685710dca 0x3a418d400d8ed2 0x55c3e1803b0e0e) (w 0x1b9c322814d12a6 0x1b6c3eb809113ce 0x11ac3a882850ad6 0x34019871902b2))) (q (q (w 0x2c6a006c03302a6 0xce233848103e2 0xe22043c9390b85 0xec04b83d9073a) (w 0x10b421789a311d6 0x1f5c373864506aa 0x15cc372866f0db6 0x2ea04bc141001a)) (q (w 0xd5442a88eb0142 0x1b6c3eb86e50d4e 0x5042b986e70c8a 0x86204bc00d012e) (w 0x19141aa81bf006a 0x25e04b87688143 0x4f2050c0a10dcd 0x24e402340b38482)))))) (q (q (q (q (q (w 0x1924151829d1072 0x1e5c235803102b2 0x109c3cd823f000a 0xe7c4e84047885a) (w 0x119c3fc86491052 0x6ac18a84d48177 0x189441c8661131a 0xa8c07a89390176)) (q (w 0x57c2c787bb0166 0x1e5c13e826b0e46 0x142b2854f0afe 0x1da43cd823f0512) (w 0x10b421383f1008e 0x2ee07c85d8808f 0x1bfc10586090149 0x77428b80871052))) (q (q (w 0xe7428a87f8814b 0x27e44c540c388ce 0x3d635586c10dfe 0xd7a023c0470ee9) (w 0x1c8a09ec3790bc6 0x2cbc05a8aad0102 0x10943cd80470293 0x55e5b6879c808f)) (q (w 0x55a0eec42f0ee9 0x1544be4047808e 0x19d450087e280ab 0x55e4d08437073a) (w 0x55c1b183671175 0x195c2ff80aa82af 0x38437f80ef01d6 0x55c2c6841310da)))) (q (q (q (w 0x57c018829d0186 0x65a055c46b00ba 0x143cb40e18582 0x1dd2077c79b01d7) (w 0x1e6c21280b5165e 0x1e4411f8bfe82af 0x1c8c055876915c2 0x1e744168aad05c6)) (q (w 0x11c0ab8775084a 0x2ae077879b16da 0x170c49c822b03fd 0x193c37f803313ce) (w 0x69c46b87b50c8a 0x11c055842d084e 0x7f4428403381de 0x11c2e3878a808f))) (q (q (w 0x1e2a023c775058a 0x2b5c3ba40ab826a 0x1e2a023c04701df 0x2ac2b282810022) (w 0x109402387750157 0x1fdc39140478066 0x2cbc05a8459054a 0x3bc3ba879d1506)) (q (w 0x1e2a023c425008e 0xb140fe40338066 0x3840cd40ef87aa 0x142c11d836d12c6) (w 0x2bfc1af812b0112 0x3bc0b38abf071a 0x1cb41ea854f0aca 0x2f2c39140898b8e))))) (q (q (q (q (w 0xf54044827d01c3 0x22602384250066 0x161c23881df0211 0x1bfc0ba87a5041a) (w 0x2df443087bf0c9e 0x235c31e87b50c8a 0x143cb82a5034e 0x1e7402384330856)) (q (w 0x7d406840ef8112 0x193c32887d710c2 0x5441a18abb0166 0x1e5c152826b0e46) (w 0xf0460740b3800a 0x712084c07b128e 0x59c13e8109049e 0x10cc01980ef0166))) (q (q (w 0x1e6c02380890f3a 0x1d54217875e8067 0x1d444508714808f 0x11c3a840898eaa) (w 0x2ce198812c808f 0x29d44ba84b512fe 0x1094416875b0b92 0x22843ba40ef8066)) (q (w 0x23fa09ac0ef0257 0x55e386850116ee 0x2a6209ac1350e45 0x2bc3b241978aca) (w 0x1c743b885c9032e 0x2bc5e88786815f 0x1dc413480050f12 0xae448a8216815f)))) (q (q (q (w 0x1c743b880af050e 0x3bc04485c9026a 0x22601984250a9e 0x1e72057c0330eb5) (w 0x5743c840ef85ba 0x3bc39141358f2e 0x1e72044c78b0112 0x1c9c38c40ef83ba)) (q (w 0x226044879a82bb 0x29e2398475014d 0x250a0cbc2e91189 0x5b45bf41898312) (w 0x1cb40c4847506be 0x1734002854f07aa 0x11642c8872282db 0x1e6c0b6879d10c6))) (q (q (w 0xcc3ad8089084a 0x48403886f28067 0x1e6c06380ae8113 0x1ffc52c40338066) (w 0x8fc02a87b8815f 0xa84154862280ab 0x11ac429890e82db 0xba42de81968313)) (q (w 0xa943e28894832f 0x145c0cc88388337 0xa7406185230d46 0x264424487af0546) (w 0x56423580310fd6 0x2ee07d80ba8063 0x1a9c436848b010d 0xd1c32786550fae))))))) (q (q (q (q (q (q (w 0x26d2043c46b02b2 0x8140e340fb88d6 0xc4c5b141598346 0xf7448184870786) (w 0x17fc40386170d56 0x44c17285f70bf6 0x65e0cb805d0bce 0xf7411985270351)) (q (w 0x17d41ce88070d76 0x44c0cb83330bee 0x54c089c05d0bce 0x9b402a816c832f) (w 0x8a43c88587015e 0x15941438a270f3a 0x9440ce405582a6 0x54c48787c10d46))) (q (q (w 0x280c171879d0f22 0x1dd41e48055016a 0xa1c1148a2701d6 0xb4437c40558aca) (w 0xcc02a879d0f22 0x15941438229144e 0x52202ac7230f36 0x2cba057c79b08aa)) (q (w 0x1dd20a4c0b51606 0x1d6c057816d8062 0xcc3cd805501d6 0x66614088f2815f) (w 0x1e743ad82a50fc9 0x1c8c02a8033015e 0x2be07182f080ab 0x1e5a040c1490101)))) (q (q (q (w 0x1dd40608005032e 0x6243ce40818102 0xcc02a87230102 0xa1c51340558f36) (w 0x15602a87688103 0x2043ad80e10ee9 0x1543cd80ab0aca 0x2ae2248a828103)) (q (w 0x1d6a070c2871251 0x1e2c07080e38336 0xcc2a9879d0e46 0x38604080550f36) (w 0x8a414386350eb5 0x15c00b899e8293 0x3042c3823f048a 0x2c2c0bf81810d76))) (q (q (w 0x1a2432285eb0d6a 0xb9c1f0868d0d06 0x3040a487910946 0xcc39187970eea) (w 0x2043ce8565000a 0x2063b480e10f36 0x2ac23a8aa1014d 0x1e6c02a878b0042)) (q (w 0x1734071879c8043 0xafc2bc878b0022 0x1542b280330042 0x1e6c2a980050102) (w 0x1b0417540218e46 0x29e59381a70d1a 0x159440a804503f9 0x1e6c02a80810f16))))) (q (q (q (q (w 0x2f40768118808b 0x26428b8175002e 0x8fc0d380a717ce 0x1e5c3ba80c100ba) (w 0x20401980450f3a 0x1c8c010879b000a 0x8655680178ed2 0x1e5c3ba80310eb5)) (q (w 0x31c00280330042 0x1d6a010c79b002e 0x31c010879d16da 0x863c5879b002e) (w 0x1f3c3d281451521 0x1bd437686450fae 0x1d6c2c382a50b42 0x9f440a879d018e))) (q (q (w 0x1e6c01980210aca 0x2a02010c769002e 0x2a3a018c0090202 0x5b2022c2a5065e) (w 0x1e5c4e5879d155a 0x1e2c063875b000a 0xd1c24f870c80ab 0x9c43da864f0b8e)) (q (w 0x8fc0028797034e 0x1e72040c0c70eb6 0x31c3ad8081008a 0x1e6c00b80210066) (w 0x1e6c00b803300aa 0x3ea00bc7690042 0x28f41a780e90736 0xc64506884100d2)))) (q (q (q (w 0xa242b283c90d72 0x2a443ce879b0a9e 0x5c198812d02be 0x1c8c3c5812b0066) (w 0x9ac2f288208043 0x443ce8775054a 0x1c8c0968021019a 0xa2419885650066)) (q (w 0x5a008c0170f36 0x4d439140218166 0xb1400281fd1456 0x843cd80170022) (w 0x170422c80068023 0x1bd437686450fae 0x4b41528587112a 0x15fc29a83310c76))) (q (q (w 0x1e2b2827d0512 0x4f2010cb570809 0x1bc477813b0832 0x40408a80090106) (w 0x15940b1802101fe 0xbd403781ee8043 0x842a383cf027a 0x2f8c03b84f51456)) (q (w 0x1ed43278b930e1a 0x8fc0d3878b04e2 0x3ac022879d0506 0x5c00880b3000e) (w 0x1e72010c0330f36 0x1143ba8055955a 0x1e4400380b317ca 0x1e6c00b801101d6)))))) (q (q (q (q (q (w 0xfba003c0210066 0xd7403640118a62 0xa5c0f589e10442 0x8e416d8085023a) (w 0x1c8a00bc16500ea 0x1fca010c75b018e 0xac0044007800e 0xce53e80068057)) (q (w 0xcd2022c035035d 0x1a62b786e70cae 0x1702036c141000d 0x1b9c32287cf063a) (w 0x1c2b686db0fae 0xa8c08282c880df 0x1de4fb800680eb 0x1be152858700dd))) (q (q (w 0x235a040ca65000d 0x129c5ca4045808a 0x109442440838516 0x2160868489016a) (w 0x10240cf845910f9 0x1f5c373864511ae 0x14841c340998db6 0xe62df80390b86)) (q (w 0x278a053c43108c1 0x1c8a055c4cf0a06 0xf441a040338066 0x2ce2b3820f028e) (w 0x208c00984710d95 0x12c02184de8027 0x1d446b8035033e 0x195c32285eb0fae)))) (q (q (q (w 0x1d6c2b786e70db6 0x129c019879d0772 0x22021c567000e 0x3fc08081d3011e) (w 0x5143f8404b848e 0xaec30889cf0122 0xd4556877501f2 0x27143ce88d70f9e)) (q (w 0x19142f588070fae 0x15b437386dd0db6 0x272047c0070066 0x116437384e50c8a) (w 0xa143ce89530ada 0x23c3ad83b902de 0x1e0401980070f22 0x2e44123408f8f2e))) (q (q (w 0x1e2a048c1650066 0xa14025408f811e 0x25400989528097 0x1b9c36d85eb0fae) (w 0x1c04085870ada 0x23c254828b0086 0xca009c7970f02 0x4c3c540438096)) (q (w 0xca025c0fd0027 0xbec0f3408181b2 0xad418f81ad0406 0x94c0518254811f) (w 0x268a04ac033020e 0x25414e80450422 0x1f5c03a8271006a 0x1b6c32b86450bd6))))) (q (q (q (q (w 0x12c2b78a530dce 0x1c11f83d70992 0x24029865e808b 0x1e429e8547182e) (w 0x1e1405685a7141a 0x27dc02540538066 0x10a03cc0070992 0x45c3af409d82ca)) (q (w 0x1e407e80450066 0x2c1400b8708808b 0xae40a1813f08d6 0x11fc3b1878508aa) (w 0x1e407e84c90096 0x15bc37286a7050a 0xcc0b280d9000e 0xcc0b28043008a))) (q (q (w 0xad40294017808a 0x3f40198017011e 0x504319401780f2 0x1c00b84c90096) (w 0x1c04c856e8087 0x10c00682b5063e 0x1c00b84c90096 0x5c1428090802f)) (q (w 0x15bc37386450066 0x2ab43af4017800e 0x4cc3f9803300ee 0xca021c0070ada) (w 0x59c4dc4045955a 0x33402280810326 0xd404a829b066e 0x17ac322823f0f9e)))) (q (q (q (w 0xf5c003856d0dce 0x1d6c3f983c90066 0x53457840438086 0x2d457c828f06ae) (w 0x21b428a803b01d2 0x268c4758273006a 0x1f5c019856908d6 0x1d4400686e50d4e)) (q (w 0x1d6411f80570086 0x191403686db0d76 0x1fcc2b686e30dce 0x1c4fb8007002e) (w 0x177c0548790801b 0x1a7c0048237156e 0xa3c4ad80b50192 0x1c019856902ce))) (q (q (w 0x132c3ba878b047e 0x1f5c02183310072 0x15c2f5865700ea 0xfc40068013047e) (w 0xd437186db0d76 0x1f3c07c88d701d2 0x1fcc2b686e70c8a 0x13342df4017800e)) (q (w 0x3c1ef833b0a46 0x8dc12885df002a 0xb240aa8508801f 0x195c03a82590d52) (w 0x1f3c07c80350bd6 0x1c2b686e70c8a 0x540078768802b 0x19bc36e88070bd6)))))))) (q (q (q (q (q (q (w 0x226c01a88d70dca 0x15c3eb87cf01f2 0x1aec1f88013047e 0x1b8c37386450db6) (w 0x1dd400387f30ada 0x1d6c0068043002e 0x1fcc04e8032801b 0x1a4c3a8400d801a)) (q (w 0x6f40408122801f 0xcc00680070ad2 0x15ec25a82c28027 0xe6c0c3834f0696) (w 0x1164244848d085e 0x35400788410802 0x48c0b181370192 0x6f40198125029a))) (q (q (w 0x4c00680070ad2 0x1b9c32286570ba2 0x15a42b686e50d4e 0xc24098400f800e) (w 0x35420d89d303ce 0x1c2b481bd0246 0xc7c5618567001a 0x3e00780330b8a)) (q (w 0x4e0748ad90dcd 0x3e003856d001e 0x560368a950eb1 0x19140198ad3001a) (w 0x24003856d0dce 0xcc007807300ce 0x188c5cb8a1a801f 0x2b0c14e87870ee2)))) (q (q (q (w 0x6943c481bf1016 0xd5454a8b91033e 0x3c3aa807511ae 0x1b9c2f586450cae) (w 0x3e003800d0ada 0x15b437386450029 0xcea00ac007001a 0x1340a684891296)) (q (w 0x48c0908459061a 0x22442b387cb147a 0x2e4401983c916ca 0x15a40de806d0e9e) (w 0x1a9c33786e70c8a 0x1c006856d0dca 0x1d4200ac00f002a 0x15b400a80970266))) (q (q (w 0x18aa007c00f000e 0x12941ef835301ce 0x28450383c31736 0x1dc434e82d7172e) (w 0xa7419b8b610c46 0x2a5403781a5037e 0x8fc03a88d706aa 0x195c36d80330eaa)) (q (w 0x201c37385eb0c8a 0x1c006856d0dba 0x4c090400f801e 0x342b481bd0ada) (w 0xcc0078167000e 0x15b418286e68027 0x7240bc8007001a 0x494026805f12d6))))) (q (q (q (q (w 0x4040b38569037a 0x15b437380090c3a 0x32406a8007001a 0x4e00780130066) (w 0x13c4188459098d 0x1d640908949016a 0x9cc54a80e901f2 0x15a40de823f04ea)) (q (w 0x1b9c2f586450066 0x4c2b686db0fae 0x11fc4348007001a 0x3e0098033001e) (w 0x4e0038b0f0019 0x561988049001d 0x47a009c0130f2d 0x159c54087cb01ba))) (q (q (w 0x5941e48b651122 0xcc0098015001e 0x111415b807e802f 0xee41af811f0602) (w 0x1f2c00b847302de 0x15b436e80151502 0x2d944488567001a 0x1c01980130792)) (q (w 0x1b9c3228b91001e 0x1f2a00bc0070ada 0x5c009800713f6 0x15b437386451722) (w 0x31404a4013800e 0x23ac01d87cf01f2 0xcc08382750f7a 0x1b6c3eb85eb0c3a)))) (q (q (q (w 0x1b9c3228355047e 0x25c003800d0ada 0x1c00a800f058a 0xee43c540158026) (w 0x1e7400a800f0066 0x11c405d8ba2801f 0xd544a987cf0656 0x1b74403864504ea)) (q (w 0x1b9c2f58175047e 0x1c00682d70ada 0x36009800f0eea 0x19bc36d87d7058d) (w 0x343c0400f8dca 0x15ca003c007170a 0xc2006c1a70616 0x6340f4801d05b2))) (q (q (w 0x86c1e4801f01be 0x96c45c4013800e 0x1c10387a0802b 0x7601686e6802f) (w 0xbc48f401f8ad6 0x1c15e82288063 0xd602e89228067 0xc8427a803d0699)) (q (w 0x1c2b282f90052 0xb8407282ac8053 0xce2b280328073 0x215c00b817b07cd) (w 0x1c22a80e5040e 0x1c22a80e50022 0x105456740118f3a 0xb640ed835f0012)))))) (q (q (q (q (w 0x4c12e83390436 0x75439180df03d2 0x3f43c08007031a 0x139433187968027) (w 0x86c2b6895308b2 0x1e043cd80070022 0x15d439180fd0026 0x64406981b48027)) (q (w 0x1b9c0168754802f 0x4c3c5402d8ade 0x4c0c787808027 0x1c00b4013800e) (w 0xee1b289fe802f 0x4e3cd80fd0025 0xbb201ec46b0ff9 0x29c14f8603014a))) (q (q (w 0x1fac01e84310852 0x4a021c58708d6 0xbcc2e740458042 0x1c8c3f0824f0672) (w 0xf2405780110b32 0xb1400980290aca 0x1163c08007008a 0x1263b383bb0ec9)) (q (w 0x1c1e4866504c5 0x304c3c4404b8b0e 0x14024805d0096 0x4400980330052) (w 0x1143c08007031e 0xb540dc803e8053 0xaf42bf858104ca 0x1d4c1468009000e)))) (q (q (w 0xcc15e8281002e 0x1c00981d5031a 0x69c50b8010802f 0x4c00287970f16) (w 0x44157875a8023 0x5c02280070026 0x187401840118052 0x1e02009c6ab0bfe)) (q (w 0xe2008c0fd0022 0x1c40dd4017800e 0x7e40f540298012 0x75c10e81b1040e) (w 0xc6003806501e6 0xc40048207062d 0x18c00703b6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3099287203109908037636),(1,16980385985),(2,2040039),(3,53),(6,118205621002281),(7,1697925784297611272),(8,1876181),(9,7159938200161711589727485351370773),(10,3578961110666462937124),(11,75264229413131197550698680),(12,1098996520873697413),(13,6789145001034830217362),(14,207266062540825),(15,8120705049),(16,16710631448),(17,1072093856089241525922761539609),(18,40546159957508599751792619730750316596),(19,1121514519010779269),(20,574473698252184782317181517864),(21,9798975495),(22,1008911877768216601),(23,732890728321081540612563591189),(24,633901773675261370293539774504),(25,136904567349288),(26,328798509677723673),(27,16711688264),(29,4021840617514879008812),(30,549492485215715360),(32,609131486028015899737309896756),(33,4612149942520556036128),(35,9298167936027263213632),(40,15090697706924220350489),(42,118211795427452),(44,180754056774254434499455762441),(45,2693517391279912386577),(48,80274080735272),(49,8560257638483815964807),(52,12886147193),(53,6789122479187865673780),(61,110511187370024),(62,1013432526134952140),(65,9335115477818054836264),(66,58491711515687968375442797543110680598),(67,255044967938407666813833125905),(68,64986551926765506207490088),(70,4612235513113841639501),(77,136902151184436),(85,114861087508187283341484109),(88,693273625967052098187840192537),(89,1040457423105220809),(91,1711436583985127484),(95,10330559509787341668357),(97,463924093235306528),(101,84122639949876),(103,10000318516),(104,14093875478897468325932),(107,10268876852),(109,84122639835188),(114,14295408692),(119,138552692973661),(122,1945611670383091744),(123,31132976062802202133209109),(126,87),(129,14093875478897468268588),(132,7933005276386017091624),(133,833201118925619224),(136,7221164292126739657098875619541028),(137,2089328377352173543854213888679956),(141,6510215193),(150,589888),(151,9334921797192131969076),(160,8120967233),(167,12953264180),(171,4807287633930326614270158079295513),(172,115465624975075979928346632),(173,8121073689),(174,9298113859840010592280),(184,567654128889528428613198018008348772122668),(187,3984960646211441106985),(190,13134536697924534214661),(193,1121522215726293032),(194,1035883993683623959),(197,90718635196456),(198,125905154768936),(199,123709488275508),(202,945819136932391734857576071212),(204,1153058410315161640),(217,9002857885867223318580),(219,9002857885867223187508),(224,9002857882567748780084),(229,846777896022474804),(230,16980549684),(231,16443416628),(232,6896328775944088573362408406745108),(234,16443547700),(236,563016479042773062),(237,9002839860471919697972),(240,8117490733720175542417),(241,220455974060076),(242,106115287646248),(244,101715093651496),(253,1130506872912248884),(256,1121531560634777640),(259,16980090932),(260,9187509991233014669364),(265,8458074320261560824329414818349102),(266,37782363340203724858834988),(267,633901773675207332047424520352),(271,1022420481855488052),(273,139102516822068),(280,1736791),(281,102762089251001896586608646),(282,1032498819066385770107799896116),(284,106114751537192),(292,968384433152589977),(293,13909408037612294774806),(294,1153058408234418228),(295,1121514518138265747),(299,6896603643066257636832965005320244),(302,990910129816936500),(303,123155503390753),(304,9187523500929902125108),(305,120960574963764),(306,1112492474402897972),(307,455599717853449881056681992244),(310,67077122334767),(311,611612505554079163135789662260),(316,1139511871801598004),(317,139102516609076),(319,139100570148916),(320,136904835899432),(321,9335174023513431007433),(325,128108608659496),(328,170428396429350),(330,1121523864993734708),(332,1121523864994226360),(342,5050896935750621350584222043242548),(343,1121520016703365172),(344,128108474212392),(345,1032497607963850357529677168692),(350,136901613223976),(351,1049465172316979241),(359,37783433323410446352719904),(361,115456917039986790690521104),(364,1112490274037334068),(367,53332488495129),(368,12953559092),(374,1842040971433844782),(375,67077592113193),(379,4095636603756207259692),(383,1008923972396040257),(385,881489781532283384274107539524),(387,1013411081496887348),(392,207272371085353),(395,6936804518167793008680),(401,14906365363179219132454),(403,210015110357039),(404,623991603715478062227486310440),(406,11438017237179852587030),(416,9076811512392852299977),(418,33551012259561783586832428),(419,175926222856209),(427,224306412503116),(444,981902929958609095),(475,136901614051380),(490,1139547610023649464),(505,1753173),(523,1040453574143418566),(526,563003285909930016),(538,210015110160455),(557,8389599342),(559,1585320401255964704),(600,127242135946264256494903318),(617,886458768956150412175601197094),(621,134155117174932),(626,1040453574142926980),(627,8781690628810659381398),(652,1648378493358686257),(678,1010273924621870119213886701612),(698,8120967193),(705,563016480720429116),(731,1153060608667254972),(747,33551454981403057256972292),(750,213858904293420),(759,1040453574143418569),(764,3449113),(766,3514649),(767,3547417),(772,3547423),(777,3800245474508820127761),(782,3547433),(802,3547447),(811,3547457),(814,15385147574503101579341),(819,6308716582),(825,222657145061452),(831,3320778767723590647824),(844,12986944723789791436832),(845,1396140076492308484),(850,292756517445353489),(851,3514721),(856,1878069770868924493),(857,14056905429558061867081),(859,1265570875697807428),(861,3383655),(872,4095636594410358423596),(873,20804157465),(892,228704928890905),(919,76171514123194872280326196),(933,1121518367436087494),(958,76171514123194873689931960),(978,25636610142),(982,3416421),(986,3383607),(987,2547993),(990,25636610145),(991,3416445),(992,563003285909766176),(993,210027525423126),(1002,563000535318757408),(1003,3383679),(1005,712789),(1007,3800322039550977507336),(1011,8412152194057900466201),(1016,66524815949856),(1022,549490835948273696),(1027,3416405),(1035,40546159957512829663820024801894563925),(1045,2629943),(1052,3320765255823988736044),(1055,73752887671172174389510292),(1059,3800322039550977507350),(1063,991319),(1066,1585320401323024457),(1069,14832804046),(1089,423374103127572512),(1099,1878069770869030957),(1106,76171514222290009148883128),(1108,1711498158918287452),(1111,32644723813294625893433412),(1115,10201784453),(1118,1121531562715979828),(1120,3137847),(1143,990895282383364229),(1144,8412616123095850721344),(1147,4612235516959917572128),(1151,12101501001654058819601),(1155,115464960014082454265176137),(1156,16712114228),(1160,20804059161),(1163,20892868616200),(1169,35736678244360),(1182,60480052568105),(1184,8389320742),(1193,8389599326),(1205,79169199677481),(1217,210027525423129),(1218,1117009262330675225),(1219,4575067281746565644332),(1224,53332421550112),(1226,20803952659),(1228,414377897109954580),(1233,25636487265),(1234,27716730902),(1238,7674750854956036792453),(1241,23690199062),(1243,106390084249001693230407705),(1246,1711436584052072507),(1248,25636487227),(1249,68727597793372),(1251,210014908588079),(1254,4575283473772683313201),(1255,210027525054511),(1259,207264854622249),(1260,170427591024662),(1270,14094897806459651350560),(1271,1441220604597854240),(1273,10920936402532599889945),(1275,8389599329),(1278,1108007568553697430),(1280,1819489987478298665),(1282,2398292924906894262280),(1287,20805214233),(1289,563003286044246048),(1292,73752887671172173986431108),(1294,12987070831176427577376),(1297,222657614962764),(1301,1121522215726686392),(1303,828746454007996425),(1306,828750302635262087),(1312,9335174015816044126392),(1320,210014841978902),(1322,14020966716627682336813),(1328,563003281882955798),(1343,14020088513049064382509),(1344,1108003719927685270),(1350,1098995421161300116),(1357,175926222913561),(1371,8449622213886123122823),(1373,175926223011865),(1376,1153045214430683281),(1408,68727597793340),(1411,1013431976714641553),(1412,841836706956646873289265365012),(1421,1837521980522930254),(1425,15435948111),(1438,562985691508899862),(1439,170431214854169),(1442,1333122117772058632),(1452,8120942630),(1460,15385071002865149583433),(1475,105562780344361),(1484,14020088513049668362285),(1490,1639370194458083389),(1496,8302025743298712567953),(1500,5111771404985539376767139130613924),(1501,15101305038),(1506,1112516666678870180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2670142 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x9e201cc16100b5 0x5043cd403f800e 0x1264fb879c808b 0x36c065802b0465) (w 0x1d4a015c007016a 0x12e003871b029e 0x1c022814f0eb5 0x1462027c5750e46)) (q (w 0xa4c4e081a713da 0xb341658a010646 0xea029c6cf02be 0x27b4244848f08ba) (w 0x15e22f80b08077 0x201c3df88a904ad 0xe8c1a2405b800e 0x26dc2df89cf05a6))) (q (q (w 0x18f435186fb059a 0x2644233805b0ca2 0xa6c14f82a71426 0x161c0c6815f0faa) (w 0x87c40b405b800e 0xec2ce405f8396 0x8c35586f50dfe 0x57c2c387d5054e)) (q (w 0x1c0ea805e8047 0x1f5c32a80528077 0x288c2fa85fd0f6a 0x122442a869900ae) (w 0x2e942d0405382be 0x1b1c2fb87bf0b3a 0x122450e8a2300ae 0x1e6a02fc8550b0e)))) (q (q (q (w 0xa541f9404f809e 0xa04032c7230eea 0x192033c0070022 0x196003801109ea) (w 0x6a036c0110ee9 0x1c13c80d702c6 0x93c0d380390e1a 0x1c8c3cb8769076e)) (q (w 0x19c3ce80050042 0x1b43ed878100ca 0x1f5201cc007009e 0x1ac004406584be) (w 0x1c06b8163146a 0x1f6c397878080cf 0x843918775058a 0x11fc00880390b32))) (q (q (w 0x72a010c007009e 0xe614d8025804a 0x19cc02887b70645 0x1ae0af842d1636) (w 0x44a011c42f0045 0x1c0d3805f0026 0x191407a867e8027 0x3c408d89110d4a)) (q (w 0x10b409681a702be 0x1e5c4c88a2b057a 0xcc4096815f000a 0x443ba87db0f02) (w 0xcc409682df000e 0x15e34c805680bf 0x194c32a85f90d4e 0xe4165406f82be))))) (q (q (q (q (w 0xaf414080c300de 0x57c00881d5031a 0x19141484039800e 0x14c16586ab130e) (w 0x89c115806b00de 0x57c50289910186 0xe400381a700ba 0x17c3b480050f2e)) (q (w 0x245a01cc0110eea 0x69c02f876900ba 0xe43ad85c90332 0x1f6c3c085650f3a) (w 0x143cb80110eea 0xa0402d403982a6 0xe40088775085e 0x12a4011804f0042))) (q (q (w 0x1dd402780210072 0xb8401d40238022 0x10bc0c682810b0e 0x443ba80210072) (w 0x13c011875b0136 0x1e5c2548013000e 0x10bc02f8769000a 0x443ba80210072)) (q (w 0x4e0108153009e 0x1c00881d50049 0x9e406b801a8043 0x1c170401b800e) (w 0x9600381b28047 0x26a01cc007036d 0x1c0e0403b800e 0x14e00381ca809f)))) (q (q (q (w 0x36a02dc00701c9 0x1c484405f800e 0x1c600381cc80d7 0x752039c007039d) (w 0x1c1034075800e 0x1e6003810a80ef 0x88a03fc0071179 0x1c11a4081800e)) (q (w 0x2460038986811f 0x1f9a000c0070001 0x1c1264095800e 0x266003825c812f) (w 0x99204dc00704c1 0x1c133409d800e 0x28e00380ce8143 0x9fa052c00704dd))) (q (q (w 0x1c0c740a7800e 0x2b600382948153 0xaba057c0070559 0x1c13140b1800e) (w 0x2f6003827a8177 0xeda060c0070565 0x1c06b40c5800e 0x3260038208818f)) (q (w 0xaf2065c00705b1 0x1c0c640cd800e 0x34e003814e819f 0x79206ac00703d1) (w 0x1c09740d7800e 0x36e00381fa81b3 0x62a020c0070081 0x1c0ed40dd800e)))))) (q (q (q (q (q (w 0x386003831681bf 0x802071c007060d 0x1c19440e5800e 0x3ae003818481cf) (w 0xa2003c007005d 0x35406f82b1156e 0xfa014c0cf00ea 0x1e74067872301aa)) (q (w 0x1e6c06283d4805f 0x1e2c3918781001a 0x1f6c3ce8013005e 0x90c0b8400d80da) (w 0xc9c21a8a550a56 0x161c0d389d704e2 0x1efc37386450cae 0x15b436d87d70dba))) (q (q (w 0x2c0405b8194805f 0x1b743df854d05da 0x2de2b686db0fae 0xac26680cb09a5) (w 0x2dc21981d90cba 0x116428b8b2314aa 0x191440387bf0d76 0x1b6c4a9845b0cae)) (q (w 0x15b42c386e70dba 0x60c014879b0ed2 0x4c3c584c90952 0x35406780d30eb6) (w 0x2745dc8bc48053 0xa0403f853b014a 0x354067801100ea 0x213c01487808057)))) (q (q (q (w 0x1664036802b0f36 0xba014c723001a 0x1c8c069875b0952 0x1c340aa8a048057) (w 0x38c033804d170e 0x32412780d30eb6 0xbe00980c50f16 0x1e6c01789410f01)) (q (w 0x1c8c01481a70056 0x1e2a006c06d001a 0xa9c17b40138026 0x160c4a9845b053e) (w 0x70c0b9804e8053 0x89c0d0829b0c3a 0x15b401485830dce 0xc42d680208057))) (q (q (w 0x33c06a80830516 0x1f4272402180ea 0x2ec406388ef03c2 0x59c03b83470e1a) (w 0xbe069875b089e 0x15bc37386570042 0x4c42787810166 0x1e5c002879b0e46)) (q (w 0x3540734021801a 0x3a44fe40318022 0x17c018869b0056 0x295422c84e50016) (w 0x843ce85870f4a 0x195c32287bf0fae 0x15bc37386dd0db6 0x213c3c085670166))))) (q (q (q (q (w 0x14069879b0eb6 0x3400987970e46 0x1c0e8400b80ea 0x9c413b852b0486) (w 0x2aec4158b3e800f 0x145c28a835705da 0x12c2006c4330856 0x3c40a889110356)) (q (w 0x16407b89228043 0x2a6c4f782a70172 0xae0a887d51332 0x6940d084710bad) (w 0x260c05f8a51132a 0x17fc32280f11222 0x15bc36d87d70dce 0x5640f680068063))) (q (q (w 0x1744f9800f168a 0x201c373861d0c8a 0x1b6c3eb86bb0dba 0x2a003c1a70ade) (w 0xd045dd400f803e 0x2422c83d1160e 0xed44d680630f4a 0x8944b586ff02d6)) (q (w 0x54448888470c8a 0x3343ce81a701e2 0x28ac2b2828309ea 0x4c005800f0f36) (w 0x3c019879a803f 0x3c0d38034801f 0x3e005801f0ed2 0x1e5c00280690f35)))) (q (q (q (w 0x2c08382c5001e 0x8c5078024801f 0x191403a80cf01ae 0x2c43cd856f0dce) (w 0x7c0038030803f 0x2c4001879b0f3a 0x12a4007875b025a 0x443ba80130016)) (q (w 0x1e040088230800f 0x8c01c4007800e 0x3e06683d48017 0x31c0b3808901c5) (w 0x5043b8401181aa 0x7e022875a8027 0x216c3c48325082d 0x29fc22c850301a2))) (q (q (w 0x161c3d289c3137a 0x1b743df8099084a 0x1e1c2b786db0fae 0x1d5438e8055000e) (w 0x7e00f878d0ef6 0x7c3a880130eed 0x7e2ba879e8027 0x4a404984290839)) (q (w 0x78c3168601045e 0x26544ec814b0bba 0x193c3228609059a 0x2cf44d286ff054e) (w 0x11ac3de803d14c2 0x8e0af858701e2 0x26cc4d285f50109 0x8c00f80f108d6))))))) (q (q (q (q (q (q (w 0x15d43ae401f82be 0x1c04a801e8047 0x962ba8782803f 0x8c012801f1309) (w 0xb43c6401f8026 0x1c52009c013003e 0x5cc088401f812a 0x1dc01f808f01b6)) (q (w 0x1e7403887ad018e 0xce0a0878a805b 0x24411581f702ed 0x145c44180430cce) (w 0x11ac49e81a70186 0xce019879a806b 0xa6c3ce80470f81 0x2406e80e1007e))) (q (q (w 0x48c0a6810101fe 0x31c3aa807b0212 0x1b7201cc0790e2a 0x23c42b880a1005a) (w 0xf5c03c80390e9e 0x1c38a87570eaa 0x3ac0cf84e6805b 0x2d64188851301d2)) (q (w 0x1b9c32289a30f86 0x1d5201cc6db0fae 0xc0c2e0403d8092 0x1dc4838071084a) (w 0xe43a788f1007a 0x1b743d688070eaa 0xb42b686db0fae 0x1d5423580070eae)))) (q (q (q (w 0x8c01980130eba 0x1e0a009c0330eaa 0x4e009875305fe 0x8e06b80bd0091) (w 0x2600480dd00a5 0x8e06980230e31 0x8a004c0a30011 0x362011c0130aea)) (q (w 0x16c005402d816a 0x35c369823d00e6 0x1c742b786e70c8a 0x4c011877101a6) (w 0x8e1e480808017 0x1f5c01187bd0f39 0x25438c856d0db6 0x1c005801301a6))) (q (q (w 0x5f4000810e8047 0x1e242f7876500ba 0x2cfc2948459034a 0x1b4c4c18911132a) (w 0x17fc322877101e2 0x1f5c36e87ad0dce 0x1c3c3856d0db6 0x8c00980d30e3a)) (q (w 0x34c39140018016 0x8e2ba80130017 0x14a436e86b10425 0x11b423886d30486) (w 0x3c452882111306 0x191448886db0fae 0x2c22019c56f0dce 0x11b4019878f005a))))) (q (q (q (q (w 0x260c11e852b08e2 0x1b9c32287870da6 0x1b6c3eb86dd100e 0x1c069871d0ade) (w 0x8c009800101ae 0x1c04a800a8047 0x1c7459f80308017 0x15b4373864501a6)) (q (w 0x401180130016 0x12c012877a8003 0x1e6c00982c50002 0x17dc35180568003) (w 0x33404b4013811e 0x8e00085cf0f02 0x1ff437d859b16d1 0x22ba012c5870f4a))) (q (q (w 0x166c10a830f0702 0xb9c251829f054e 0x14143da8020805b 0xb2c47b864f0ca6) (w 0x161c1368025005a 0x2f4011402182a2 0x392012c001019a 0x31c020402d8aca)) (q (w 0x1c3c840318aca 0x273435b80508067 0x4c173815f1636 0x30c4c8806f059a) (w 0x128c3b4877505ce 0xc4391859902be 0xcc03b80a70012 0x8c3c0802d004a)))) (q (q (q (w 0x143cb8001019a 0x263c5875b0002 0x3341e480170531 0x30437c4013805a) (w 0x4c3ba80ef05ce 0x1e74391878b0f22 0x1c06980cd006e 0xf2402d8a188027)) (q (w 0x2200bc00700d6 0x55a009c0010026 0xae410b85b702d2 0x1e4417380d30e46) (w 0x18404f4023800e 0x1c341cd823902d2 0x52c47f84870116 0x23c30386690d46))) (q (q (w 0x11ac0788023084a 0x33403580a702a6 0x34c39185c90572 0x1e4417380050f2e) (w 0x1e2c3ba8007006e 0x406680131482 0xcb2004c7810012 0x2543ce87a51182)) (q (w 0x1df40038005018a 0x241bc874b08b2 0x16c54684db0102 0x216c54080e900d6) (w 0x42b283c90176 0x49c09c80ae8027 0x6438b809b018a 0x4c00b8095004e)))))) (q (q (q (q (q (w 0x24035805b0176 0xdc00380010792 0x31445b40138002 0x20fc540877d0002) (w 0x1ac02d8081002e 0xcc400083c90aca 0xa6200bc0070026 0xcc400b803b057e)) (q (w 0x2400080050026 0x2341d34013800e 0x128c12f841d010e 0xa9c14f893d0a2a) (w 0x161c13682ed0d02 0x25439080070e3e 0x1c00080050012 0x5743ce871500ca))) (q (q (w 0x4c00480c5012a 0x1ac45280070002 0x52009c0010aca 0x58c0b98b87034e) (w 0x1c8c0628249007e 0x4c0968797012a 0x1c0048001000a 0x211c51787de8027)) (q (w 0x19c382822d02c2 0x1c5c062824f018e 0x4c3a78767012a 0x1c0008009000a) (w 0x1c7c12f80348027 0x2540028721000e 0x5600380010012 0x2400282bf0159)))) (q (q (q (w 0x600383310002 0x400f8013002a 0x2c00380130012 0x3f43c0878b0012) (w 0x29c0b3801a8003 0x1e74391800101aa 0xc4401787968013 0x15b437386570002)) (q (w 0x1e043ce80090e46 0x2e05588388013 0x271c1c5846d0052 0x1eb43f8845b12a6) (w 0x195c4f786db0fae 0x1b743df8b990dce 0x4e01985870ada 0x92c13980ab0205))) (q (q (w 0x1b9c3228013028a 0x1b743df8b990f5a 0x1b6c3eb87a50b0e 0x2600480330ada) (w 0x1672008c0110001 0x59c12440138d66 0x1405680c5057e 0x1c00880010f36)) (q (w 0x1e00487810e46 0x1c8c00380d30eb5 0x262b7801d000f 0x90c44b800b0da1) (w 0x11c423682110a52 0x56c4a989110da6 0x1efc3d686e70c8a 0x161c019856d0dba))))) (q (q (q (w 0x1d6c001879d000e 0x342001c0010012 0x1efc37f859d0a06 0xbbc31e8645001a) (w 0x194a004c587167e 0x4c01585050962 0x161c019802104da 0x22005c00701e2)) (q (w 0x2616780f1167a 0x1e5c054800b0ee9 0x2c43ad8151000a 0x4007879d000e) (w 0x1e6c3c0802d0ed2 0x69c309400b8006 0x113c5608b870e1a 0x143cb80b10b8e))) (q (w 0x5442c38008801b 0x2a43ba800d0f3a 0x1c00287970066 0xc3cd80b10eb6) (w 0x3f400587810002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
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
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h27 h28 h44 h52 h56 h58 h59 h63 h64 h78 h91 h108 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u27 (R u15 Z1572 15) 27) 63)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2670142 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1109 85),(R Z2218 u108 108),Z3446⟩,⟨Z191,Z1435,Z2439,Z3696⟩,⟨Z547,Z1756,Z2753,Z3895⟩,⟨Z903,(R u37 Z1960 37),(R Z3103 u108 108),(R (R Z4129 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1169 85),(R u101 Z2320 101),Z3519⟩,⟨Z405,Z1507,(R Z2487 u108 108),Z3758⟩,⟨(R Z614 u108 108),Z1800,(R u57 Z2923 57),Z3933⟩,⟨(R u27 Z941 27),Z2022,(R (R Z3181 u58 58) u64 64),(R u27 Z941 27)⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1242 57),(R u78 Z2362 78),Z3577⟩,⟨Z475,(R u78 Z1546 78),Z2590,Z3792⟩,⟨(R u78 Z722 78),Z1845,(R u121 Z2939 121),Z4039⟩,⟨Z995,(R u57 Z2070 57),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z995⟩⟩,⟨⟨Z173,Z1326,Z2387,Z3644⟩,⟨(R u78 Z502 78),Z1658,Z2643,Z3861⟩,⟨Z797,(R u37 Z1906 37),(R u121 Z2982 121),Z4103⟩,⟨(R u21 Z1050 21),(R (R Z2143 u44 44) u58 58),Z3327,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1130 21),Z2222,Z3467⟩,⟨(R u78 Z291 78),Z1439,(R (R Z2458 u44 44) u64 64),Z3712⟩,⟨Z567,(R Z1761 u97 97),(R (R Z2777 u53 53) u56 56),Z3908⟩,⟨Z922,(R u37 Z1970 37),(R u57 Z3111 57),Z4134⟩⟩,⟨⟨Z87,Z1190,Z2332,Z3525⟩,⟨(R u65 Z440 65),Z1518,Z2541,Z3763⟩,⟨(R (R Z643 u5 5) u14 14),Z1811,(R u57 Z2927 57),Z4017⟩,⟨Z946,Z2042,Z3197,Z946⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1271 121),(R u78 Z2368 78),Z3601⟩,⟨(R u78 Z486 78),(R (R (R Z1628 u28 28) u31 31) u64 64),Z2594,Z3817⟩,⟨(R (R u15 Z748 15) u31 31),(R Z1865 u108 108),(R u121 Z2943 121),(R (R Z4046 u56 56) u120 120)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u121 Z2093 121),Z3303,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨Z177,Z1337,(R u15 Z2391 15),Z3653⟩,⟨Z512,Z1727,Z2675,Z3866⟩,⟨(R u78 Z817 78),(R u37 Z1911 37),Z3052,(R (R Z4110 u56 56) u120 120)⟩,⟨(R u85 Z1066 85),(R Z2166 u108 108),Z3337,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1142 21),(R u37 Z2284 37),Z3505⟩,⟨Z336,(R u21 Z1452 21),Z2469,Z3719⟩,⟨(R (R Z590 u28 28) u44 44),Z1773,(R (R Z2803 u117 117) u120 120),Z3922⟩,⟨Z927,(R u101 Z1987 101),(R u57 Z3124 57),(R (R Z4144 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z99 1),(R Z1206 u56 56),Z2343,Z3563⟩,⟨(R u65 Z450 65),(R u78 Z1532 78),(R (R Z2565 u52 52) u58 58),Z3776⟩,⟨(R u78 Z698 78),Z1818,(R u121 Z2931 121),Z4024⟩,⟨Z968,Z2050,Z3205,Z968⟩⟩,⟨⟨Z150,Z1305,Z2372,Z3615⟩,⟨(R u78 Z492 78),Z1637,(R (R Z2616 u52 52) u59 59),Z3825⟩,⟨(R u15 Z783 15),(R Z1870 u108 108),(R u121 Z2974 121),Z4068⟩,⟨Z1029,(R u121 Z2106 121),(R (R Z3315 u120 120) u127 127),Z1029⟩⟩,⟨⟨Z181,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R u63 (R u15 Z2402 15) 63),Z3660⟩,⟨(R u27 (R u15 Z518 15) 27),(R Z1734 u33 33),Z2682,Z3875⟩,⟨Z823,(R u101 Z1934 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4115⟩,⟨(R u21 Z1080 21),Z2170,Z3412,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1158 85),(R u101 Z2311 101),Z3512⟩,⟨Z401,(R u85 Z1490 85),(R Z2483 u108 108),Z3746⟩,⟨Z599,Z1796,(R (R Z2829 u53 53) u56 56),Z3929⟩,⟨(R Z931 u81 81),(R u101 Z2000 101),Z3158,Z4152⟩⟩,⟨⟨(R u1 Z104 1),Z1225,Z2356,Z3570⟩,⟨Z463,(R u78 Z1542 78),Z2583,Z3783⟩,⟨(R u78 Z713 78),(R Z1841 u52 52),(R u121 Z2935 121),Z4031⟩,⟨(R (R Z983 u81 81) u91 91),(R Z2060 u120 120),Z3209,(R (R Z983 u81 81) u91 91)⟩⟩,⟨⟨Z159,(R (R Z1314 u28 28) u58 58),Z2382,Z3620⟩,⟨(R u78 Z498 78),Z1651,Z2636,Z3854⟩,⟨(R u15 Z787 15),(R u101 Z1889 101),(R u121 Z2978 121),Z4072⟩,⟨Z1040,Z2135,Z3321,Z1040⟩⟩,⟨⟨Z186,Z1431,(R (R Z2432 u79 79) u127 127),Z3666⟩,⟨(R u27 (R u15 Z524 15) 27),Z1752,Z2689,Z3881⟩,⟨Z897,(R u101 Z1939 101),(R Z3099 u108 108),Z4122⟩,⟨(R u85 Z1103 85),(R (R Z2195 u44 44) u59 59),Z3434,(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1111 85),(R Z2219 u108 108),Z3449⟩,⟨(R u78 Z284 78),Z1436,Z2450,Z3707⟩,⟨(R (R Z559 u79 79) u91 91),Z1757,Z2770,Z3900⟩,⟨(R Z906 u17 17),(R u37 Z1961 37),(R Z3104 u108 108),Z4130⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1171 85),Z2325,Z3521⟩,⟨(R u1 Z408 1),Z1511,(R u57 Z2490 57),Z3759⟩,⟨(R Z615 u108 108),Z1801,(R u57 Z2924 57),(R (R Z3936 u56 56) u120 120)⟩,⟨Z943,Z2026,(R Z3183 u58 58),Z943⟩⟩,⟨⟨(R u65 Z126 65),(R u57 (R u27 Z1248 27) 57),(R u78 Z2365 78),Z3578⟩,⟨Z479,(R (R (R Z1605 u79 79) u91 91) u127 127),Z2591,Z3810⟩,⟨(R u78 Z723 78),Z1851,(R u121 Z2940 121),Z4040⟩,⟨(R (R Z1011 u28 28) u52 52),(R u57 Z2074 57),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨Z174,Z1328,(R u63 Z2388 63),Z3645⟩,⟨(R u78 Z503 78),Z1712,Z2644,Z3862⟩,⟨(R u78 Z814 78),(R u37 Z1907 37),(R u121 Z3027 121),Z4104⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2152,Z3328,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1132 21),Z2276,Z3488⟩,⟨Z300,Z1440,(R Z2459 u64 64),Z3713⟩,⟨Z576,(R Z1763 u97 97),Z2796,Z3909⟩,⟨Z923,(R u37 Z1972 37),(R u57 Z3112 57),(R (R Z4137 u56 56) u120 120)⟩⟩,⟨⟨Z88,Z1193,Z2335,Z3540⟩,⟨(R u65 Z443 65),(R Z1524 u14 14),Z2560,Z3764⟩,⟨(R u78 Z650 78),(R Z1813 u97 97),(R u57 Z2928 57),Z4019⟩,⟨(R u27 Z954 27),Z2044,Z3198,(R u27 Z954 27)⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1280 121),Z2369,Z3604⟩,⟨Z488,(R (R (R Z1629 u28 28) u31 31) u64 64),Z2607,Z3820⟩,⟨(R (R u15 Z749 15) u31 31),(R Z1866 u108 108),(R u121 Z2944 121),Z4047⟩,⟨Z1017,(R u121 Z2096 121),Z3306,Z1017⟩⟩,⟨⟨Z178,Z1338,(R u63 (R u15 Z2392 15) 63),Z3654⟩,⟨(R u15 Z513 15),Z1728,Z2676,Z3868⟩,⟨(R u78 Z818 78),(R u37 Z1913 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4111⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2167 u108 108),Z3339,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1154 u31 31),(R u37 Z2285 37),Z3508⟩,⟨Z363,(R u21 Z1456 21),Z2471,Z3722⟩,⟨(R (R Z591 u28 28) u44 44),Z1775,Z2806,Z3923⟩,⟨Z928,(R u101 Z1995 101),(R u121 Z3137 121),Z4145⟩⟩,⟨⟨(R u1 Z100 1),Z1213,Z2346,Z3564⟩,⟨Z455,Z1533,(R (R Z2567 u52 52) u58 58),Z3778⟩,⟨(R u78 Z700 78),Z1819,(R u121 Z2932 121),Z4025⟩,⟨Z969,Z2052,Z3206,Z969⟩⟩,⟨⟨Z155,(R (R Z1310 u28 28) u58 58),(R u78 Z2373 78),Z3616⟩,⟨Z495,Z1644,(R (R Z2618 u52 52) u59 59),Z3830⟩,⟨(R u15 Z784 15),(R u37 Z1873 37),(R u121 Z2975 121),Z4069⟩,⟨Z1037,(R u121 Z2109 121),Z3317,Z1037⟩⟩,⟨⟨Z182,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2409,Z3661⟩,⟨(R u15 Z519 15),Z1749,Z2683,Z3876⟩,⟨Z883,(R u101 Z1936 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4117⟩,⟨(R u21 Z1081 21),(R (R Z2191 u44 44) u59 59),Z3417,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1159 85),(R u101 Z2313 101),Z3514⟩,⟨Z402,Z1500,(R Z2484 u108 108),Z3747⟩,⟨Z603,Z1797,Z2851,Z3930⟩,⟨(R Z932 u81 81),Z2011,Z3178,(R (R Z4162 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1230 u120 120),Z2358,Z3572⟩,⟨Z469,(R u78 Z1543 78),Z2586,Z3784⟩,⟨(R u78 Z718 78),(R (R Z1842 u44 44) u52 52),(R u121 Z2936 121),Z4032⟩,⟨(R (R Z988 u81 81) u91 91),(R Z2061 u120 120),Z3210,(R (R Z988 u81 81) u91 91)⟩⟩,⟨⟨Z160,Z1316,Z2383,Z3632⟩,⟨Z499,Z1653,Z2639,Z3858⟩,⟨Z794,(R u101 Z1891 101),(R u121 Z2979 121),(R (R Z4075 u56 56) u120 120)⟩,⟨Z1041,(R (R Z2138 u44 44) u58 58),Z3322,Z1041⟩⟩,⟨⟨Z187,Z1432,(R (R Z2433 u79 79) u127 127),Z3668⟩,⟨(R u27 (R u15 Z529 15) 27),Z1753,Z2693,Z3882⟩,⟨Z898,(R u101 Z1941 101),Z3100,Z4124⟩,⟨(R u85 Z1106 85),(R Z2196 u59 59),Z3436,(R u85 Z1106 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1112 85),(R Z2220 u108 108),Z3460⟩,⟨(R u78 Z287 78),Z1437,(R (R Z2456 u44 44) u64 64),Z3708⟩,⟨(R (R Z564 u79 79) u91 91),Z1758,Z2771,Z3906⟩,⟨(R Z908 u17 17),(R u37 Z1962 37),Z3105,Z4131⟩⟩,⟨⟨(R u65 Z70 65),Z1182,Z2329,Z3522⟩,⟨(R u1 Z417 1),Z1513,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3760⟩,⟨(R Z616 u108 108),Z1808,(R u57 Z2925 57),Z3937⟩,⟨(R u27 Z944 27),Z2029,Z3186,(R u27 Z944 27)⟩⟩,⟨⟨(R u65 Z127 65),(R u57 (R u27 Z1251 27) 57),Z2366,Z3579⟩,⟨(R Z481 u14 14),Z1606,Z2592,Z3813⟩,⟨(R u15 Z731 15),Z1856,(R u121 Z2941 121),Z4041⟩,⟨(R (R Z1013 u28 28) u52 52),(R u57 Z2076 57),(R u63 (R (R Z3237 u31 31) u59 59) 63),(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨Z175,Z1335,(R u15 Z2389 15),Z3651⟩,⟨(R u78 Z504 78),Z1723,Z2645,Z3863⟩,⟨(R u78 Z815 78),(R u37 Z1908 37),(R u121 Z3028 121),Z4105⟩,⟨(R u85 Z1060 85),(R Z2164 u108 108),Z3331,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1133 21),(R u37 Z2278 37),Z3489⟩,⟨(R Z323 u5 5),(R Z1441 u91 91),(R (R Z2460 u44 44) u64 64),Z3715⟩,⟨(R (R Z588 u28 28) u44 44),Z1765,Z2797,(R (R Z3914 u56 56) u120 120)⟩,⟨Z924,(R u101 Z1985 101),(R u63 (R u57 Z3117 57) 63),Z4138⟩⟩,⟨⟨(R u1 Z91 1),Z1199,Z2340,Z3545⟩,⟨(R u65 Z446 65),(R Z1525 u14 14),(R (R Z2562 u52 52) u58 58),Z3774⟩,⟨(R u78 Z651 78),(R Z1814 u97 97),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4022⟩,⟨(R u27 Z956 27),Z2046,Z3199,(R u27 Z956 27)⟩⟩,⟨⟨Z141,(R (R Z1282 u81 81) u91 91),(R u78 Z2370 78),Z3613⟩,⟨Z489,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2613,Z3823⟩,⟨Z777,(R Z1868 u108 108),(R u121 Z2945 121),Z4048⟩,⟨Z1020,(R u121 Z2100 121),Z3309,Z1020⟩⟩,⟨⟨Z179,Z1339,(R u63 (R u15 Z2398 15) 63),Z3656⟩,⟨(R u27 Z515 27),Z1729,Z2677,Z3873⟩,⟨(R u78 Z819 78),(R u101 Z1932 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4112⟩,⟨(R u21 Z1077 21),Z2168,Z3341,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1156 85),(R u101 Z2304 101),Z3509⟩,⟨Z372,(R u85 Z1481 85),Z2477,Z3724⟩,⟨Z594,(R Z1787 u33 33),(R u63 Z2823 63),Z3925⟩,⟨Z929,(R u101 Z1996 101),(R u121 Z3138 121),Z4146⟩⟩,⟨⟨(R u1 Z102 1),Z1216,(R Z2353 u14 14),Z3566⟩,⟨Z459,(R u78 Z1538 78),Z2579,Z3780⟩,⟨(R u78 Z709 78),Z1822,(R u121 Z2933 121),Z4026⟩,⟨Z972,Z2055,Z3207,Z972⟩⟩,⟨⟨Z156,(R (R Z1311 u28 28) u58 58),(R u78 Z2374 78),Z3618⟩,⟨(R u78 Z496 78),Z1647,(R (R Z2619 u52 52) u59 59),Z3833⟩,⟨(R u15 Z785 15),(R u37 Z1879 37),(R u121 Z2976 121),Z4070⟩,⟨Z1038,(R Z2112 u97 97),Z3318,Z1038⟩⟩,⟨⟨Z184,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2413,Z3663⟩,⟨(R u27 Z520 27),Z1750,Z2687,Z3879⟩,⟨Z894,(R u101 Z1937 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z4120 u56 56) u120 120)⟩,⟨(R u21 Z1083 21),(R (R Z2193 u44 44) u59 59),Z3432,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1167 85),(R u101 Z2316 101),Z3515⟩,⟨Z403,Z1501,Z2485,Z3749⟩,⟨Z612,Z1798,(R (R (R Z2853 u117 117) u120 120) u127 127),Z3931⟩,⟨(R Z934 u81 81),Z2016,(R (R Z3179 u58 58) u64 64),(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z116 65),Z1235,(R u78 Z2359 78),Z3574⟩,⟨Z473,Z1544,Z2588,Z3787⟩,⟨(R u78 Z719 78),(R (R Z1843 u44 44) u52 52),(R u121 Z2937 121),Z4035⟩,⟨Z989,Z2064,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z989⟩⟩,⟨⟨Z161,Z1317,(R u63 Z2385 63),Z3635⟩,⟨Z500,Z1655,Z2641,Z3859⟩,⟨Z795,(R u101 Z1895 101),(R u121 Z2980 121),Z4076⟩,⟨(R u21 Z1044 21),(R (R Z2140 u44 44) u58 58),Z3323,(R u21 Z1044 21)⟩⟩,⟨⟨Z188,Z1433,(R (R Z2434 u79 79) u127 127),Z3670⟩,⟨(R u27 (R u15 Z531 15) 27),Z1754,(R Z2695 u120 120),Z3883⟩,⟨Z899,Z1958,(R Z3101 u108 108),Z4125⟩,⟨(R u85 Z1107 85),Z2211,Z3437,(R u85 Z1107 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1129,(R Z2221 u108 108),Z3462⟩,⟨(R u78 Z288 78),Z1438,(R Z2457 u44 44),Z3710⟩,⟨Z565,(R Z1760 u97 97),(R (R Z2776 u53 53) u56 56),Z3907⟩,⟨Z920,(R u37 Z1969 37),(R u63 (R u57 Z3106 57) 63),Z4133⟩⟩,⟨⟨(R u65 Z71 65),Z1187,Z2330,Z3524⟩,⟨(R u65 Z434 65),Z1515,(R u121 Z2516 121),Z3762⟩,⟨(R Z617 u108 108),Z1810,(R u57 Z2926 57),Z3938⟩,⟨(R u27 Z945 27),(R Z2034 u56 56),Z3187,(R u27 Z945 27)⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1268 121),Z2367,Z3598⟩,⟨(R Z484 u14 14),(R (R Z1627 u28 28) u31 31),Z2593,Z3816⟩,⟨(R (R u15 Z747 15) u31 31),Z1860,(R u121 Z2942 121),Z4042⟩,⟨(R (R Z1014 u28 28) u52 52),(R u57 Z2083 57),Z3302,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨Z176,Z1336,(R u63 Z2390 63),Z3652⟩,⟨Z505,Z1726,Z2646,Z3864⟩,⟨(R u78 Z816 78),(R u37 Z1910 37),(R u121 Z3039 121),Z4107⟩,⟨(R u85 Z1062 85),(R Z2165 u108 108),Z3333,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1141 21),(R u37 Z2281 37),Z3500⟩,⟨Z333,(R Z1442 u91 91),(R (R Z2461 u44 44) u64 64),Z3716⟩,⟨(R (R Z589 u28 28) u44 44),Z1771,(R (R Z2802 u117 117) u120 120),Z3915⟩,⟨Z925,(R u101 Z1986 101),(R u63 (R u57 Z3118 57) 63),Z4139⟩⟩,⟨⟨(R u1 Z92 1),(R Z1205 u56 56),Z2341,Z3547⟩,⟨(R u65 Z449 65),Z1527,(R (R Z2563 u52 52) u58 58),Z3775⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1817 u97 97),(R u121 Z2930 121),Z4023⟩,⟨(R Z959 u17 17),Z2048,Z3204,(R Z959 u17 17)⟩⟩,⟨⟨Z149,Z1288,(R u78 Z2371 78),Z3614⟩,⟨(R u78 Z491 78),(R (R Z1632 u28 28) u64 64),(R (R Z2615 u52 52) u59 59),Z3824⟩,⟨(R u15 Z782 15),(R Z1869 u108 108),(R u121 Z2973 121),Z4067⟩,⟨Z1023,(R u121 Z2102 121),(R (R Z3314 u120 120) u127 127),Z1023⟩⟩,⟨⟨Z180,Z1340,(R u63 (R u15 Z2401 15) 63),Z3658⟩,⟨(R u15 Z517 15),Z1732,Z2681,Z3874⟩,⟨Z822,(R u101 Z1933 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4114⟩,⟨(R u21 Z1078 21),(R Z2169 u108 108),Z3388,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1157 85),(R u101 Z2310 101),Z3510⟩,⟨Z400,(R u85 Z1487 85),(R Z2482 u108 108),Z3742⟩,⟨Z597,(R Z1791 u33 33),(R u63 Z2824 63),Z3928⟩,⟨(R Z930 u81 81),(R u101 Z1998 101),(R (R Z3155 u117 117) u127 127),(R (R Z4150 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z103 1),Z1219,(R Z2354 u14 14),Z3569⟩,⟨Z462,Z1539,Z2580,Z3782⟩,⟨(R u78 Z710 78),(R (R Z1839 u44 44) u52 52),(R u121 Z2934 121),(R (R Z4030 u56 56) u120 120)⟩,⟨Z981,(R Z2058 u120 120),Z3208,Z981⟩⟩,⟨⟨Z158,(R (R Z1312 u28 28) u58 58),(R u78 Z2375 78),Z3619⟩,⟨(R u78 Z497 78),Z1648,Z2630,Z3841⟩,⟨(R u15 Z786 15),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2977 121),Z4071⟩,⟨Z1039,Z2117,Z3319,Z1039⟩⟩,⟨⟨Z185,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R (R Z2431 u79 79) u127 127),Z3665⟩,⟨(R u27 Z522 27),Z1751,Z2688,Z3880⟩,⟨Z896,(R u101 Z1938 101),Z3096,Z4121⟩,⟨(R u21 Z1085 21),(R (R Z2194 u44 44) u59 59),Z3433,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1168 85),(R u101 Z2317 101),Z3517⟩,⟨Z404,Z1504,(R Z2486 u108 108),Z3756⟩,⟨(R Z613 u108 108),Z1799,(R (R (R Z2856 u117 117) u120 120) u127 127),Z3932⟩,⟨Z936,Z2020,(R (R Z3180 u58 58) u64 64),Z4165⟩⟩,⟨⟨(R u65 Z117 65),(R u57 (R u27 Z1239 27) 57),Z2361,Z3575⟩,⟨Z474,(R u78 Z1545 78),Z2589,Z3789⟩,⟨(R u78 Z720 78),(R (R Z1844 u44 44) u52 52),(R u121 Z2938 121),Z4038⟩,⟨Z990,(R u57 Z2067 57),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z990⟩⟩,⟨⟨Z172,Z1325,(R u15 Z2386 15),Z3639⟩,⟨Z501,Z1656,Z2642,Z3860⟩,⟨Z796,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2981 121),Z4077⟩,⟨(R u21 Z1046 21),(R (R Z2141 u44 44) u58 58),Z3325,(R u21 Z1046 21)⟩⟩,⟨⟨Z190,Z1434,Z2435,Z3689⟩,⟨Z542,Z1755,(R Z2696 u120 120),Z3886⟩,⟨Z901,(R u37 Z1959 37),(R Z3102 u108 108),Z4126⟩,⟨(R u85 Z1108 85),(R Z2217 u108 108),Z3439,(R u85 Z1108 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
