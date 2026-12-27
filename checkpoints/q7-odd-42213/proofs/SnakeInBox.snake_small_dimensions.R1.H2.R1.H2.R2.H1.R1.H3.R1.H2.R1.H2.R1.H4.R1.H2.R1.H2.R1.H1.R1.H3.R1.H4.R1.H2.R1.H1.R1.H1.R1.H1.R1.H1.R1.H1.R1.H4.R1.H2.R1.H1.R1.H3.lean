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
private def s2689477 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 12080021539) (lf 548871) (lf 548871)) (lf 26940786663461) (lf 8707854109071898083468) (lf 141303956185273)) (node (node (lf 84122371432583) (lf 13422362691) (lf 84122371432583) (lf 84122371432583)) (lf 3288719401) (lf 12617996332616565440534) (lf 3293467)) (node (lf 10268876933) (lf 68723839311917) (lf 53332555735073) (lf 3457353)) (node (lf 6375612439) (lf 47834058006599) (lf 909419) (lf 3539313))) (node (node (node (lf 2483200005) (lf 15302156388) (lf 2483200005) (lf 2483200005)) (lf 128104984289417) (lf 16040845519) (lf 1711436585126035516)) (node (node (lf 9731940485) (lf 16643981379) (lf 9731940485) (lf 9731940485)) (lf 106114751766697) (lf 14967070875) (lf 3457321)) (node (lf 5838675991) (lf 12819316910) (lf 9445746397716005126304) (lf 3424597)) (node (lf 53330676293649) (lf 118211393151111) (lf 139104127590573) (lf 3416479))) (node (node (node (lf 2617319431) (lf 123156577386536) (lf 2617319431) (lf 2617319431)) (lf 1532067) (lf 123709085573321) (lf 3162371)) (node (node (lf 6493974569610265067656) (lf 126458065109076) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1387141674136125460) (lf 16980353243) (lf 3506485)) (node (lf 10330320810210796666888) (lf 9445602264933595480224) (lf 61029808365607) (lf 3408225)) (node (lf 1368227) (lf 8560226109437932765320) (lf 202317522370640) (lf 98965710602256))) (node (node (node (lf 1122313) (lf 12080472116) (lf 1122313) (lf 1122313)) (lf 3288719375) (lf 51132995625029) (lf 3293449)) (node (node (lf 1220629) (lf 136354475212896) (lf 1220629) (lf 1220629)) (lf 136902151184537) (lf 6510338127) (lf 3473729)) (node (lf 1270064576834265106) (lf 55531042086981) (lf 136904835916005) (lf 3539301)) (node (lf 1368103) (lf 1925339) (lf 2072805) (lf 98966247473176)))) (node (node (node (node (lf 1335429) (lf 548899) (lf 1335429) (lf 1335429)) (lf 10920688686960707141640) (lf 7449747535) (lf 8389615675)) (node (node (lf 110511187370119) (lf 14362001475) (lf 110511187370119) (lf 110511187370119)) (lf 35737416605737) (lf 14899929238) (lf 3490079)) (node (lf 117108257235077) (lf 11658900734477227950124) (lf 1585320401457250336) (lf 3195211)) (node (lf 1288081172622163982) (lf 56630687948871) (lf 1958123) (lf 3252619))) (node (node (node (lf 10000343173) (lf 1925283) (lf 10000343173) (lf 10000343173)) (lf 8560118005452542083208) (lf 5436465225) (lf 210014909087838)) (node (node (lf 1171471) (lf 116561655005256) (lf 1171471) (lf 1171471)) (lf 864788446912544936) (lf 68725987057755) (lf 3195179)) (node (lf 712727) (lf 175926223011888) (lf 106993846205060452603936802) (lf 3359063)) (node (lf 12953329809) (lf 44535120453701) (lf 909415) (lf 3539325))) (node (node (node (lf 4764917767) (lf 15771959336) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 114912724066449) (lf 3252619)) (node (node (lf 7674638256168252850312) (lf 138552693194836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 20804157478) (lf 139103322218701) (lf 3424567)) (node (lf 1261025489527668744) (lf 565315) (lf 1612349146651181094) (lf 3514795)) (node (lf 29139809902597) (lf 647245) (lf 202317387923504) (lf 109960827043856))) (node (node (node (lf 40134925950983) (lf 12885450816) (lf 40134925950983) (lf 40134925950983)) (lf 11142328842871013425166) (lf 1531274456545771588) (lf 3457297)) (node (node (lf 29138736029701) (lf 15772450916) (lf 29138736029701) (lf 29138736029701)) (lf 1116998273120665752) (lf 6376054863) (lf 3178821)) (node (lf 119859250946194) (lf 117111747322053) (lf 136904835915945) (lf 3457383)) (node (lf 6912548903) (lf 6241787981) (lf 1876149) (lf 109961363914776)))) (node (node (node (node (lf 1597575) (lf 13423108168) (lf 1597575) (lf 1597575)) (lf 1333091880732491784) (lf 7449862223) (lf 68727732019293)) (node (node (lf 92919001325701) (lf 15301640259) (lf 92919001325701) (lf 92919001325701)) (lf 35737416572945) (lf 6376104027) (lf 3309861)) (node (lf 7822230218758660702340) (lf 12953559221) (lf 141302345490641) (lf 3342667)) (node (lf 4362346521) (lf 98531217785703672605851654) (lf 7315693613) (lf 3449251))) (node (node (node (lf 11074117765) (lf 16912769148) (lf 11074117765) (lf 11074117765)) (lf 10994736881380318609442) (lf 53331750395977) (lf 210014909087838)) (node (node (lf 113811198713999) (lf 126457259802696) (lf 113811198713999) (lf 113811198713999)) (lf 3557187603) (lf 68725987057741) (lf 3326251)) (node (lf 83573018345606) (lf 141300197728441) (lf 59930162274341) (lf 3539287)) (node (lf 123705863905425) (lf 1477224663142154248) (lf 7449927759) (lf 3441023))) (node (node (node (lf 11208302727) (lf 12080144436) (lf 11208302727) (lf 11208302727)) (lf 7315365933) (lf 941365585509941392) (lf 3350935)) (node (node (lf 5570207763) (lf 14362173526) (lf 5570207763) (lf 5570207763)) (lf 170427658059798) (lf 16980353237) (lf 3359035)) (node (lf 101715631349911) (lf 1614019) (lf 131407277777095) (lf 3228003)) (node (lf 55528894275589) (lf 1695949) (lf 811091) (lf 125353990062096))) (node (node (node (lf 40134925950981) (lf 117660629778496) (lf 40134925950981) (lf 40134925950981)) (lf 16040468655) (lf 1531274456545656852) (lf 3277077)) (node (node (lf 10182836929063844724740) (lf 15772467302) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 12685107355) (lf 123710025162959) (lf 3162439)) (node (lf 10403094669) (lf 125907571875973) (lf 128108474212521) (lf 3342701)) (node (lf 6912532487) (lf 7315628109) (lf 3080313) (lf 125354526933016)))) (node (node (node (node (lf 1089541) (lf 14362632278) (lf 1089541) (lf 1089541)) (lf 101716705222821) (lf 14966989007) (lf 1711436586065690684)) (node (node (lf 110512261177481) (lf 876611) (lf 110512261177481) (lf 110512261177481)) (lf 91880723694654925561987088) (lf 6376087579) (lf 3326247)) (node (lf 1677910023) (lf 16980123837) (lf 141302345375905) (lf 3211601)) (node (lf 6510092321) (lf 127008023060679) (lf 68726792429645) (lf 3187075))) (node (node (node (lf 13221798021) (lf 13087604776) (lf 13221798021) (lf 13221798021)) (lf 1925293) (lf 53331750363153) (lf 141303956119745)) (node (node (lf 44533509398543) (lf 138551887888456) (lf 44533509398543) (lf 44533509398543)) (lf 33538661834789) (lf 12839492372788973043788) (lf 3375413)) (node (lf 1253401) (lf 141300197695665) (lf 13134568224772871192612) (lf 3293533)) (node (lf 319523) (lf 114912455614601) (lf 7449976913) (lf 83572547584016))) (node (node (node (lf 11208417415) (lf 117659824472116) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 5704933395) (lf 3514795)) (node (node (lf 10134659219) (lf 125359358771296) (lf 10134659219) (lf 10134659219)) (lf 101716973658265) (lf 6510338139) (lf 3350935)) (node (lf 828746454143238280) (lf 55530505183301) (lf 130857454854310) (lf 3391845)) (node (lf 125906229469349) (lf 1695939) (lf 2072825) (lf 138548129792016))) (node (node (node (lf 40134926082057) (lf 12885778496) (lf 40134926082057) (lf 40134926082057)) (lf 16040583343) (lf 1540282755446358086) (lf 3473689)) (node (node (lf 99516071190675) (lf 16644923512) (lf 99516071190675) (lf 99516071190675)) (lf 68723839311931) (lf 1843297) (lf 3342663)) (node (lf 990895282853200020) (lf 8412634141899923931268) (lf 1049465172316979368) (lf 3441009)) (node (lf 127005338427527) (lf 14027432077) (lf 3080313) (lf 136349643374616))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080930868) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 22542605918217) (lf 1695823) (lf 140754200363192)) (node (node (lf 92918464454791) (lf 13423370312) (lf 92918464454791) (lf 92918464454791)) (lf 35737416622097) (lf 122609976533143) (lf 3326235)) (node (lf 12147957909) (lf 68723570810925) (lf 1585320401457348688) (lf 3490121)) (node (lf 6375530511) (lf 56630151028807) (lf 876643) (lf 3359091))) (node (node (node (lf 4630683653) (lf 15435874339) (lf 4630683653) (lf 4630683653)) (lf 6789194545579406164104) (lf 14966972559) (lf 16980353213)) (node (node (lf 11611021453) (lf 16644595832) (lf 11611021453) (lf 11611021453)) (lf 97318390276241) (lf 122060556427418) (lf 3506473)) (node (lf 188435) (lf 1581121) (lf 1153045214564843680) (lf 3473749)) (node (lf 10805780625) (lf 127008023044231) (lf 1067481769849749676) (lf 3441021))) (node (node (node (lf 4764803079) (lf 125355600674856) (lf 4764803079) (lf 4764803079)) (lf 1925307) (lf 114912858284177) (lf 3187075)) (node (node (lf 7674566190327676371080) (lf 14227955796) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1387137825643986964) (lf 123709890928845) (lf 3522869)) (node (lf 1261025489527685140) (lf 9445602264933327044768) (lf 56631493189671) (lf 3440993)) (node (lf 1351717) (lf 1044945627757707400) (lf 202317522370608) (lf 105562780467216))) (node (node (node (lf 40133315338247) (lf 15772057652) (lf 40133315338247) (lf 40133315338247)) (lf 7449485359) (lf 51132995624981) (lf 3326217)) (node (node (lf 29138736029715) (lf 138553498501216) (lf 29138736029715) (lf 29138736029715)) (lf 136901614182553) (lf 794719) (lf 3506497)) (node (lf 12550627475) (lf 55531042021381) (lf 128108608659657) (lf 3359079)) (node (lf 3154452519) (lf 1053962173398220994) (lf 2072789) (lf 105563317338136)))) (node (node (node (node (lf 1597573) (lf 1335363) (lf 1597573) (lf 1597573)) (lf 1333091880732508196) (lf 6375989319) (lf 1007707)) (node (node (lf 110512261111943) (lf 14362894422) (lf 110512261111943) (lf 110512261111943)) (lf 3288703017) (lf 14430027926) (lf 3522847)) (node (lf 117110136316053) (lf 12953559227) (lf 1585320401323032608) (lf 3244363)) (node (lf 1288081172622131214) (lf 56630151012359) (lf 1941613) (lf 3375481))) (node (node (node (lf 11074084997) (lf 16643981347) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034123400) (lf 6510223439) (lf 25636585582)) (node (node (lf 1140973575) (lf 117661166649416) (lf 1140973575) (lf 1140973575)) (lf 797232803100295312) (lf 68725718605909) (lf 3244331)) (node (lf 5838659591) (lf 175926223011872) (lf 1876069) (lf 3408215)) (node (lf 15100813457) (lf 44535120453641) (lf 7449927727) (lf 3359103))) (node (node (node (lf 4765048839) (lf 136350717116456) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 123709085556881) (lf 3260675)) (node (node (lf 7674638256168252833928) (lf 123159664394326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 20804157462) (lf 15101305037) (lf 3473719)) (node (lf 84122774184073) (lf 581699) (lf 1612345298024710182) (lf 3539297)) (node (lf 55528894308389) (lf 647235) (lf 1007715) (lf 116557896908816))) (node (node (node (lf 40133315338245) (lf 13087801408) (lf 40133315338245) (lf 40133315338245)) (lf 11879702695) (lf 1531274456545771540) (lf 3490065)) (node (node (lf 46730922074117) (lf 136354743648356) (lf 46730922074117) (lf 46730922074117)) (lf 4094124083) (lf 778327) (lf 3227973)) (node (lf 10805797013) (lf 125907840344261) (lf 128108608430249) (lf 3506535)) (node (lf 56627600613383) (lf 7315529805) (lf 1745077) (lf 116558433779736)))) (node (node (node (node (lf 1335443) (lf 14227767331) (lf 1335443) (lf 1335443)) (lf 97318121824421) (lf 7449731087) (lf 68727731888189)) (node (node (lf 110511187370117) (lf 15302418532) (lf 110511187370117) (lf 110511187370117)) (lf 4362477609) (lf 6241869907) (lf 3211559)) (node (lf 1237015) (lf 139101174472885) (lf 141302345490593) (lf 3359055)) (node (lf 6509830169) (lf 98531217821735768159698950) (lf 8389501005) (lf 3473785))) (node (node (node (lf 13221601413) (lf 98967321215016) (lf 13221601413) (lf 13221601413)) (lf 1433773) (lf 5436448841) (lf 141304224751841)) (node (node (lf 113261375774854) (lf 13422649416) (lf 113261375774854) (lf 113261375774854)) (lf 483379) (lf 68725718556749) (lf 3457327)) (node (lf 117657945956498) (lf 106115557105825) (lf 1603340847750594628) (lf 3359067)) (node (lf 123708011454617) (lf 1477224663142137864) (lf 7449927727) (lf 3473791))) (node (node (node (lf 13355786375) (lf 13087703092) (lf 13355786375) (lf 13355786375)) (lf 11879686309) (lf 1008921229322190992) (lf 3416479)) (node (node (lf 1812127763) (lf 15772336214) (lf 1812127763) (lf 1812127763)) (lf 106115288703145) (lf 16980353229) (lf 3391803)) (node (lf 6789122479188201341064) (lf 1630403) (lf 128108608413863) (lf 3309923)) (node (lf 88253503491431971867082756) (lf 1679555) (lf 811059) (lf 126453501706256))) (node (node (node (lf 22541666230281) (lf 123158187999296) (lf 22541666230281) (lf 22541666230281)) (lf 12819226791) (lf 120960574849172) (lf 3375385)) (node (node (lf 10182981044251920580612) (lf 136354877866086) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 12819325083) (lf 123160269373654) (lf 3211591)) (node (lf 14832279693) (lf 117111747289221) (lf 136904835670185) (lf 3285391)) (node (lf 88859811084653856798556166) (lf 14027432133) (lf 3080313) (lf 126454038577176)))) (node (node (node (node (lf 1409359877) (lf 15033172003) (lf 1409359877) (lf 1409359877)) (lf 128104984289445) (lf 16040730831) (lf 1711436586065559612)) (node (node (lf 110512261243017) (lf 1925187) (lf 110512261243017) (lf 110512261243017)) (lf 106114751783081) (lf 104576584825608357357961242) (lf 3375401)) (node (lf 204823) (lf 16980091061) (lf 1153045214564942032) (lf 3277139)) (node (lf 35736342700049) (lf 118210990497927) (lf 68726792429613) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 109962437656616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433763) (lf 5436416017) (lf 141304157634752)) (node (node (lf 26940249612297) (lf 117661971955796) (lf 26940249612297) (lf 26940249612297)) (lf 33538661834773) (lf 123709890978005) (lf 3391797)) (node (lf 18143619768341) (lf 141300197630113) (lf 1603340847750348836) (lf 3342685)) (node (lf 417827) (lf 128106595147913) (lf 7449976881) (lf 9663963152))) (node (node (node (lf 13355901063) (lf 123157382692916) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 5839151123) (lf 3547567)) (node (node (lf 10403094675) (lf 126458870415456) (lf 10403094675) (lf 10403094675)) (lf 136901614280857) (lf 6510338135) (lf 3375425)) (node (lf 828750302635278472) (lf 55531042054213) (lf 1071984270166769830) (lf 3424613)) (node (lf 6641602578041397330052) (lf 1794255) (lf 2040037) (lf 10200834072))) (node (node (node (lf 79790579942186610048679940) (lf 15772155968) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040452239) (lf 1540282755446358038) (lf 3490073)) (node (node (lf 117108257235091) (lf 16912449643) (lf 117108257235091) (lf 117108257235091)) (lf 68723570860085) (lf 53332690051153) (lf 3375433)) (node (lf 990895282853200012) (lf 8412670170696942895236) (lf 1117020815994978472) (lf 3457393)) (node (lf 783718705347707014) (lf 14832738501) (lf 17249018089) (lf 138548666662936))))) (node (node (node (node (node (lf 1106053) (lf 12885426211) (lf 1106053) (lf 1106053)) (lf 26940786663433) (lf 5436465223) (lf 1024123)) (node (node (lf 110510650499207) (lf 14227767363) (lf 110510650499207) (lf 110510650499207)) (lf 4362477615) (lf 14899929286) (lf 3359007)) (node (lf 14295441557) (lf 11658630518499585720364) (lf 1585320401457348640) (lf 3539273)) (node (lf 1288047087359016974) (lf 56630687899719) (lf 1007723) (lf 3391859))) (node (node (node (lf 4630814725) (lf 15436374118) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034123428) (lf 1712209) (lf 1153060608667254972)) (node (node (lf 13758505101) (lf 16912449603) (lf 13758505101) (lf 13758505101)) (lf 106114751766673) (lf 1810525) (lf 3522857)) (node (lf 5838659603) (lf 35738221944865) (lf 1153045214430625952) (lf 3490133)) (node (lf 12953329817) (lf 8486430125394151096454) (lf 1135037413930401964) (lf 3473789))) (node (node (node (lf 1543626759) (lf 126455112319016) (lf 1543626759) (lf 1543626759)) (lf 1053944579064430754) (lf 123709085573265) (lf 3195139)) (node (node (lf 7674638247921714299016) (lf 15772319828) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1387141674136010772) (lf 139103322218709) (lf 3359031)) (node (lf 1261021641035644936) (lf 9445602263833815416992) (lf 61029808136231) (lf 3473761)) (node (lf 29140078370853) (lf 1044949476249747592) (lf 1657385143260282928) (lf 9664225296))) (node (node (node (lf 22541666164743) (lf 136351522422836) (lf 22541666164743) (lf 22541666164743)) (lf 3154436111) (lf 46734814781461) (lf 3211535)) (node (node (lf 46730922074131) (lf 126459138850916) (lf 46730922074131) (lf 46730922074131)) (lf 1116998273120764072) (lf 6376087639) (lf 3522881)) (node (lf 14698111123) (lf 97926090784102505085681668) (lf 128108608659625) (lf 3408231)) (node (lf 56628003282983) (lf 1679437) (lf 2072757) (lf 10201096216)))) (node (node (node (node (lf 1204359) (lf 1597603) (lf 1204359) (lf 1204359)) (lf 1333088032240467976) (lf 7449731143) (lf 1007675)) (node (node (lf 84122371432581) (lf 15033172035) (lf 84122371432581) (lf 84122371432581)) (lf 4362477613) (lf 122060220711062) (lf 3178789)) (node (lf 12147925125) (lf 139101174472891) (lf 123710025212113) (lf 3260747)) (node (lf 1318945) (lf 56630687883271) (lf 8389501029) (lf 3408249))) (node (node (node (lf 13221568645) (lf 16644333688) (lf 13221568645) (lf 13221568645)) (lf 8560118009301034107016) (lf 53331750412305) (lf 25636585566)) (node (node (lf 9961593105863934074886) (lf 123158724870216) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 434227) (lf 53332555767885) (lf 3260715)) (node (lf 118207768879251) (lf 175926222913568) (lf 59930162520101) (lf 3424599)) (node (lf 15101075617) (lf 1477224663142154308) (lf 909391) (lf 3383707))) (node (node (node (lf 9597689991) (lf 138549740404776) (lf 9597689991) (lf 9597689991)) (lf 4094009381) (lf 123709085524113) (lf 3293443)) (node (node (lf 1204243) (lf 125358687682646) (lf 1204243) (lf 1204243)) (lf 170427658059798) (lf 16980386013) (lf 3506487)) (node (lf 101715094462613) (lf 680003) (lf 1612349146650951718) (lf 3162467)) (node (lf 55528088969221) (lf 745551) (lf 1007699) (lf 117657408552976))) (node (node (node (lf 22541666164741) (lf 109964048269376) (lf 22541666164741) (lf 22541666164741)) (lf 12819243183) (lf 1531270608053633044) (lf 3178773)) (node (node (lf 46732801155093) (lf 138553766936676) (lf 46732801155093) (lf 46732801155093)) (lf 8254890043) (lf 778319) (lf 3293509)) (node (lf 10805797005) (lf 125908377215173) (lf 136904835899593) (lf 3539303)) (node (lf 3154436103) (lf 6241755205) (lf 2039929) (lf 117657945423896)))) (node (node (node (node (lf 1597587) (lf 14228414548) (lf 1597587) (lf 1597587)) (lf 101716705222823) (lf 100949364644900102929432590) (lf 68726792364093)) (node (node (lf 92919001391241) (lf 15435874371) (lf 92919001391241) (lf 92919001391241)) (lf 3288670225) (lf 8255152219) (lf 3227943)) (node (lf 1677910035) (lf 12953559213) (lf 141302345474257) (lf 3490127)) (node (lf 4362346513) (lf 118211393167559) (lf 8389500973) (lf 3506553))) (node (node (node (lf 11074183301) (lf 105564391079976) (lf 11074183301) (lf 11074183301)) (lf 1417379) (lf 6510223437) (lf 141304224751809)) (node (node (lf 1187857) (lf 15772221512) (lf 1187857) (lf 1187857)) (lf 417811) (lf 12839366271999406669900) (lf 3178801)) (node (lf 117657945956486) (lf 141300197728433) (lf 1603340847750594596) (lf 3178845)) (node (lf 123708011454609) (lf 114912455614661) (lf 131407344877774) (lf 3506559))) (node (node (node (lf 10134610055) (lf 109963242962996) (lf 10134610055) (lf 10134610055)) (lf 11611185293) (lf 5839167571) (lf 3449251)) (node (node (lf 3422740499) (lf 136353804124246) (lf 3422740499) (lf 3422740499)) (lf 106115288703129) (lf 1826911) (lf 3178813)) (node (lf 720660063086346376) (lf 1613893) (lf 131407143297191) (lf 3342691)) (node (lf 88255274378863047984037892) (lf 1794253) (lf 679987) (lf 15771762704))) (node (node (node (lf 40133852274697) (lf 125357211287616) (lf 40133852274697) (lf 40133852274697)) (lf 16040452263) (lf 1761367) (lf 3408153)) (node (node (lf 10182981059645083369476) (lf 138553901154406) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1548349) (lf 123160269373646) (lf 3227975)) (node (lf 846764701211852940) (lf 125908377182341) (lf 1117020816129425608) (lf 3375473)) (node (lf 127005338443943) (lf 14832771277) (lf 3080313) (lf 10201423896)))) (node (node (node (node (lf 2483101701) (lf 15033720928) (lf 2483101701) (lf 2483101701)) (lf 101716705222793) (lf 14966972615) (lf 14020088513050138345532)) (node (node (lf 7379454313395251101828) (lf 1597547) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 97318524493969) (lf 14967087323) (lf 3408169)) (node (lf 5838675991) (lf 16980091053) (lf 1013431976714698912) (lf 3375445)) (node (lf 53328528744465) (lf 127007083520135) (lf 110016824868412175078228012) (lf 3375485))) (node (node (node (lf 1105927) (lf 116559507521576) (lf 1105927) (lf 1105927)) (lf 1532079) (lf 6510223377) (lf 141304157438144)) (node (node (lf 82209907429036952849072136) (lf 123159530176596) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 33538661720085) (lf 139103322218715) (lf 3424565)) (node (lf 18143619768329) (lf 7121298999747529801888) (lf 1062977070777794724) (lf 3318163)) (node (lf 811043) (lf 1044949476249747652) (lf 7449747505) (lf 10939924496))) (node (node (node (lf 13356032135) (lf 125356405981236) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 102157552558725185994768402) (lf 3383707)) (node (node (lf 10403111059) (lf 15033262176) (lf 10403111059) (lf 10403111059)) (lf 106115288604825) (lf 6510338135) (lf 3408193)) (node (lf 828750302635262088) (lf 46734143692805) (lf 127558852591782) (lf 3457381)) (node (lf 8412490009117514285188) (lf 1925327) (lf 2040021) (lf 10939990040))) (node (node (node (lf 79791760533807327459983364) (lf 136352327729216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1450033) (lf 1540278906820018198) (lf 3522841)) (node (node (lf 12147925139) (lf 16913358972) (lf 12147925139) (lf 12147925139)) (lf 35738221977645) (lf 53332690051105) (lf 3408201)) (node (lf 990895282853150860) (lf 8412670172895966150788) (lf 1925227) (lf 3482023)) (node (lf 1035923583015338118) (lf 13758931085) (lf 17249018041) (lf 11274616867))))) (node (node (node (node (node (lf 1204357) (lf 12886237248) (lf 1204357) (lf 1204357)) (lf 26940786647049) (lf 6376005711) (lf 8389615707)) (node (node (lf 92919001325703) (lf 14228676692) (lf 92919001325703) (lf 92919001325703)) (lf 3288719377) (lf 122060220711062) (lf 3440927)) (node (lf 99516071190661) (lf 11658900736126696767532) (lf 12986944728738600452128) (lf 3162443)) (node (lf 1288081172622163990) (lf 56629748359175) (lf 1941739) (lf 3539315))) (node (node (node (lf 9463472261) (lf 1335403) (lf 9463472261) (lf 9463472261)) (lf 8560081976655523119240) (lf 53331750412361) (lf 8255299679)) (node (node (lf 13758472325) (lf 16913031292) (lf 13758472325) (lf 13758472325)) (lf 106114751733905) (lf 53332555817045) (lf 3162411)) (node (lf 188423) (lf 1441187618913386528) (lf 6913040483) (lf 3539285)) (node (lf 15100813465) (lf 1646665) (lf 1957999) (lf 3506557))) (node (node (node (lf 2617434119) (lf 11275165736) (lf 2617434119) (lf 2617434119)) (lf 3288703013) (lf 123709085556937) (lf 3227907)) (node (node (lf 7674638256168252850316) (lf 136353669906516) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 846777897163456660) (lf 15101305045) (lf 3408183)) (node (lf 1261025489527685128) (lf 1597507) (lf 1612349146651181126) (lf 3490145)) (node (lf 55528357437477) (lf 1044949476249731208) (lf 202317522141232) (lf 13087408144))) (node (node (node (lf 40133852209159) (lf 138550545711156) (lf 40133852209159) (lf 40133852209159)) (lf 7449468967) (lf 51132995510293) (lf 3244303)) (node (node (lf 46732801122323) (lf 15301697636) (lf 46732801122323) (lf 46732801122323)) (lf 1116994424494424216) (lf 778331) (lf 3547567)) (node (lf 14698373275) (lf 97926681079912863791333380) (lf 136904835915977) (lf 3424615)) (node (lf 2751782919) (lf 5436448837) (lf 1876181) (lf 13087473688)))) (node (node (node (node (lf 1335431) (lf 13422362659) (lf 1335431) (lf 1335431)) (lf 1333091880732508168) (lf 5302181903) (lf 2072701)) (node (node (lf 110510650499205) (lf 15033983072) (lf 110510650499205) (lf 110510650499205)) (lf 3288702993) (lf 1794139) (lf 3227941)) (node (lf 14295408773) (lf 16980091067) (lf 141302345490653) (lf 3293515)) (node (lf 2214797329) (lf 98530627489893313900199942) (lf 7315693645) (lf 3424633))) (node (node (node (lf 10000375941) (lf 16912449571) (lf 10000375941) (lf 10000375941)) (lf 483375) (lf 5436465169) (lf 25636487262)) (node (node (lf 113809185431687) (lf 125357748158536) (lf 113809185431687) (lf 113809185431687)) (lf 3959857203) (lf 68725987057749) (lf 3309867)) (node (lf 118207768879239) (lf 1441187618913386528) (lf 55531981545509) (lf 3490135)) (node (lf 106113677861009) (lf 1477220814650114056) (lf 909359) (lf 3408255))) (node (node (node (lf 10134560903) (lf 105565196386356) (lf 10134560903) (lf 10134560903)) (lf 7315234853) (lf 1008921229322191048) (lf 3326211)) (node (node (lf 1543675923) (lf 126458199326806) (lf 1543675923) (lf 1543675923)) (lf 20804059158) (lf 14832804045) (lf 3522871)) (node (lf 88520954929289) (lf 811075) (lf 13208364209366475784230) (lf 3195235)) (node (lf 55528894341157) (lf 12175328519692063703106) (lf 1007667) (lf 123154966773776))) (node (node (node (lf 40133852209157) (lf 116561118134336) (lf 40133852209157) (lf 40133852209157)) (lf 11879702671) (lf 12544200348022960848916) (lf 3227925)) (node (node (lf 46732801122309) (lf 15435915366) (lf 46732801122309) (lf 46732801122309)) (lf 11585104750433446281242) (lf 123710025195735) (lf 3342661)) (node (lf 12684894363) (lf 117111478853765) (lf 136904835899561) (lf 3309933)) (node (lf 6912598055) (lf 7315497029) (lf 3080313) (lf 123155503644696)))) (node (node (node (node (lf 873787397950718084) (lf 14362001443) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104984289447) (lf 14027448519) (lf 1711436586065690716)) (node (node (lf 110511187435657) (lf 15436636262) (lf 110511187435657) (lf 110511187435657)) (lf 4362477585) (lf 6376087635) (lf 3309863)) (node (lf 1677910035) (lf 139101174472877) (lf 123709890896033) (lf 3178833)) (node (lf 6509830161) (lf 127007486189767) (lf 7315497005) (lf 3539321))) (node (node (node (lf 13221666949) (lf 11274838056) (lf 13221666949) (lf 13221666949)) (lf 1532077) (lf 6510223433) (lf 141304224555201)) (node (node (lf 26939175854089) (lf 136352864600136) (lf 26939175854089) (lf 26939175854089)) (lf 1482805) (lf 12839492374438441861196) (lf 3211569)) (node (lf 117657878806662) (lf 106115288670369) (lf 1603336999258325028) (lf 3277149)) (node (lf 303139) (lf 128107132035271) (lf 131407344681134) (lf 3539327))) (node (node (node (lf 13355835527) (lf 116560312827956) (lf 13355835527) (lf 13355835527)) (lf 15906218149) (lf 6107603027) (lf 3482023)) (node (node (lf 5570224147) (lf 138552827412566) (lf 5570224147) (lf 5570224147)) (lf 136902151184565) (lf 6510338139) (lf 3326269)) (node (lf 828750302635278484) (lf 46734412161093) (lf 130857454854342) (lf 3375461)) (node (lf 99517145063557) (lf 1925325) (lf 1666398938913718322) (lf 136349106503696))) (node (node (node (lf 40134926016521) (lf 126456722931776) (lf 40134926016521) (lf 40134926016521)) (lf 12819226767) (lf 52232641470487) (lf 3424537)) (node (node (lf 10268876947) (lf 16643981419) (lf 10268876947) (lf 10268876947)) (lf 35738222026805) (lf 123160269340878) (lf 3293511)) (node (lf 990879889287708812) (lf 8412670172896167502018) (lf 1117020816129425576) (lf 3408241)) (node (lf 127004935774343) (lf 15906513101) (lf 3080313) (lf 15771828248)))) (node (node (node (node (lf 4630585349) (lf 15301640227) (lf 4630585349) (lf 4630585349)) (lf 128105521225897) (lf 16040714439) (lf 14020088513050138345532)) (node (node (lf 1155085) (lf 1925315) (lf 1155085) (lf 1155085)) (lf 106114751783057) (lf 14832853147) (lf 3424553)) (node (lf 1677910023) (lf 9298023808194401697964) (lf 1153045214564941984) (lf 3391829)) (node (lf 53330676293657) (lf 127008023109831) (lf 139104127590605) (lf 3391869))) (node (node (node (lf 1543577607) (lf 117659019165736) (lf 1543577607) (lf 1543577607)) (lf 1925295) (lf 101553310987325458780586000) (lf 141303889002688)) (node (node (lf 82209907429036952849055752) (lf 125358553464916) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1387141674136125476) (lf 15101305051) (lf 3473717)) (node (lf 18143619751945) (lf 9445602264933595545760) (lf 1892455) (lf 3375457)) (node (lf 1351843) (lf 936859236700815496) (lf 7315529777) (lf 92368640737296))) (node (node (node (lf 7305658333200028598407) (lf 126455917625396) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 1744981) (lf 3211529)) (node (node (lf 84672462880915) (lf 15772418144) (lf 84672462880915) (lf 84672462880915)) (lf 136902151184553) (lf 6510338127) (lf 3440961)) (node (lf 1269787) (lf 55530236715013) (lf 130857387475110) (lf 3506533)) (node (lf 8412526040113556504708) (lf 1794243) (lf 2039989) (lf 92369177608216))) (node (node (node (lf 79791760605864921497911300) (lf 138551351017536) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 35737416622121) (lf 1540282755446259734) (lf 3244315)) (node (node (lf 14295408787) (lf 138555109113976) (lf 14295408787) (lf 14295408787)) (lf 68723839311925) (lf 53332689952801) (lf 3424585)) (node (lf 2214813719) (lf 1630279) (lf 893035) (lf 3506545)) (node (lf 1384489) (lf 15906480269) (lf 16712016057) (lf 11275624488))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d0a480c38508f1 0xb1a481c6770f22 0x18b2482c10d03ae 0x115423d49078c0a) (w 0x185c2e684689213 0x195c3d187231217 0x14ec3ad875d0caa 0x18b2486c58d06b6)) (q (w 0x1e843ac490f8b9a 0xdf2489c7771223 0x11fa48ac5e90bd6 0x3b4160491789ba) (w 0x1ca248dc2ad1233 0x1eb4362491d8f5a 0xb2c490c673123f 0x248e07682ad0286))) (q (q (w 0x1e7a492c4e3120d 0x24a63a089278f42 0x24b6282892b8c2e 0xb22497c5990962) (w 0x1aac0ea823103c6 0x191c32186490d1a 0x18aa498c0030c82 0xbc40b449338b52)) (q (w 0xb2a49ac17702fa 0x1b3449bc62d0b9e 0x1cbc32a86590f62 0x175423d49398e5a) (w 0x24f615682ca9277 0x1154235493f8252 0x250e3d687aa9283 0x4a423e49458f3a)))) (q (q (q (w 0x13ac49c847a928f 0x121a4a4c4550252 0x1dda4a5c4f1072a 0x170430b894d924e) (w 0x47608e8916929f 0x20d248bc5cb0c61 0x18ba4a8c87d05c6 0x23fa4a9c65d0f56)) (q (w 0x21ca4aac5df0bca 0x21fa4abc6350c66 0x255e4ab88e30c72 0x256616c82d51069) (w 0x1e2a4adc5270a8d 0x25762f987ab0f5a 0x257e32a878f0be9 0x1eb438e49618e86))) (q (q (w 0x1b724b2c72912c7 0xb844a849678f42 0x180a4b5c60312d3 0xb74425496d85be) (w 0x1cfa4a8c95112d2 0x14244b4c7ab0f5a 0x25c64b2846c92df 0x1e0e32e87830bad)) (q (w 0x25ce16c82db1095 0x1b6c32e87ab0c59 0x25de3c886bc92eb 0x14da4bcc5730c05) (w 0x1e8438f497b8ba2 0x15724bfc74112fb 0x1d243a349818732 0x14244c1c6e30e8f))))) (q (q (q (q (w 0x261e4b386ba930b 0x262632986bb0585 0x1fe24c5c3990915 0x25443ef87e305be) (w 0x263e3028628931b 0xb0a4c8c7910e41 0x264e39286590d82 0x11e44cac5cd0c51)) (q (w 0x194c3a0850a932f 0x25bc31649998e3e 0x1f7c16987e29337 0x1e342fa499d92b2) (w 0x1c7c4d0c653133f 0x18aa4d2c46d1347 0xb8c43249a78c0a 0xcba4b9c9731066))) (q (q (w 0xe6c24349a98dba 0x26b63d686da9357 0xcb44d7c95f0dbd 0x197436d832c9363) (w 0x26d631589b38f56 0xb244dbc91f0db5 0x25dc16249b9865a 0x912193c3270dbe)) (q (w 0x268435d49bb8542 0x6c4d0c2ad0586 0x99416449bd803a 0x26fe1b4847284cb) (w 0xb0a4e0c6c50591 0x1eb43ba49c3855a 0x219a4e3c763138b 0x18aa4e4c5df0bb2)))) (q (q (q (w 0x178c46349cb8b9e 0x20ca4e7c5d9139b 0x25664ac884f05ba 0x1c3a4b0c9610a11) (w 0x8c41e786af0e7a 0x274e2ef885493a3 0x104c4cb49d5916e 0xe6c00b440f881e)) (q (w 0x8c432886b08827 0x1aec3d0878c8d63 0x275e0d2815a932f 0x14da4ecc90f08f1) (w 0x136c28449db8ba6 0x277e4c2832c93bb 0x18ba4f0c969120d 0xfcc1e249e38b52))) (q (q (w 0x94c12249e58786 0x27a63d086ba93cf 0x228e41688a3002d 0x1c8a4c9c99308d9) (w 0x11b44f5c75d0efa 0x26b43d549ed8a6e 0x27be4d9862e935b 0x18142c685a9129d)) (q (w 0x26664cc847093e3 0x1fea4f9c7490e49 0x6cc42749f5895e 0xd4c20949f790b6) (w 0x22f40d9886e8827 0x232c0d9887093f3 0x69c0d2887293f7 0x6fc0e0822893fb)))))) (q (q (q (q (q (w 0x28063c8878e93ff 0x69c0aa4a038dbe 0x281e0d3815a940b 0x1d5c504c7ad0ec5) (w 0x2836305862c9417 0x5a507c5cf0c59 0x17542364a1181ee 0x1abe35782309427)) (q (w 0x171c4e2c9c50f55 0x18aa50bc62f142b 0x7dc1154a19938a 0x195c3c94a1b8ad6) (w 0x195e2e3877b0be2 0x18ba50ec1650945 0x26cc4994a1f8b4e 0x288e487847a9443))) (q (q (w 0x28960d2810302b9 0x289e0d283190689 0x28a61cf83971155 0x1e8a515c9b70655) (w 0x1e443d1497792ee 0x28be4bb861a945b 0xc9e0e58293064d 0xcaa518c5dd1151)) (q (w 0x28ce35d86530dba 0x4045084a358582 0x28de04b81549423 0x57251cc6050c35) (w 0x25c0ad4a3b80c2 0x28fe3028618947b 0x1862519ca33057d 0x247c3ce4a41928a)))) (q (q (q (w 0x19743d589249487 0x186c52182c8948b 0x1eac4834a438c0a 0x19744e04a478cba) (w 0x284650881569383 0x1e7a515ca2b0591 0x1e8434e496792ce 0x292610586bb8d76)) (q (w 0x1b7a525c10102b9 0x11e2526c69f0f22 0x19743948a4f89b6 0x1ec439789d88e53) (w 0x1b2436686550cb2 0x1cb24ecc4db0592 0x294e3d88a518f22 0x17543168a5588f2))) (q (q (w 0x276626d89d90b9e 0x1bfa52bc1990659 0x296e3a18a598f22 0x1ec4364c7910d91) (w 0x297e31682c914bb 0x191a530c1290599 0xc3558a638f12 0x1a7e3c8869e94cb)) (q (w 0x298c3854a678ef2 0x140a531c3cf0006 0x24a430d492b9256 0xafa534c50b1253) (w 0x1e243854a6b855a 0x29be2e5853494db 0x1bea538c7290e39 0x174c1644a739382))))) (q (q (q (q (w 0x29de15682c894eb 0x142253cc0a50185 0xc741224a7b89c6 0x72c29b430f861e) (w 0x29f64b4862c863b 0x266e0cc84e31335 0x14ca327c6510c9d 0x1d6423486518ba2)) (q (w 0x1e723acc6530e3e 0x7040fd4a7f948a 0x2a0e3d789249503 0x2a163da87470a05) (w 0x1cba543c92509c6 0x2a2e3668a898e92 0x241a546c1cb0415 0x11e439686550f62))) (q (q (w 0x1cb2547c4db0e5b 0x1354483472d88aa 0x2a4e32e87ab1523 0x29da54ac6050c2d) (w 0x138c52f4a9783c2 0x2a6e271862c9533 0x14ea54cc6051531 0x29fc3fd4a9d8396)) (q (w 0x163430b4a9f8bb2 0x12bc3028a9f1543 0x17643fd85db0fe2 0x21b254fc5dd0fd6) (w 0x28d2551c87506b6 0x3b4156819f05fe 0x2a9e21b850a954b 0x7ea494c9290a09)))) (q (q (q (w 0x18620fdc26b042a 0x2a2c1664aa992ce 0x2aae2ca86189517 0x1a8c556c7490e05) (w 0x2ac62dd8618955f 0x2a6233ec65b0cf9 0x2ad642b8ab3855a 0xec255bc1e11565)) (q (w 0x10f42844ab980f2 0x2af60cf832c9577 0x217255fc35b08d1 0x26443d14ac18bb6) (w 0x186c2e6846a9587 0x195432c87a30e4a 0xa35ec6bd0d82 0x11aa323c6490c8e))) (q (q (w 0x1e8c2ea86550e42 0x192635e861b0582 0x195616185d508d5 0x1412390c35b075d) (w 0x1634457472589c6 0x2b1e2e782cc958b 0x2172564c079075d 0x185a565c85506b6)) (q (w 0x196c3524acd87de 0x2b3e32d86ce8d4b 0x7d41224ad18592 0x2b562c6885c95a7) (w 0xec256bc5bb0c55 0x2b6e03c8ad9886e 0x2a1a56ec0ed1385 0x196c3614adf886e))))))) (q (q (q (q (q (q (w 0x2b8e3938add15c3 0x2b961b1835d115d 0xeb2532ca650461 0x1e7c21b86530dfa) (w 0x215456a8acb0c2e 0xdfc2ed8ab715cf 0x2ade25783990c0a 0x142a573c4af15cd)) (q (w 0x1af41604ae994b6 0x10dc1d646bd8b9e 0x1aae355823095d7 0x2bb630b8ac308d5) (w 0x2bbe23585cd0c2d 0xf3a578c5cb0a65 0x177c55b470b8e16 0x11a42e6861a956f))) (q (q (w 0x194e329871f0f3e 0x1d1438fc77d0ef5 0x1e7e28585c90ef7 0xd6c2858a5b0759) (w 0xd6c1d64af3886e 0x1bf257bc43715eb 0xa4c5464af99222 0x2bf655683ac95f7)) (q (w 0x1b942e4865b0f01 0x3b4161465b887a 0x2c0608d892295ff 0x1c02581c5cd0c55) (w 0x2c1633c87018efa 0x29ce57a82ad14e5 0x1eac583ca0f0591 0x2c0232ec65d0d8a)))) (q (q (q (w 0x10f43e446c58326 0x2840be4b09886e 0x1e403a87be9617 0x2c3e08d82ce961b) (w 0x2c461678921028d 0x190632186410005 0x176c4e48a7311d9 0x22e421b81e106fe)) (q (w 0x72c47646438732 0x190a539c5db1392 0xb3a321cab70bb2 0x11f439786590d9a) (w 0x11540f0837f0242 0x196632188d7153e 0x2b7423e891d0d71 0x1a8254fc4550242))) (q (q (w 0x11545274ab78efa 0x2a2e545847c9627 0x2162396c4db0e59 0x27642ef81e11566) (w 0x2a3a4ecc1e106fe 0x2bfa547c45506fe 0x196258ac1b70376 0x51a321c64313b2)) (q (w 0x1e4433b4659823e 0x7ea4ecc6df0cef 0x136c49c41fb8382 0x190e2ec8642962f) (w 0x14124ecc9d9028d 0x72c1064b1989b6 0x78455a88c89637 0x17742ef85d90c86))))) (q (q (q (q (w 0x2ad62e7861a8c87 0x18721bac37508e5 0x294227461d8c0a 0x142a58ec0c10192) (w 0xab452f49839306 0x1df43658a76963f 0x1a6a350cafb0d42 0x25244374b218f5a)) (q (w 0x1b345304b2390e2 0xab4589872f0e92 0x298617186028e5f 0xb8442686a110fd) (w 0x154c0f0860305c6 0x176c47689c90c86 0x44c50845538bb2 0x1b3428482cd031a))) (q (q (w 0x1c0c3c887490e86 0x78421b8af50dfe 0x1741a9837f0382 0x232445c85fd055a) (w 0x17642ed88ed0bba 0x2724321839909c6 0x44c16645538aa6 0x1cbc46b464382ae)) (q (w 0x17642ee88c90aa6 0x154e1bf81e11392 0xab42a981e11531 0x1d0e1ad831c8e5f) (w 0x28462ca83030c31 0x572178c2f1063d 0x2c4e171831f8136 0xdfc30285db15cd)))) (q (q (q (w 0x177442b4ae78bbe 0xe642ef8ae7164b 0x2a82573c72f0aa6 0x2a3c2a94b278f4e) (w 0x2b9c42c85dd10ae 0x9122a9c5df0e5e 0x170a185c30b062a 0xa0418ac629138a)) (q (w 0x26dc167472f8b5e 0xd542394a8f865a 0x2ca620b851c95cf 0xcaa595c6a50415) (w 0x13ac3164b2d831a 0x2cc62e98534965f 0x1b0c3ad8b338586 0x1ea43d186e70f22))) (q (q (w 0x174c23382c28d87 0x1d5c30b85350a76 0x16340e5879d0d72 0x2cde03c820e966b) (w 0x18a250cca190b85 0x28543144b398b52 0x2cee3c887b0942b 0x1d6a59ec5610ab9)) (q (w 0x14ec30c8b3f945a 0x2d0e27884849683 0x185a5a2c4ef0909 0x2d262998b478b96) (w 0x2596484896508d5 0x5025a5c1ad0689 0x70c1634141960a 0x2d3e20f85b6969b)))))) (q (q (q (q (q (w 0x2d462d885b313a1 0x170c3bcc7910ef1 0x1ec43154b538ece 0x15225aac7670f22) (w 0x149c2d4858d16a6 0x2d5e275890696a7 0x1ec43658ac70c61 0x1d9c3b487910efa)) (q (w 0x2d6648985c2958f 0x170a5adc5a90a8d 0x172c2a34b5d8b52 0x174c36782d096bf) (w 0x2b1c3db85490dce 0x1b3e09484eb16ae 0x2b1e26484470a49 0x187e2378ac30c3d))) (q (q (w 0x14ca3adc7910eb5 0x2cec3b349eb93d6 0x1eae4b187aa9677 0x1da24b1c6051429) (w 0x12fc28f47698efa 0x2c843b14a1589de 0x2c860498a4a8ec7 0x157a5b0c58d0c31)) (q (w 0x16345a04b6386fe 0x13ac46b4b4186b6 0x2d9e4e285c896cb 0x55a3aec77d0eb9) (w 0x11ca5b4c15b0052 0x40c1634b6b894a 0x1bfe3bc86fe96db 0x1dc21d83b30b92)))) (q (q (q (w 0xd0e135834296df 0x17bc30d8a2d0f1d 0x1e2a5b8c605145b 0x294c4844b73923a) (w 0x2dde4ae890696eb 0x2de6014802b058d 0x23025a6c0e11699 0x9b44f34b7b8b52)) (q (w 0x13ac5ba8b5693cf 0x14c2ae4b758252 0x1d243ca85ee96fb 0x2dfe1d887038e06) (w 0x258a5c0cb730bdd 0x25342e44b838b52 0x10ec1d94b858c2e 0x2e261fb8524970f))) (q (q (w 0x121a327c64f0005 0x18145c24b8b89de 0xeca5c7c43b171b 0x16a43674b9180ee) (w 0x2e4e29385488d9f 0xf125cac78b0bdd 0x1de43c74b97873a 0x1c00281368ef3)) (q (w 0x1b9637386e4826f 0x11ea3c7c43b0b91 0x18142758b2f14a6 0xa543dc4a538226) (w 0x2e6e14a87d89733 0x1f425cec2950f95 0x340994b9f852a 0x2cec3174133826a))))) (q (q (q (q (w 0x1d9e3c88766826b 0x9123c8c4d50a3d 0x2592186c317061a 0x169c2af431788aa) (w 0x2d063028b4092cb 0x241a345c6e70d15 0x29b437546e79482 0x16342c98367079e)) (q (w 0x26ce4d98b568dd7 0x290645c835b11d9 0x6fc018825503b9 0x7762c485b48063) (w 0xdda12ac3530749 0xd441be437786a2 0xe961a8891486fb 0xdea1bcc35106f1))) (q (q (w 0x7040fe437b86a2 0x16d62c485b683fb 0x16922d1c5870b45 0x6fc0ed45a58b0e) (w 0x77e0df81de83b7 0x279a2dbc5d914e5 0x16245a74915837e 0x16762bf859c93cf)) (q (w 0x11720f9c1b903e5 0xd241b3445d869a 0xe3e1a5838e86cf 0xe421c9c34b0725) (w 0x6dc0e943918696 0xd961a4836483a7 0x752294c5830a51 0xb5451241d5836e)))) (q (q (q (w 0x286e0458a1a944b 0xb3a4b5c5ed12d5 0x13a42074a6d8252 0x29ce14a8b6e881f) (w 0x2d42375c57f0dd5 0x6dc4984b4f8b02 0x193632680029263 0xa322c6450005)) (q (w 0x1a9c11840038c96 0x1a9e35482308c97 0x9a2118c6ad0461 0x1b4417742698d66) (w 0xbbe36982ee8d53 0xf3a356c707079d 0x1c341e746b38e12 0x1b4e38783ce8da3))) (q (q (w 0x10521e7c711079d 0x1c5420a47078e26 0x117638d845c882b 0x14a224dc7330935) (w 0x1d5429447098ea2 0x1c3e3a785288e1b 0x14a2388c7530a51 0x1e142eb45298e9a)) (q (w 0x175e3c385d68e27 0x1aa2342c7ad0d09 0x1eb438346a98f5a 0x126e3d6849a8e0f) (w 0x1c4a177c7a105dd 0x1df433447138f42 0x9a63be82688cd3 0x19ea335c7490cd5)))))))) (q (q (q (q (q (q (q (w 0x1d24344467b8e92 0x10563a484148d13 0x192a378c7990de1 0x1e64356464b8f32) (w 0x14a63cc85288d5b 0x1a9a322c79b0c89 0x1e6c35946a78f36 0x1c3e3cd870e8d67)) (q (w 0x1a3a337c7890cdd 0x1e2434a468f8f12 0x1bd63c486f48d2b 0xa384c7890e11) (w 0x1dcc11840038ee6 0x1b463b986d08463 0x1a02330c73d0cc1 0x1cf437646818e7a))) (q (q (w 0x1bde39e86f68ddb 0x193238ac73d0e71 0x1cf4369464d8e7a 0x1a0e36c86828da7) (w 0x198a34cc6d90d31 0x1b6436b46638db2 0x1b6644f80168daf 0x5a1ecc3d9002d)) (q (w 0x227400b435186a2 0xd1e1a380168e37 0x5a1a9c353002d 0xf7c00b43d387a6) (w 0x1cce41c801687bf 0x5a39cc893002d 0x221c00b473d9106 0x1d3643580168e93)))) (q (q (q (w 0x5a3a7c8a7002d 0x225c00b47519116 0x1d563f380168ea7 0x5a3b9c88f002d) (w 0x1f1c00b477d90a6 0x5600a83e2802f 0xf8a3c2c80d07c5 0x441f1400b8016)) (q (w 0xf8e41487848023 0x1c6a36cc8290db1 0x202c1a3471b904e 0x1c360de870c868f) (w 0x14a2388c1bd0e21 0x6f43874529837a 0x1c260de87088e1f 0x1ce2399c7ff0e65))) (q (q (w 0x204439e47399042 0x1d2640a87488e7b 0x1d3a3a6c8070e99 0x20643a8474f9062) (w 0x1d4e41287528ea3 0x1dca3aac7dd0ea9 0x200c3be4773903a 0x5e3de80168efb)) (q (w 0xb0a375c3490dd5 0x72c59947858ba6 0x72c4ed82be8f0f 0xac41578a648f13) (w 0x27a448887888563 0x4400a88a28f13 0xafa3ccc8f90016 0x1e8c570875b1662))))) (q (q (q (q (w 0x72c2c686190f52 0x1e8609482ca8f37 0x1eb63db8acf0595 0x1ef609482ad16ae) (w 0x286c114825303bd 0xb023e3c1f70ad6 0xab43f3c5f1132e 0x17cc501832a901b)) (q (w 0xa5c2c6878e9073 0x214e2d4885e8f1f 0x1722435c2971361 0x10ec3bcc5ef0ef2) (w 0x221e53385c89107 0x1afc445c75d0a69 0x1e6c15f85cb111f 0xb2a449c58d0396))) (q (q (w 0x173c44948978236 0x224e17a879b8f36 0x32a44ec19f154d 0x1ba41b2489f884a) (w 0x14cc35681cd114f 0xc40be49978a6a 0x2d1c29a4031858e 0x298a4edc911124e)) (q (w 0xeca501c45908ae 0x2ba41d94a1b886e 0xb1c0e1853694c7 0x11c423480e10ba2) (w 0x2ba64be891114cf 0x27a44be8a130581 0x192635e86489663 0x7ae0f281eb14c9)))) (q (q (q (w 0xa7e152829f0489 0x50a152c1170c8d 0x7a42a446bd8236 0x15ea599c5270b52) (w 0x28325a3c55f0732 0x10d41e74b5189ae 0x163c2e04b6f8856 0x13fc2de862e9743)) (q (w 0x51410282ce9747 0x18ac30686b0974b 0x2e9e5a885bd16de 0x14125d4c1e91725) (w 0x46c49b44d989b2 0x1e5c56784e31757 0x17e62fc878b1286 0x7fc0f08b470ab1))) (q (q (w 0x29961598a64968f 0x2eb610682c9039a 0x7a446085a7168d 0x2eb41038534968f) (w 0xb2408f81170ba6 0x22fc2dd8b47059e 0xa0446188851026 0x1b5418442078516)) (q (w 0x16042e14b478c96 0x6dc1054bad8afe 0x129c1e74baf8372 0x2ece1cc855e9763) (w 0x1dbe369876f0b39 0x193a5dac45708d5 0x51c07580e5023e 0x3940a14bb78292)))))) (q (q (q (q (q (w 0x1943274bb9822e 0x2eee5dc8bb700da 0x142425684df079d 0x2eee5dd8b6f0a16) (w 0x2d445dec9690a09 0xb2a5dfc4a709ae 0x2f0e08b8bc1856a 0x50a5dbc67d176d)) (q (w 0x2adc3c94bc5822a 0x2f26070846c978f 0x13625e5c4a708d1 0x243c23544d9894e) (w 0x1d0439f897d1286 0x17541654bcd8a0a 0x1945dc8646979f 0x1c2c5b78bb700da))) (q (q (w 0x10d4215867d09b2 0x19c60018670976f 0x2f4635687350971 0x138c3174bd38922) (w 0x2f5e089893697ab 0x2f66242848b09aa 0x2d6a37fc6ff0765 0x14c42e44b5b8a4e)) (q (w 0x1e421b83b30422 0x2f762e782c897b7 0x16b430684ad13a1 0x2d44317862d0a06) (w 0xb3409e820c97bf 0x2b3c0dc81bb036e 0x13fc3144be18d4a 0x15fc2c285810b82)))) (q (q (q (w 0x1e41ad83b297c7 0x2f9e0f382cc97cb 0xb2c07581e714c9 0x29965e18ba5059e) (w 0x23c00584430195 0xd8c501408f8142 0x47c235847106c2 0x2fa621a850a974b)) (q (w 0x196254dc60d1535 0x6ec164465980ca 0x2fae3cb8acf0372 0x2fb62bf85810b81) (w 0x1e5c33e8beb1776 0x1d1c26c87930e3e 0x207a5f5c5f70f2a 0x6f60db81bd0a6a))) (q (q (w 0x18aa5f7c4650e25 0x16fc0de8bbb0b0a 0x19f426c8beb0b7a 0x250c3c689110f2e) (w 0x17dc3ca87470f16 0x2fae20885c09777 0x61a152c11f0549 0x24da5f8c7b70d16)) (q (w 0x1cfc5678bf39286 0x141e2838bf58e96 0x2e925fbc4af1529 0x299427e84df0276) (w 0x2e8c145828117be 0x2e8e2c6853294cb 0xd241a78ba5914a 0x2b5c30b4a6594ca))))) (q (q (q (q (w 0x299447684af0c0a 0x24444be867d159e 0x1e543a3878d124e 0x250c3c9871f17c6) (w 0x17dc3cb8be10f16 0x232410389a694cb 0x1e5c3528acf14ca 0x1e2c4a1878d1222)) (q (w 0x2e944484a658bee 0x17025d2c349069e 0x230c2c68ba7040e 0x2eec46488bf1026) (w 0x1e5c3528acf14ca 0x1e4c38f878b1286 0x17dc3c68911174a 0x2d82103c28b0502))) (q (q (w 0x232445f8a658c0a 0x2eee2c68bf6974f 0x192c182c6d50609 0x12bc4ed4be185da) (w 0x17941034be38b1a 0x2fde3568304840f 0x10ac21a860705da 0x71c2e486210c2e)) (q (w 0x2eb44938be30b1a 0x2edc53d4be3895e 0x1d1c5d686a5175e 0x1e344888ba50f2a) (w 0x17dc3c9871f0f2e 0x2ede10385e50326 0x265e2e58607132d 0x265c30b84fb16ed)))) (q (q (q (w 0x2f6c2e4842b086a 0x232445f89978b1a 0x249c3cb86a5176e 0x24445d28795155a) (w 0x81c5d685e50f1a 0x81e2fb87930e3e 0x2f825dbc32d17c5 0x2f6e31086170b0a)) (q (w 0x2f861fe803306f1 0x29ee3ca874714f5 0x24444cb4bf98bee 0x1e54556878d124e) (w 0x1c7c5d687970d4a 0x1c4a4cbc5f70f26 0x182430d4bfb8566 0x81e2f5820697fb))) (q (q (w 0x2f6c25785eb1175 0xadc14982810516 0x205e466858d102e 0x265c5db819f17c5) (w 0x81c46688d7102e 0x2444493871f174a 0x1e5c3c687930dca 0x81e2f282b70bee)) (q (w 0x2a5240bc9271529 0x29fe53f89978b1a 0x179410388ff11d6 0x12bc2f588c6976f) (w 0x179410388ff176e 0x2ede131862a840f 0x2f6e1a6834908d1 0x1c925f1c2630c5d))))))) (q (q (q (q (q (q (w 0x2eda392c7470326 0x14ea5ffc25f17ba 0x1ab438b4c018046 0x30161cc84849807) (w 0x8c1b2864f0ddd 0x160c29a46ef8692 0x30262e9854a980f 0x1d62605c25f059d)) (q (w 0x2d22606c59906c2 0x3d2607c59907ce 0x1242a540f58ce2 0x98c12f8b928ce3) (w 0x1b407581489823 0x30563ae87929827 0x11ac23883611405 0x10442a34c1797b6))) (q (q (w 0x19c260dc40b1833 0x19f43cb4671808e 0x307e2fa8147183b 0x14ca1b2c3e706c9) (w 0x5840c44c218a4e 0x30060e68c009847 0x30961f683f10a75 0x309e2c285810c51)) (q (w 0x1bba614c60d0c59 0xc4416346ef88ce 0x30b61f885329857 0x155a617cc1d0bed) (w 0x149c3384c318732 0x142420486289867 0x15fc6034c3589be 0x166c1248618980f)))) (q (q (q (w 0x18442968782986f 0x30e657886188c23 0x14ea61dc03906a1 0x1e40a44c3d8c2a) (w 0x310617c832a987f 0x612611c2611845 0x29bc61b4c4384c2 0x4439c4c378b36)) (q (w 0x842622c00b002a 0xcb2623c1cd00da 0x2dda624c7970dca 0x19ec0a14c4b89c6) (w 0x30be6178142989b 0x2f1e2fb8bc70421 0x5e2627c4d516ed 0x6fc61d4c5181c2))) (q (q (w 0x314e26a84869877 0x314a62ac7970bed 0x18343154c5386fe 0x17d43b4879298af) (w 0x316e00a835298b3 0x1aba62ec6f50e15 0x1d4262fc27f0512 0x234c00a800b0022)) (q (w 0x142452d83b298c3 0xcb4526820e94b7 0x318e372832a949b 0x5f25decbbd0c59) (w 0x25d41954c6587f6 0x319e22b846892eb 0x31a633b86df0655 0x2ea2635c6650159))))) (q (q (q (q (w 0x247c5f94c6d826a 0xcb4637c6db17e7 0x31ce33e814698e3 0xeca3b1c763041d) (w 0x141233cc6790e02 0x2cfc29949e193c2 0x31de48f82ce98eb 0x13d263ccacf161d)) (q (w 0xe641e24c7b87a2 0x31fe52e892498fb 0x191a640c4070a09 0x196632c8bb91826) (w 0x1db2641c1310915 0x2aa41954c85959e 0x137c26b86d29553 0x137c26b870a990f))) (q (q (w 0x2f2e22b8bca9913 0x2c1a645c9c10d35 0x1edc3174b079286 0x7a43b1854a991b) (w 0x105c22747638a4e 0x32462578504991f 0x81a649c1a90689 0xbd432942078bbe)) (q (w 0x16343ac4c9595d2 0x24442994c97895e 0xe541cd8c5a9933 0x138c1498c7098b7) (w 0x1b6c48f82ca9937 0x327e3038616993b 0xf0a650c399090d 0x2a02651c9e506fa)))) (q (q (q (w 0x32962ae855704ea 0x329e1e2802d0779 0x1e7a654c37d0779 0x7a4526479f895e) (w 0x32ae27189ee949b 0x32b6282897f08d5 0xefa657c1e90415 0x18145104cb1809e)) (q (w 0x2e4c10085c29443 0x32d638f8cb38a6a 0x32de28289690c51 0x5f21bec37d077d) (w 0x16a46594cb9814a 0x12bc4864cb38a4e 0x32ee37c8392921b 0x109c1d6840b0a11))) (q (q (w 0xa0e141832c997b 0x306265fcc110659 0x16642994c198706 0x2f6c4424cc186b2) (w 0x33161bf84849987 0xe3a60dcc1b0a11 0x32042854cc78096 0x33260f782c89903)) (q (w 0xa94665c1f10599 0x333635786ab0c9a 0x333e20484050a8d 0xeb44404c1b9836) (w 0x1422668c34b0692 0x7c42a54cd389c2 0x93c0e9438b8716 0x33564d18bda8a97)))))) (q (q (q (q (q (w 0x335e1b180eb08e1 0x95266cc2ff0c31 0x5a220fc551083e 0x1d1c3ca455181ba) (w 0x3376220852299b7 0x337e2d48605129d 0xc52670c7130f5d 0x2d8218ac5a90c0a)) (q (w 0x25c0ae4ce3924e 0x5ce0b980c299cb 0x28662c686051431 0x24c673c10702b9) (w 0x33ae38f85c099d3 0x267a676c7b50c5d 0x171a4cfc35b192a 0x1bfc3c74c958e3e))) (q (q (w 0x163461c46ff8876 0x172c2e8861e8f1f 0x11be4f9846e8c3f 0x1142677c05304a9) (w 0x1445be4cf1811a 0x33ce4b2862e96fb 0x33d639f891d08f5 0x18823c7c2ff0f1d)) (q (w 0x33de17f858d18ea 0x2d6a67accf50a09 0x10dc4b04cf98ed2 0x33ee046815c92c3) (w 0x10f42e44cfd8202 0x122420e825499ff 0x138c4f14d018916 0x341639f89431a07)))) (q (q (q (w 0x1dee2e3877b0a15 0x2422682cd050a15 0x13c0ae4d078252 0x10941e04d0982ae) (w 0x190437483668783 0x17bc66d850286cf 0x34362c68b8c9a17 0x343e07b81010e65)) (q (w 0x34462ab85530ab1 0x24042d48a8919d9 0x27760cc89dc9203 0x16b41c0840f0e0d) (w 0x33aa1c0c943123a 0x149c5d1440f8b16 0x33ae4e285c08e0f 0x2e1a676c5a91672))) (q (q (w 0x13143124d1380ea 0x345e328846c9a2b 0x14d268cc35b08e1 0x25743154d1b8a4e) (w 0x11aa68fc6051a3b 0x11f2690c491092e 0xd2c5c08d238242 0x30542f74d25869a)) (q (w 0x11a2694cba51a4f 0x3b44d24d2b9346 0x2292696c349069a 0x147c31b8d2f8c0a) (w 0x34ce48f878a9a63 0x34de1658d358be6 0x138c0c34d39855a 0xb2c36686891a77))))) (q (q (q (q (w 0xb02344c1130332 0x57c3444d3d855a 0x1a2615684a10912 0x31361608c4d0d81) (w 0x128469fc1310911 0x350e17f879a9a83 0x1b1c6a2c6050e25 0x147c31982cb114a)) (q (w 0x35040a88689111a 0xd3c1a684890226 0x374156849f0942 0x2872344c4a10912) (w 0x147a6a3c49f0942 0x351c69f4d498c72 0x1284344886905c2 0xb6c6a38d408d13))) (q (q (w 0x4c2344c68910a2 0x122406e8d418272 0x6cc6a44d478942 0x2c84678851c9a97) (w 0xf6c08081a702ba 0x353624f84a107aa 0x2fc264dc1991935 0x21425f8c92509c6)) (q (w 0x1f14156808d144a 0x2fc43d781970e26 0x176445289250c0a 0x35344468c9b10d2) (w 0x3741a38d470fca 0xd3c1a684890226 0x353e34484a102be 0x4c46a8c0911495)))) (q (q (q (w 0x354e06e818d068e 0x354c5f885d91149 0x12840af84890226 0x2fc66a788370d12) (w 0xd1c6a38d4d0fc9 0x2fc4446848901ba 0x2f6a344c6890942 0x24e42404bdb895e)) (q (w 0x2fc61a6834b09d6 0x36c1a34d478242 0x351e6a388889a9b 0x353e1a4834b15d5) (w 0x2214538ca7117b5 0xd2c2ec88a50bba 0x354e3448889069a 0x29c61a6834b14e1))) (q (q (w 0x1a246a381010fc9 0x355e0d3851e9aab 0x127c2508d53111a 0x354e3448d470fca) (w 0x2ac61948ab10c55 0x1e0c36e87af0f3a 0xd3415682ff0e26 0x5726acc605069e)) (q (w 0x69c674851d19e2 0x22946ac885105b6 0x33c66a5863310d2 0x1a2c0cc8129030d) (w 0x21a452784db0e62 0x223453888a50c6a 0xd2c6aa8d5319e2 0xf541ed815f069a))))))))) (q (q (q (q (q (q (q (q (w 0x2214444849f0942 0x1a246a387e50bba 0x1a2450e83468d13 0x3532344c49f0942) (w 0x1ca43c54a4f8212 0x65c55d47298be6 0xd241a689a494e3 0x17cc21e8a7a99e3)) (q (w 0xd1c05087c5032e 0x6940b2831902fa 0x178c4428cf101c2 0x2f6a53dc49f114a) (w 0x35143c649a39346 0xd3c1a68bdb8be6 0x268c4424cf1855a 0x33c442885eb1a8b))) (q (q (w 0x1e0c5ca4a7b94f6 0xd3c1a68d311a8f 0x22340d982ad1a63 0x127c34488a114f6) (w 0x128428f4d4d8942 0x35560d98d53893e 0x18dc6adc5e91a51 0x22346a688511aaa)) (q (w 0x29ee34488a114f6 0x22126a6c5e51ab5 0x6b46984d558bd6 0xdbc2394d31855a) (w 0x34c44284d5b821e 0x228424f84a11a9a 0x46c69d4d318d12 0x57c2f987970d16)))) (q (q (q (w 0x1f94698888d0326 0x29ee34488a114f6 0x66419582bd0a6d 0x1b944be891108da) (w 0x21442f987970f1a 0x17842f288851122 0xd3c1a4834d0bc6 0x30542994d31914a)) (q (w 0xd2c4a34c158be2 0x11346684947869a 0x6ac28e4d3b884a 0xa5c3e28d3b1abb) (w 0x17cc3ca8aad1362 0x34c4446849f0942 0x1f1469d851c9abf 0x1e54556818d032a))) (q (q (w 0x357c24f84a10be6 0x1a244508d31111a 0x31aa698ca7b10d2 0x61418086a7016e) (w 0xcac6208c0b028e 0x1b94567867d0d16 0xf2c2f989b10f2e 0x64400088991012)) (q (w 0x18ec28f40b78236 0x127c25081a718d7 0x57c05b449f8c1e 0x34c424f87e5016f) (w 0x1a244508a7b10d2 0x29ee0898d38893f 0x17ac4288d5f8912 0x24744a34d618942))))) (q (q (q (q (w 0x358e44485f30f16 0x22344d188851ac2 0x1a244508d31093e 0xb640ec82c6893f) (w 0xd341a587288d13 0x3140b680c88e53 0x109405c87c5012a 0x17cc3ca87470a12)) (q (w 0x1a2c0c480a904fa 0x664372832d02be 0xbb41598d468173 0xa4405686650d4e) (w 0x92413080b9106e 0x1a2c195832d0312 0x20241a683cb0dca 0x57c1a780011132))) (q (q (w 0x62718c550332 0x2fea05cc869111a 0x3161a7834d05da 0x178c1568bdb1149) (w 0xd3c1a685eb10a2 0x986212851c82db 0x24d2176c4f11651 0xd1c00583cb814e)) (q (w 0x1841d746659136 0x199406e81551653 0xd241a58bd905da 0x2b3c4a18aad1102) (w 0x17cc3cb878b0f2a 0x6544354bfb834e 0x269607089a498ab 0x22141a4834d17f6)))) (q (q (q (w 0x110428e416d82da 0x4043324bfb89e2 0x26c2332cbfb068e 0x35861488d31832a) (w 0x26c04b88370f8a 0x199406d80dd02aa 0x2fc20b6c1a702da 0xd2c23e46658252)) (q (w 0xd2c5944bf1869a 0x251c4444b298692 0x127c43480b902da 0x84c2ac416d9702) (w 0x5400583468427 0x2e062528cd4893f 0x131c4424cd5910a 0x2e40b68b819702))) (q (q (w 0x5b630287828173 0x3746b2c1a502ad 0x35a659488809acf 0x22340cb843914c5) (w 0x24c3e28881098e 0x6940ae8061011a 0x12941a48d67068e 0x359e05c8cd5149e)) (q (w 0xc726b5c7031651 0x33526b6c34f0692 0x349c6b64d6f8bce 0x17ac4288d6f1122) (w 0x359c16e883719aa 0xc643124cd58172 0xb740d2815c9acf 0x35b41d7883700c2)))))) (q (q (q (q (q (w 0xd241a585e71122 0x1e54556878d1222 0x35be2f58851149e 0xb746b8c09b02b1) (w 0xd1c6b680dd106e 0x22041b6836f1122 0x11cc2f588511ade 0x293e3c68911149e)) (q (w 0xd1c0d2809302b9 0x55c0ae80dd1ad2 0x35be08982ca9ad3 0x224430285e11149) (w 0x20dc1568d6d0e26 0x35a416a82dd10a2 0x2ab4488834f069a 0x2e43c681a50f2a))) (q (q (w 0x25f452788851792 0x2e41a4834d0f1a 0xb1a05cc5f319aa 0x34ba0ecc1d905a6) (w 0x1e343898a4f8bc6 0x22141a6834f0be2 0xab405c87e51a5a 0x348a05ccd4d10a2)) (q (w 0x329c6544bc9923a 0x33562f388849953 0xd3442882ad17b5 0x2b3c44b4bdb869e) (w 0x34be15685f30f2e 0x221469685e510a1 0x35ce2f187e51ad3 0x2ffc0628249168d)))) (q (q (q (w 0x178c44240c58656 0x5f401381549aeb 0x138c4ef4d778202 0x2e42ec88a093bf) (w 0x35ee22285229af3 0x122a6becae10ec1 0x55a20ec489083a 0x36061708d7f8366)) (q (w 0x67c08d8bf50a09 0x361615688969b07 0x361e6c287130d8d 0x1cc46c4cacf127d) (w 0x1e0a398c4eb0902 0x32741954d8b855a 0x363e1708d649b1b 0x29da6c8c2910659))) (q (q (w 0x159c4f24d9383d2 0x18e43014d958732 0x33844834d9785c2 0xd3c1a684d50c0a) (w 0x176c5d24d99855a 0x21446c587569b37 0xd342ef85db174a 0xab43894d8b869e)) (q (w 0x22943028d8a9b3b 0x367e0c8832c9b17 0x2e44508d791b15 0x35e61498d9e8173) (w 0x361a6d0cacf1b09 0x18141a7834d055a 0x121402d84889b0f 0x121a6d2c4a11b47))))) (q (q (q (q (w 0x109466843a18742 0x33e43d989e299a3 0x7e421085b499f3 0x122a0fcc55d0aae) (w 0x7e42434da780b2 0xe8c0fcc55d00b2 0x14cc48985c09b53 0x362e2ec8d8a9227)) (q (w 0x17742ed8b7d1945 0x36ae0028567073a 0xd2c1d68af91749 0x69c0ae4ba58692) (w 0x362c39488a09b5b 0x36be3818d4e8e53 0x1a1a6d8c19d1575 0x64c271818712be))) (q (q (w 0x34de2e78d368d0f 0x22843f2815f0d0d 0x1a1e3f2811b1b16 0x552000c0011141) (w 0x36ce1a4834d134a 0x36bc4408089034a 0x35d64348d75025e 0xd3c1a682ad1a8d)) (q (w 0xb540858d649a8f 0x18146a388511a8a 0x44348d75114a 0x1a1c444812f1142) (w 0x66c580b90e52 0x35a2085ccf11149 0x257431646878bc6 0x2024062832c8e53)))) (q (q (q (w 0x35cc45040c59132 0x2e2431248099b16 0x122c0298db29133 0x69c2f18885025e) (w 0x2e433288891012 0x44468d8b1142 0x366408188508ccb 0x4bc1cd8155090e)) (q (w 0x41444248098112 0x69c4048d629713 0x228445280b70fca 0x362c000888d0cca) (w 0x2dcc5f848098172 0x44c09788890be6 0x5546d98b8896e7 0x17cc3ca8aad1652))) (q (q (w 0x2dc3f281a716e6 0x444688091102 0x362c4508665114a 0x11b45c440b78172) (w 0xd241a6815501c2 0x4bc5f888889013 0x25f448e88090226 0x6cc2fa878d0f16)) (q (w 0x28945ed48099ad6 0x202640488810112 0x22241cd8c4f090d 0x2ca640487e51a4a) (w 0x21425b9c4470a39 0xefa5c4c5eb1b0e 0x2fec008844706d6 0x1e344be8469094a))))))) (q (q (q (q (q (q (w 0xd3444d85f31a52 0x6b45c488850692 0x16a468f4b89914a 0x4cc6d28b8897e3) (w 0x13c02d88090fca 0x229405b88691652 0x2284000888d0cca 0x330a05cc0b91b16)) (q (w 0x1472099c4a5098e 0x334409988099522 0x1e544be8943155a 0x6b42f9878d0f16) (w 0x229405b88690172 0x2284000888d0cca 0x64419540019b16 0x2e61b68472816f))) (q (q (w 0x127a099c1a70a49 0xe821b6c89b0022 0x96c2d243a1825e 0x169627784a2893f) (w 0x22141a4834d1349 0x1f1414b83288ccb 0x13bc278836c8f8b 0x147426a84791112)) (q (w 0xd341a587c51a76 0xdb405287c486db 0x69c0bb817905ea 0x24745568cc3094a) (w 0x1e543f286e512fa 0x34b43cb878d0f16 0x221442880010be6 0x42a1b6cd4d0cca)))) (q (q (q (w 0x214400081790632 0xdb44348d4d0cca 0xdb443481ad1702 0x42c5278d468217) (w 0xf12085cd4d10a2 0x24c1df436d8136 0x1f16052817a8ccb 0x24f24d2c3011555)) (q (w 0xab40b64a4f8242 0x177c2ec8851114a 0x42c450834f069a 0x22842ec8d9a82db) (w 0x42e0b687570216 0x5b614b843b0b8d 0x1b7a555c2930651 0xa4c2e34b2994b2))) (q (q (w 0x2e2617f82be9703 0x3292646cacf1919 0x7e62b3839903f2 0x18ba661c10302ad) (w 0x2b3c49e4cd192de 0x34b605280ca9a4b 0x1b9456789430189 0x17cc3cb878d0f16)) (q (w 0x22344d18cd4818b 0x33566c588a10216 0x228466a86871149 0x1a1c6944cd59b16) (w 0x1a1e6c588a119aa 0x22946c58cf11141 0x17ac4284cd589a2 0x9542424cd599aa))))) (q (q (q (q (w 0x3354695888499e3 0x22841a4834d094a 0x40c0bc4cd59b16 0x268c4464d29834a) (w 0x35546c588a10216 0x22844528bdb114a 0x2f6e18c89a39b16 0x22140d28c5108d9)) (q (w 0xd241a68bdb0bc6 0x335434387e50002 0x22842f8878d12fa 0x5525edc9a31b16) (w 0xaf404d8b2d1ade 0x353c236888101c2 0x2f6c43485e3110a 0x2ab46b68537106e))) (q (q (w 0x1b94567897d1222 0x17c43cb878d0f2a 0xd3c1a4834d055a 0x1a1c3f2810b111a) (w 0x42e6c588a11346 0x40c0bc818d0189 0x1a1c3f280010636 0x21444d1860f19aa)) (q (w 0x3166c588a10216 0xc6c0628d2910d1 0x335434387e50002 0x224408588511346) (w 0x31ea000c9a30bc2 0x2240ad40c587aa 0x1a1e0d381568217 0x13d23f2ca930f15)))) (q (q (q (w 0x250c59749a3893a 0x2a4e30285ef0f16 0xcaa596c4d50a39 0x24ec1664b2f85fe) (w 0x2c00a874897b7 0x1d22628c8c50022 0x297a63dc0f70202 0x18145158a4309fa)) (q (w 0x34a613885b499ab 0xf3a4ddc29b1375 0x3052695c3f10922 0x4f42844d3b8b1a) (w 0x181465b413d8762 0x3bc3274d45895e 0x12bc3294d4781ce 0x4400a87549a9b))) (q (q (w 0x16926a7c7f70016 0x111c00845a5897a 0x24ec1654d558882 0x843278d2a9ac7) (w 0xafc30d82c10c32 0xac615882c09acb 0x14226b4c3030c35 0x2e226b5c439032e)) (q (w 0x24225c4c1b70376 0x4a4544c6cd1512 0x6e454c4d6d927e 0x206c4178d738376) (w 0x5526bac6390c6a 0x8241968061031a 0x1b2c48f8ab70db6 0xb8c3fe82930592)))))) (q (q (q (q (q (w 0x8260db81bb0372 0xa4c3dd80950ff9 0x17644174d87852e 0x8243434d739ae6) (w 0x35d44028d731036 0x1b6c194420981c2 0x6ec0dc82c9123e 0xbfc2ef88009b17)) (q (w 0x6646384d8b9b16 0x20bc319881b09c6 0x20146c381131b16 0x326c40d4c719aea) (w 0x27a45c4882f0c66 0xb8c3fe82cf0d8e 0xa5c3dd4c9b8372 0x247c36d832d0346))) (q (q (w 0x5740c681b9059e 0x20140898c9b18e2 0x69c40d4c9b9aea 0x200416d815d1ae6) (w 0x3841048c711936 0x31c61bf847e8413 0x185a634cc690285 0x207c2c681bd167e)) (q (w 0x2ebe14a8bae9937 0x30762f98c1d0291 0xcf24cac99508f5 0x34d41644d738352) (w 0x20ac0dd81b91a6b 0x361e2b786029aeb 0x11726c5c3ef0759 0x4d42a44d998da2)))) (q (q (q (w 0x6ec0dc89c0826b 0x366e52e862a9383 0x18a26d2c4d51671 0x35d26d7c60509b6) (w 0x12bc4a04d758bbe 0x207c2c681bc9283 0x36ce22b8712837b 0x203a58cc1931631)) (q (w 0x96c2d1480f9682 0x12b45f44db587fe 0x36de26d850297d3 0x2c5416182090fb5) (w 0x35d440081b70376 0x36e60708ae68413 0x1db24c4c9890d8d 0x26c0aa4dbb95c2))) (q (q (w 0x36fe20c85249b7b 0x172225cc3e90971 0x29da6e0c3f107d2 0xbfc66a4dc3959e) (w 0x35d458a880099ab 0x326e3028c9a962b 0x204a4e0c9c10d71 0x8264e085dd0412)) (q (w 0x27042ee8b151025 0x17645c4882e9b8b 0x27046ba88011713 0x207c2b9880e9b8f) (w 0x176441781b70bb6 0x2d4a407c5dd1026 0x203c17a834504fa 0x6e42b48823034a))))) (q (q (q (q (w 0x8242ed881f05c2 0x371c40285d9105e 0x1eec0d78344901f 0x82c5d782f504fa) (w 0x1a9440787fd057e 0x176c41781bd0ec2 0x6ec0dc82e10bb2 0x27046ba8801036e)) (q (w 0x6de6e388050412 0x204c0db8b150fb5 0x326a0dbc9c10bba 0x20bc40d85db095e) (w 0x37143ed85d91b2e 0x6de0db85dd1026 0x27040db8b891009 0x29da0dbcd751002))) (q (q (w 0x6f62f881bb9a66 0xb74104c09102b9 0x1f6e096898a8f77 0x6dc41581b90379) (w 0x22620dbcd751002 0x179c5f041b98992 0x2ce23fec17d08e6 0xd3c38848019676)) (q (w 0x1c261a787088e23 0x14a2386c34f0e19 0xd3c3874529869e 0xffe1ff849e869f) (w 0x303224fc57f1a55 0x34680470f8966 0xa0e0ca8282900b 0x1dba3e3c0050f8d)))) (q (q (q (w 0x664655476f8afe 0x204e1238c36901f 0x13da1c0c4e90701 0x1f1a279c4f307b6) (w 0xfa4607408b8116 0xe06214838089ef 0x1f1e1e180371945 0x206e42580990fad)) (q (w 0x11a240fc1cb1341 0x1a45018d471762 0xeb41d78431084e 0xf3a411c1b701de) (w 0xc72415c4a7095a 0x2266693882f8a4e 0x18944e0cdb502f9 0x17d4598878c962b))) (q (q (w 0x2e260f48dc29677 0x7a46088c8b0415 0x19c4067864c975f 0xb0c29b82cd0046) (w 0x1a6c4f48911123e 0x149c00082ad0d3a 0x2ec60db81e90396 0x2e243b085bb0a69)) (q (w 0x1abc5d8820b17c3 0xab45d7852703d2 0x6dc5d485810396 0x82c5f08ba8975f) (w 0xb0a5d8c52703d2 0x6dc1b34be183a2 0x247c48e8bda86cf 0xb0c6be853697b7)))))))) (q (q (q (q (q (q (q (w 0x303e17582c8981b 0x98c61bca750a91 0x326e1c285469917 0x168a622c8e91889) (w 0x336c28543f787ee 0xe1423e4cab8bde 0xf3c25584689a03 0xd9e0db864f06ce)) (q (w 0x25f42598acd08d1 0x19b40784acd924e 0x33ea695c1b70c82 0x3e40ab4cfb820e) (w 0x6cc0ae4d75825a 0x4a42758a229b87 0x1e2c6e2c91d1286 0x2d826e4c5ef1b8f))) (q (q (w 0xa7c3e44dcb94de 0xa7e21b843d116a 0x5a66ac2ad19a9 0x1f54008800b002a) (w 0x36fe6df851e9b9b 0x11ac238835d1405 0x373e0db86150b26 0x374612f82670b8d)) (q (w 0x2b846e9c9110f0d 0x3b42fa87970f1a 0x171c125876e9bab 0x25bc59c476f8b82) (w 0x375e24b845c92df 0x37661568c9d0651 0x376e0278053090d 0x14d41f7859113a1)))) (q (q (q (w 0x2d126eec1b70a6e 0x2141be4ddf8732 0x34dc3154085800a 0x378637c839086fb) (w 0x6dc27284e913a1 0x17cc57e879489cb 0x1ea4372832895fb 0x37964d2828d1bc7)) (q (w 0x2a48cc2af1231 0x51a6f3c44b088a 0xfa42824de98322 0x1d643c64deb8a12) (w 0x2d3e0db8b4e9bdb 0x7aa5efc1b717bd 0x6dc32041eb836e 0xe0db80028c83))) (q (q (w 0x280a322c1b70c89 0x6dc3274a03836e 0x191e0db86468c9f 0x1aba326c1b70c99) (w 0x6dc35846af836e 0x1aae0db86aa8d63 0x1a9a325c1b70c95 0x6dc11846a7836e)) (q (w 0x305e0db8c168463 0x317a4e8c1b713a1 0x6dc5a34c5f836e 0x19660db8658968f) (w 0x3d2377c1b70ddd 0x6dc15240f5836e 0x33360db8ccc854b 0x3592158c1b70561))))) (q (q (q (q (w 0x6dc6a34d65836e 0x351e07f8732836f 0x14ca6f7c7b71a05 0x228a6f8c9d106b2) (w 0x28d26f9c0f70202 0x37d62718a0f0332 0x37de326869703e5 0x5840c380450311)) (q (w 0x1cd425c80e7036e 0x10241e786ad0d06 0x160428285091bd6 0x1b8c3a386db0d0a) (w 0x12e62b18c30808b 0x112342c64d0d5d 0x18346fa832b0002 0x6644838b510c5a))) (q (q (w 0x28d2022c4e30c5e 0x72c41f4df581da 0x26c1164df9919a 0x2541114dfb8ae6) (w 0x22e421c87d89bfb 0x38060db83ce9bff 0x6640228c630f6d 0x149c2d48134808b)) (q (w 0x754326869098c7 0x1abc33f8c229c07 0x285a33fc64d0c8e 0x10dc2e34c23886e) (w 0x381e26d862e9c0b 0x1dca704c08702b5 0x237c00a800b0022 0x383632783ce9c17)))) (q (q (q (w 0x383e26984c11a9d 0x29da185c30b1695 0x2d2e0f785b31b36 0xab4708c1cb0585) (w 0x8ac01582249c27 0x385e0d985249c2b 0x96612d825902f9 0x552569c1c115a5)) (q (w 0x12d26edc12f1bb6 0x380a70cc6ad0e6a 0x380e15f82c10042 0x274468f826714ed) (w 0xc0c17d84b30956 0x18a420385c09c37 0x1c7c3c589430b5a 0xe8c2ae4e1d8f26))) (q (q (w 0xd5c7064e1f83ee 0xdbc08484729c43 0x11cc01483be9c47 0x72c4864e2586de) (w 0x389e2e9831c921b 0x25f432a4e298586 0x19563cb878d15c2 0x38ae121823f0641)) (q (w 0x23a2716c1e10ab1 0x192c3744e2f8a7a 0x7c233836504ce 0x1e1c29d85c90b86) (w 0x276c38f8a8d0422 0x1e4c3528ae11222 0xc0c17d87970f1a 0x72c2c6879b0bee)))))) (q (q (q (q (q (w 0x54c07089c28dd3 0xb2c53b81130406 0x842718c061055a 0x86c1094e338396) (w 0x1742ab42138b12 0x38d62c4821b8ab2 0xe4638586f50721 0x1e5a673cb7919cd)) (q (w 0x23e2595c5f11656 0x7a469a4e378bea 0x3dc0ab4d35855a 0x56c06c815c9c73) (w 0x26264c482ca9c77 0xab40f48a490585 0x19560e586549493 0x18942f084a5188a))) (q (q (w 0x161c1f083dd07ae 0x38fe0f48b0e9c7b 0x250c720c6051265 0x39162d48a189c87) (w 0x83a723c18f028d 0x1e5c3528e4983d2 0x3b40a24e4b8bea 0x393e27185029c9b)) (q (w 0x38ec0ad812f0db1 0x300e601843e9ca3 0x33c2729c4e312c5 0x138c3144cf19b46) (w 0x16a472bc6051cab 0xbd42528a389cb3 0x23f272dc8fd067e 0x23e447485e117e2)))) (q (q (q (w 0x397e2ca89d09cbb 0x398634d891f1b25 0x39722b6c56d0c05 0x55a72ec8e90bb6) (w 0x7a41674e63825a 0x1847244e658226 0x1a9413e89d71092 0x17bc3cb8acf1cca)) (q (w 0x2e244314e659092 0x353c2f882070f2e 0xf84424852b1cca 0x399672e83d707ba) (w 0x399e1e2837f16b5 0x1f5445a844d0aee 0x14fc030807300f2 0x316472e852b1092))) (q (q (w 0x72c5244e698bda 0x3944070810710c6 0x39a43fb81b302ba 0x3974424827d00c2) (w 0x9f473288df1c96 0xf741f08c611092 0x38f42fa4a4987ae 0x1794462886301da)) (q (w 0x392a68ac5871a2a 0x38f6424827d1cd2 0x2d6c2e3837f0781 0x1e445a85770b52) (w 0x1c7c1aa821100c2 0x72c44c86a51412 0x218c3cb878b0f26 0x38f470582070be2))))) (q (q (q (q (w 0x2124295853f04fa 0x17b41eb83dd07c2 0x72c59543c19cba 0x1fdc16a886303d2) (w 0x397413e8a490782 0x398442443c19092 0x397413e81cb195e 0x22662ef88631092)) (q (w 0x23f21e0c3c111f2 0x31dc34d4a498bb2 0x1e5c5678a6c8d37 0x23e41e081e90be2) (w 0x370a1e0c8491132 0x386c23848998212 0x231447e891b01da 0x14f42f385e106aa))) (q (q (w 0x10ec45a8e6711d2 0x1c7c2e38425085e 0x2b3c570897d1412 0x1e5c3c6878b0f26) (w 0x161c2be85a90be2 0x353c43188f91136 0x864169821d05be 0x373413e82dd043e)) (q (w 0xf5c1f083dd054e 0x254c3c542198782 0x10be2d4821d8be2 0x18dc705843d0cad) (w 0x1bcc527838e8a7b 0x12c2c7843b0d66 0x2e4c5ae85c70816 0x282438f8d2116b6)))) (q (q (q (w 0x1e2c3c98acf12fa 0x3b42f887970f1a 0x178c4318c45118a 0x9f421785e50bc2) (w 0xa9c6e6889b0afa 0x16a41eb83e107ba 0x14924a9c3c111fa 0x237c0d9833f0c46)) (q (w 0x9f432b8425087a 0xf741538dcd1c56 0x16a410c83d707c2 0x254c3fb83c111fa) (w 0xa9c6e6827d0a7a 0x16a41eb83e107ba 0x23e229ec8fd0782 0x14f647e853d0bb2))) (q (q (w 0x180c2b78e451889 0x188e1f083dd07ae 0x148a32bc49113a1 0x109421e88df035a) (w 0x1c7c59c85c709aa 0x16a43c587931286 0x188c47c85f10c0a 0xf741538dcd0432)) (q (w 0x9f41e083d707c2 0x10f472946238a7a 0xf746e686391c16 0x254e2d483d707c2) (w 0xf1c02d80370db1 0xc7c1e28e3b02b6 0x23a445a85710136 0x171c2c684250876))))))) (q (q (q (q (q (q (w 0x17bc3c9871f16ba 0xf746e6895311f2 0x9f42d483d707c2 0x14f410c83c1054e) (w 0x231201bc6230676 0x1d1c2ee850b095e 0x10f40ce85c70efe 0xf741eb86391c16)) (q (w 0xb1210cc5a907c2 0x347447c477f804a 0x353c30285a90432 0x373429e8623006e) (w 0xf5c13e83c1054e 0x180a01bc3e107ba 0x159c2ac81fb83f6 0xdc47885891b56))) (q (q (w 0x38457388c48433 0x1e1c56e853b094a 0x1a744f4891113b6 0x23f40e5858d0422) (w 0x9f42ef85d910c6 0xf5c1f08561188a 0x15a4424807907ba 0xf0645a803711e2)) (q (w 0xab410886bb057d 0x18e40fd453d8396 0x156471a8d1111be 0xdc47885890782) (w 0x237c31c821883f7 0x16240fd85671a22 0x234a0fdc03711e2 0x23c461882199b92)))) (q (q (q (w 0x7ec47c8589006e 0xf5c1ee83e11a9e 0x1d415387d48783 0x188e55c83b11092) (w 0x7842fa8c790f2d 0x162401b88f10ab6 0xf846a781fb11f2 0x2cda35dc3d707ba)) (q (w 0xa9c4a9c8491c5a 0x2ab4311843b0faa 0x17d43cb87950d4a 0x162401b88f104fa) (w 0xdfc0fd88f9116a 0xf846a783c10d76 0x2c3a1e0c3d707ba 0x193c6f046bb83c2))) (q (q (w 0x90c414829e94db 0x17a41738e5a853f 0x6d42bd85250bc2 0x249c21d87d5054e) (w 0x22d431184250f1a 0x38ac2fa8795155a 0x353c0fd88f90782 0xb9e1eb83dd07c2)) (q (w 0x12942628a9511f9 0xb9c1cc82188783 0x353c0fd88f906fe 0x23c41eb83dd07c2) (w 0x1aec2af4219806e 0x17d43cb8acf0b12 0x7ec47c803711e2 0xf741f08d4f0432))))) (q (q (q (q (w 0xa7c311421987ae 0x157c1bf8399116a 0xb9e01b88f10b12 0x48426d8b6308fd) (w 0x382c35d82e711a6 0x2b3c48e8aad0432 0x17d43cb878b0f2a 0x23e42c4803711e2)) (q (w 0xf741f08d4f03f6 0x10ec311421987ae 0xa9c2b58dcd116a 0x23c41f083dd07ae) (w 0x12bc60142e7806e 0x11fe44d857d0956 0x17242e1840915de 0x231447e858d0e1e))) (q (q (w 0x249c4be85eb0bca 0xf741eb83e1188a 0x17dc3c687930e3e 0x218c16380e10d77) (w 0x31141d381c30396 0x2b9e1ee83d707c2 0x1ba4601c5e311f9 0x15f413e85eb10c6)) (q (w 0x158c62283a71092 0x31de1ee83d707c2 0xe642328d2311a5 0x12942af8a6706fe) (w 0x218c35d80e10062 0x78463b88c515ba 0x158c6228ae71656 0xcd42c4827d074e)))) (q (q (q (w 0x1e5c570833b0672 0x24743c6891112fa 0xdc47885f70f16 0xf846a781fb11f2) (w 0x2d442483d707ba 0x86411f82390556 0xcd608d81448433 0x23142f4886301da)) (q (w 0x22d403c857b0cfa 0x23e42fb87970432 0xf741f08d4f03f6 0x15ec2f3884907ae) (w 0xf846a781fb0432 0xb9a10cc3d707ba 0x2ab410c821716c6 0x23e42c485f70f2a))) (q (q (w 0xf741f08d4f03f6 0x86601b88f107ae 0x10ec311837f0aad 0x8642c482a71b9a) (w 0x23c42fb8795155a 0x353c0fd88f9006e 0xb9e1eb83dd07c2 0x254a232ce2d041d)) (q (w 0x17dc3cb86a505ce 0x7ec47c858904fa 0xf5c1ee83e11a9e 0xb9e10c803711e2) (w 0x2a02311c58d0b85 0x175469146bb9c6a 0x1e2c567891d059a 0xdfc09085f30f2e)))))) (q (q (q (q (q (w 0x234c2ac855703c2 0x234a4a9c5891862 0xb9c45a8c311b8a 0xdc47885890432) (w 0x353c0fd88f9172a 0x7ee1f083dd07ae 0x8666cb8d111c15 0xbd42ef879b10c5)) (q (w 0x18e42ec833f11fa 0xb41bc42e785c2 0x2314082847302ba 0x181449584a5095e) (w 0xf5c1f08c450b1a 0x382c14f84e307ba 0x17640d788fd05ce 0x159c1558c451092))) (q (q (w 0xb8410c85610ad2 0x38ac11f85890472 0xf5c1ee83e103f6 0x22d210cc03711e2) (w 0x86471b42e78972 0x299e2f288fc8433 0x2a5a232c58908c9 0x864573c797159e)) (q (w 0xdc47885890ab2 0x191407388c49657 0x1f447e865f0bc6 0x84400d83a70dd2) (w 0x14ac0e5881f0af6 0x23e4424889b0afa 0x193422d87128dd3 0xbec35886af0e1a)))) (q (q (q (w 0x80c03882bf0606 0x31de3cb8ae10f1a 0x241a63cc0cf0595 0x15f415e8c791aca) (w 0x181415689431136 0x116c384871298f3 0xb0417d89310d56 0x8440e281c918f2)) (q (w 0x23f41c0860518ee 0x23a42b185e1116a 0x15f40f181e70dd2 0x2b3c3c588f11136) (w 0x249c3cb8ae10d4a 0xb2415688490f1a 0xe061568797159e 0x109446f8c4f0a45))) (q (q (w 0x1c4a22dc3b115b2 0x1aac326870901a2 0xafc18182fb0d5e 0x116c10180711386) (w 0x18140dd81e303ce 0x15ec29585e111fa 0x157c1bf8399116a 0xaac05a838118c2)) (q (w 0x8fc2c4823904fa 0x15f41f083dd07ae 0x1e3409c88f11136 0x1e54556879715c2) (w 0xb8447c82ad1092 0x7ec01b8339066e 0x38c219bcb2b0432 0x8e442482ab035e))))) (q (q (q (q (w 0x2b3c57081fb047e 0xe0619b82190f2e 0xab45678d6f02b5 0x116e10c879703f6) (w 0xe4c3858357075d 0x1c4c23b84971bae 0x1834165862d0b5a 0x24c438886f918ae)) (q (w 0x191c326864f0006 0x20404686d888ef 0x22d423b80cd08b6 0x7140e488e90ac6) (w 0x79c1c082110396 0x226c2be827d0376 0x2b3c3c6803711e2 0x1e54556878b1286))) (q (q (w 0xaac0d782ad066e 0x1e5c3528b2b1092 0x7ec11f82390432 0x54a0ddc21915ce) (w 0xab44e180e11ade 0x14c45b18afc866f 0x2b3c4788589066e 0x32aa19bc43b15c2)) (q (w 0xccc7058625094a 0xcdc0c681b30676 0x87c3cb81fb0b0e 0x15a447c8221042e) (w 0x10ec2e4858d11fa 0xa9c6e6856b116a 0x8643c9871f04fa 0x2cac0dd8565188a)))) (q (q (q (w 0x23c41ee83d707c2 0x41c36c41bb806e 0x371c10c422181f2 0xc44673433791a6) (w 0x20a40d98d7506a6 0x6ec43182d5066e 0x17a4474438183f6 0xa7c1d6835b07af)) (q (w 0x218c1bf838111be 0x8643ca8aad0376 0x23c419b8399116a 0x17ac462429f806e) (w 0x6ec431829f0703 0xa7c1d18336853f 0x218a14fc03711e2 0xcde0fd81bb0206))) (q (q (w 0xcdc0a98333058d 0x144424820b0386 0x78410b8a8100b2 0xb54352855f0aae) (w 0x6ec10c88630f2e 0x7ec13e823f0b12 0xde14f803711e2 0x8fc11c856b0551)) (q (w 0x338c3634051806e 0x18144318a7705fe 0x6ee47e88e90bbe 0x38ba0fdc6bb0ab1) (w 0x8662c3835506b6 0x17dc3cb86e514ad 0xcce0c889b0853f 0xaa219bc10302a9)))))))))) (q (q (q (q (w 0x8e601b823f0472 0x116e01b819910f5 0x300a23bc5691c6d 0x1e4c38f85c90b1a) (w 0x23e447484370bde 0x8e413e85690aca 0x26c447c46bb91be 0x301445a86bb1a22)) (q (w 0x162422d84db11a6 0x237c01b887b04fa 0x23e413e89b088b7 0xdc43d85891a22) (w 0xdfc10c8afc8d77 0x30c41098557116a 0x1aec27f84db11a6 0x8e42c48d1111f2))) (q (q (w 0x2ab41bf8af48433 0x16242f787950abe 0x22d447c88e9086e 0x1442b48565042e) (w 0x8e422d88c50432 0x178c462421991be 0x1ac447e882b08b7 0x16b42d7858d0b22)) (q (w 0x30a42818e050b92 0x1e4c4a187470e3e 0x10dc2f7878b0f2a 0x159445a88f911d2) (w 0x226c2be80510ad2 0x86446f823904fa 0x344414f88f88433 0x237c13e85890432)))) (q (q (q (w 0x2c1a10cc03710f6 0xa7e3cb878b159e 0x60416746bb8be6 0x9f40f0829f065a) (w 0x2b3c372803710f6 0x2f3c69146e98f2e 0x24743cb8acf0242 0x1ba42ac4ae78f16)) (q (w 0x2bd2374c5f30b12 0x13342f188c504c2 0x9860c682ff11fa 0x1fdc1d18ae711a5) (w 0x241407e810306a6 0x218c163837f1052 0x84c2af837f04c2 0x87c10b82190b12))) (q (w 0x1e545568051116a 0xbd42b288e91362 0x11dc3cb86e50652 0x21ec13e82390dd2) (w 0x51806e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,1805979735667294212),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,657604719426961424),(24,564567155771016743521914978452),(27,15772164273),(34,53330676514869),(40,1058472920924692601),(66,564564738657337360201624461447),(69,69823878703367138647023751),(71,579421832369903868309172002949),(91,175926223011865),(92,1031445275242733716),(98,15034212557),(122,25389877416323669033009156),(133,7416419867933875028103),(142,1540284404713701401),(153,1153045214430625945),(154,495452590437023782),(155,14362534021),(158,7140220298471078672558488222375959),(160,12138101729434332725256),(182,1657385140911349777),(185,66800826099900788803485832),(219,15089819494550180372486),(220,9445872500153832145056),(221,9298280538664746885158),(222,8120606758),(233,10773132750418941878276),(234,10773348923201055662084),(236,8449478083853298245780),(237,810742502202318980),(238,16040902862),(239,1026919682631049348),(245,2150190453584585897409895756611588),(249,10847144907794660253702),(252,1121523315238314152),(253,8781708652557031030952),(254,126455515504774),(259,8412530502476195242009),(260,6789163015433339699333),(269,130857454854279),(270,8121073758),(272,1058445428503257222),(280,1806001728584532012),(284,15772033192),(298,1035941177416278150),(300,1067474069577007252),(306,170427658133519),(308,15680227885003563122702),(321,175926222905361),(335,25300811814),(338,1787965337627713540),(344,51177427936563469212387987540404125700),(371,8781708652007141335112),(374,8302025743298712887456),(375,15385134029617613914138),(376,9298023808193998979227),(386,14314961665113761153068),(389,633896030576466285619334987938),(390,9335106449725394895010),(391,1139539361270186146),(394,563009333962194992),(395,3468402264857574031380),(398,13134536697924198768681),(399,7416419872882147139732),(403,30527775292244086355132436),(409,66524815949849),(410,153933305774088),(411,815239503753166984),(417,77378373754333815083688096),(419,80273342496835),(423,216060880781411),(424,887298196832829572),(425,896305396087570564),(434,11953868506667541897220),(435,31058303734152935824407730688187686110136752979972),(438,8560226109437932544153),(442,1031445275242299525),(443,1026937276964864197),(444,1026932878649892996),(445,1026937276696404100),(446,210014841978902),(448,15772065876),(453,1612345298024783879),(455,12027664488512367419398),(456,2150187984958800258232302042628102),(457,12027736550504854511622),(464,999917328669024391),(466,112163407962244),(480,14020583965641582223468),(485,66498963782546636447826053),(487,15053020595190753755202),(489,923326993851793540),(491,15772065892),(492,932334193106534532),(495,986377388634980484),(497,119860593524899),(507,130307430424748),(511,16913375373),(519,233662126604368),(521,7933005284632488460420),(522,129661352860747545828704270),(526,14430101654),(527,1076488417469587590),(535,8121016414),(557,16980467796),(558,14757800630218742456338),(562,89469181666159312782041096),(567,15827720793143261036564),(571,1693482668145828009),(575,4766675769978625512063443640320016),(589,124826092304153396034289690),(591,15053034108739421585474),(604,1071983720276877513),(620,1585320401255964704),(626,262472003526792244406432153644),(633,15034212566),(635,14021128846212858519629),(643,3579091739247529689110),(660,213861857525859),(670,3726512548007251353608),(677,10773389459995748507652),(680,119859250946199),(681,1121523314164293729),(694,1153058409174081720),(718,13429788191944442740780),(721,130307430383788),(722,1139534415481462938),(730,16040706222),(731,136897519493157),(747,1945622115810689074),(764,8120967193),(776,1022576255403432186992226877477),(782,1711436585126035516),(783,309517654471344368206515503124),(785,1657393389731881008),(800,1751936540138848260),(801,93698540142612949106049062),(802,1769950938648330244),(803,1787965337157812228),(804,4612100396326377136148),(805,1751958533056086060),(806,1823994134176776196),(807,1842008532686258180),(808,1603340847750471748),(809,15385147558010427047996),(810,113944985155359587564855316),(811,2150170654704944627616125928456236),(812,119996218156275477900427289),(813,1445714860523782161),(814,27716730918),(816,3318025),(817,3350793),(818,7674750867053080682629),(820,3481873),(821,3514641),(823,3252501),(824,1612345298024325127),(827,3449113),(828,1265555480655724552),(829,3514649),(830,3547417),(831,3189150858733708117910822758813858586238697476),(832,3318043),(833,3350811),(834,262463237744553761983627837444),(835,1013411081497002132),(836,8449455562006065258644),(837,3547423),(839,3252517),(842,3252519),(844,3350823),(845,19931643926),(847,3449129),(848,454899300049428518),(850,3547433),(851,1769972931565568044),(852,15237560077027937501210),(853,1783483730447679532),(854,14352044320389790793794),(855,1819512527466643500),(856,1842030525603495980),(857,14499618272979467206722),(861,8120942630),(862,153933775577108),(865,14056905428455328612372),(866,53332018634777),(868,3449143),(871,68726389661734),(872,14794766178158820032578),(873,14942340130748496445506),(875,3350845),(876,129202415255684),(882,3547457),(883,563017030879133756),(884,1058473471284486265),(885,37782953658532082641051652),(886,3318085),(887,28110329535436439895031814),(888,3187015),(890,3252551),(891,3318087),(895,37782658434060211594600456),(896,3481929),(897,2695289),(899,1603350193733673028),(900,218259904036963),(901,14610298737421724516418),(902,224307217989731),(903,1878069770868924493),(904,222108194734179),(905,1878068121400131634),(906,3318109),(909,80273342496875),(911,3481969),(912,12101519022649973981192),(914,235851754471449),(916,8188272734),(918,563003285574426694),(919,549498534475718697),(920,391858252256026646),(921,756685010740740136),(924,1026900988382969956),(926,900800198816596040),(929,107598124629404383504146473),(931,3514721),(932,954843394345042004),(934,864771401797632064),(935,1134987379439861884),(936,963850593599782998),(937,1035908187637710950),(938,684627416702812184),(940,15385071001765033975876),(941,3449189),(942,3481957),(945,3800484181232660586504),(947,3449191),(948,3481959),(951,7464233776522707283905759834374210),(953,1008886589873487968),(956,66527701893168),(957,4058720595962860273696),(958,810728206269186100),(959,11363505130768278126597),(961,1860053722890649650),(962,1387163114612752404),(963,107605761626495690282967060),(964,15385039458423552778281),(967,114861087508175736120287285),(968,1153045214430232671),(972,1117012568181407864),(973,563005482785480745),(975,37782916796572981440938016),(976,20804460594),(981,3137877),(982,25703104534),(989,7121204408760111628421),(990,8389320757),(994,8117490733720645353617),(995,70126110207819738898407560),(1005,1040449724912705683),(1010,25301868669),(1011,544968543817842708),(1022,8117526769116613181588),(1024,197370525311070),(1026,1035946125218201747),(1028,14094325903190494806141),(1030,66524480446484),(1031,60479649620016),(1033,14021128846212858257453),(1035,229256563884124),(1037,9150490359409638965264),(1039,544991083806138388),(1041,3791573151829844753678697739414803464728158229),(1045,123314344747336099095494722),(1047,13134545706772720951337),(1052,66524816048160),(1065,126455917699124),(1077,66524815818769),(1089,544994933439070225),(1091,163284725137456),(1093,1914089222039158820),(1095,1391671665264181284),(1097,851249055828189225),(1099,20804157465),(1100,68009936535594184767242373),(1102,12986944727637813633049),(1103,6493974569610130817105),(1105,1116972980930379896),(1107,14315051745353585434628),(1152,463922444504809545),(1153,2892057),(1154,846777897163497605),(1155,25636610142),(1156,1540282755446382614),(1157,114860497212369227316109380),(1158,37782658542155949037494313),(1159,25636356179),(1160,3416421),(1161,4058770140507771895876),(1162,1053947328648847525),(1163,210014103691358),(1164,11363577188362718978073),(1165,1387155418501259289),(1166,3383639),(1167,3383607),(1168,2547993),(1169,382835107532316694),(1170,25636610145),(1171,3416445),(1172,37783433305411993916112928),(1173,37783433354953239219109968),(1174,37783433354953239219109920),(1175,37783433323428041827393568),(1176,421967749281312230811522458248172875595780),(1177,25636585575),(1178,8117549265121833009292),(1179,210027525423126),(1180,23019110422),(1181,1540282755446104086),(1182,20804182038),(1183,20804460597),(1184,12544348973408069525524),(1185,3383679),(1186,3137917),(1187,22951944259),(1188,712789),(1189,1013428127551529110),(1190,3121521),(1191,4612235518062315143248),(1192,833250051756654632),(1193,8671014676764122095641),(1194,12147720312),(1195,1157562001754161216),(1196,833250047998459944),(1197,1612349146651205702),(1198,3137657),(1199,3448953),(1200,544988887534608416),(1201,563010432869728304),(1202,127006881923183),(1203,3121473),(1204,3137889),(1205,9445854489600122683432),(1206,1153058409375342761),(1207,4501469478079372591136),(1208,1544781406935744532),(1209,833250051756556328),(1210,549490835948273696),(1211,3121461),(1212,1153058407294894249),(1213,1603336998251692068),(1214,3416405),(1215,2892117),(1216,1044962121573015718),(1217,1445708812874547232),(1218,1445708813008764960),(1219,2629941),(1220,238718270457430036),(1221,127008023060630),(1222,833231906056503320),(1223,210015110414430),(1224,3449173),(1225,25692699239112873404039188),(1226,14094852763866106617878),(1227,208915598712924),(1228,29319845709414273399390228),(1229,67076719509569),(1230,833265441161150488),(1231,455616642962588512646844817481),(1232,66524010545172),(1233,123160269398222),(1234,1711436586065338413),(1235,25636610158),(1236,1873533183140954144),(1237,999917328266346631),(1238,3137857),(1239,2629753),(1240,66524815949856),(1241,562997786539589664),(1242,549499632041197600),(1243,2629943),(1244,292761466791313440),(1245,8633945523490613698722),(1246,66524010323973),(1247,990909029768831124),(1248,8744783632612264771732),(1249,169328347742228),(1250,3137905),(1251,3023207),(1252,16711122996),(1253,25636487219),(1254,139104864895060),(1255,16979525716),(1256,262470492037476332793191841836),(1257,136902620020788),(1258,109959216431156),(1259,869295893421146248),(1260,1445673074249875464),(1261,15385147566807594008612),(1262,1585320400987488321),(1263,436893148682518560),(1264,563003286044246048),(1265,25636429918),(1266,1044947826982305928),(1267,16040648878),(1268,3416373),(1269,1535786853340037188),(1270,30528992889958886600376340),(1271,495447640419729440),(1272,563006585048891472),(1273,3514709),(1274,9297843613625530097688),(1275,6641553030194527731764),(1276,7822144650911939199040),(1277,7895931627206777421888),(1278,88520954478656),(1279,1044936279962443912),(1280,3449209),(1281,262468981064678267941168398340),(1282,1013394038865428616),(1283,1013411081497002120),(1284,3383655),(1285,2941285),(1286,25636356187),(1287,25636356147),(1288,1711436586065240109),(1289,1531270607113969684),(1290,1153045214363574432),(1291,60479448416304),(1292,68726859538480),(1293,1477234008990973960),(1294,122060556427411),(1295,25637544030),(1296,563006582632611872),(1297,1720563080452825110),(1298,106115020038280),(1299,9445872482560236716185),(1300,1040445326731427912),(1301,292766964483670048),(1302,563017031751532604),(1303,1391681012522254396),(1304,136902620119112),(1305,2398346974700297814048),(1306,2398346974700297781268),(1307,7416311777694326096017),(1308,208915598639164),(1309,828750302635261961),(1310,7416419867933875028113),(1311,208915598770236),(1312,9298185943824139460677),(1313,563000534983131174),(1314,27716984929),(1315,27716984926),(1316,16712032380),(1317,828750302635163781),(1318,3800322039550977507336),(1319,170430141210649),(1320,3449175),(1321,83021517217874),(1322,1724930340168548422),(1323,175928370536496),(1324,3449161),(1325,29319919473868721810046984),(1326,3137847),(1327,67076517937190),(1328,1153058409375146137),(1329,29319845686892426971840520),(1330,208915598712892),(1331,15772065916),(1332,37783433305410893599178784),(1333,169328817643556),(1334,252563344724350999821138575364),(1335,1603349094557589540),(1336,193520556818449),(1337,486428896494166033),(1338,20804558886),(1339,20804182054),(1340,7674768860557446594696),(1341,10134429749),(1342,23690428510),(1343,68726255525980),(1344,95668787273862),(1345,27918311521),(1346,1724931989905834064),(1347,68725987049552),(1348,1400671166997897238),(1349,3210102802481169088534),(1350,10920927384338698674214),(1351,292760366608547862),(1352,25637412989),(1353,8389599319),(1354,208915598770268),(1355,20805115957),(1356,68725986705446),(1357,25636380731),(1358,13134568224770857803817),(1359,3210116313280252510233),(1360,1711436586065633372),(1361,8412616123095850721344),(1362,4612122914324849532953),(1363,1585320401322975264),(1364,4612235516959917572128),(1365,175926223011881),(1366,3514697),(1367,2695465),(1368,115466436739913713866776636),(1369,68725986730022),(1370,1711436584052031539),(1371,3481897),(1372,12101424440460527869977),(1373,1585320401456857105),(1374,1441205211434975257),(1375,12544240884268099321929),(1376,136901278072884),(1377,3121493),(1378,1026930674592751688),(1379,9445872500153832251552),(1380,12101392913613734617113),(1381,8412616116498780954676),(1382,15385147574503101579341),(1383,3547447),(1384,29058547750),(1385,8634116660276118233255),(1386,1026919679476473908),(1387,210014909079601),(1388,1477234008990990344),(1389,12101501001654193168409),(1390,1387155418031357977),(1391,68725987049545),(1392,3547445),(1393,1535774205734584345),(1394,1026930671908069381),(1396,1032498819066746063026261762116),(1397,1477234008990990404),(1398,37783433354950489835978772),(1399,114860497212369227316109332),(1400,1603349094557589572),(1401,30528956027997586176131104),(1402,12101519022650443767878),(1403,12101519029247849078854),(1404,2924873),(1405,10920927390936103985190),(1407,11363577184513824161817),(1408,46732801212441),(1409,25636487251),(1410,2695449),(1412,109960827248721),(1413,8117414157133011886213),(1414,756683907134595081),(1415,20804059161),(1416,171154379704025096),(1417,9187383865151929393300),(1418,77380587534779238151618708),(1419,188572754436118),(1420,1585320401323089945),(1421,10920927384338228887560),(1422,554659404659050867546205044872),(1423,67076517961766),(1424,905324690909896837),(1425,117661972824128),(1426,136901277941812),(1427,1927609368179417180),(1428,2695489),(1430,1013430876397371487),(1431,1441220604597805088),(1432,15384967400829514850324),(1433,196819494412329),(1434,124523971655819917963730985),(1435,10920801280799883444249),(1436,210014909030494),(1437,4464494909193460293652),(1438,1121523316177813670),(1439,3121509),(1440,4612140928723895943204),(1441,123709488226502),(1442,123709756727494),(1443,37480611392548597437677612),(1444,114861087508179586625798212),(1445,67077121941551),(1446,846777897162416149),(1447,33551491928950896100589612),(1448,25636380763),(1449,563006585048530982),(1450,24093081710),(1451,25636610135),(1452,196270208417840),(1453,196819494412358),(1454,202317388111920),(1455,1612356293946564678),(1456,1711436586065633340),(1457,130857387212871),(1458,138552827412575),(1459,210563725131824),(1460,828750302635278469),(1461,117111142907997),(1462,846777897163456665),(1463,15053020599039849799746),(1464,68727597662268),(1465,8302034753246612496544),(1466,8389320789),(1467,8389599326),(1468,846777897163235461),(1469,126458065182804),(1470,127558852092039),(1471,544979540276461576),(1472,1657385141381111849),(1473,563006584579031088),(1474,4612235516961729675312),(1475,1477220814515478536),(1476,238051180060713),(1477,1013430327111630998),(1478,563009333223882800),(1479,4612172457769578135569),(1480,12101424440460393652241),(1481,1612349146651205670),(1482,3375225),(1483,8560329696077853819015),(1484,684626311486185496),(1485,1134986279256465449),(1486,954842291477291049),(1487,1026899886588960809),(1488,1657385142790520909),(1489,1603350193599430724),(1490,1135032455792238659),(1491,14020660528483909926972),(1492,1612349146651205673),(1493,210027525423129),(1494,24696938544),(1495,108202661339683947062591529),(1496,108209781791927237704228900),(1497,1071983719337238694),(1498,1531274456948449300),(1499,210014908588079),(1500,1261054627055607827),(1501,1711436584656314453),(1502,549492487162134560),(1503,53332421550112),(1504,20803928083),(1505,20803952659),(1506,1261025489527668755),(1507,544961945942654984),(1508,1860034480363323417),(1509,1531277205727518788),(1510,3579091739247865233428),(1512,307041169708493863709275947074),(1513,307041169782294350802996265026),(1514,25636487265),(1515,210027525890142),(1516,210027526414534),(1517,1860038328989302806),(1518,20804755494),(1519,63477776469382826567143025407556960300),(1520,11363649242107861958661),(1521,210013029539887),(1522,99135643833552435346219033),(1523,1396143375027191815),(1524,1585320400853245984),(1525,1657384042876239951),(1526,24696938576),(1527,126035018141778573951123477),(1528,8389599335),(1529,27716730902),(1530,23690199062),(1531,17614096554156082120664081284723015724),(1532,66526963695648),(1533,8302025743298712903840),(1534,1711436584052031547),(1535,210027525054511),(1536,13134568224769045602309),(1537,15772328060),(1538,127008492937417),(1539,195720251220004),(1540,1612345296145506342),(1541,170427591024662),(1542,30528992813381748808515604),(1543,170428396429350),(1544,1612345298225864751),(1545,10330559509787811454981),(1546,544994935318528068),(1547,6896281739058667973788143892611076),(1548,13208332681420103868489),(1549,108211847827261846859669536),(1550,544953148775759880),(1551,544953148775776264),(1552,1603340847884836932),(1553,495449291633532976),(1554,1603336998922854436),(1555,25636462686),(1556,25636356155),(1557,869295895300309140),(1558,13134536697925876686916),(1559,544953148775776276),(1560,1071984270166909129),(1561,1612345298225651719),(1562,14094897806459651350560),(1563,1612459098283761702),(1564,114861087508179586625601596),(1565,108312969494662),(1566,107599010086635118155767844),(1567,10330505466592283009044),(1568,1441220604597854240),(1569,10551758312384275628054),(1570,1026940575633997924),(1571,10920927381589449711621),(1572,207262304305184),(1573,8389599329),(1574,18135842874288826065534996),(1575,14966300793),(1576,981901280825409620),(1577,118207567093831),(1578,8120705041),(1579,25636487227),(1580,2941049),(1581,579421832775745762476176982148),(1582,12064648055249806393410),(1583,14905446628855839596585),(1584,981902380337037398),(1585,56631627595814),(1586,7564052382712339792012),(1587,1531274456948449348),(1588,2398346963153747886100),(1589,76171477234214174658658464),(1590,495452590638350377),(1591,21542715414),(1592,1540340480276619286),(1593,1950076232515371016),(1594,1715930838434857028),(1597,954847243642388564),(1598,8560329699926614810760),(1599,20871880801),(1600,1585320401323024416),(1601,968382781737549958),(1602,2941239),(1603,14942340134597927993410),(1604,14610298741271156064322),(1605,13209264929288661360678),(1606,20871757918),(1607,1008921229187940551),(1608,12987070831177568526368),(1609,9445602263833815416977),(1610,233653603532848),(1611,15385147562959034818628),(1612,1878060425020194884),(1613,13208364209366475923529),(1614,21542354966),(1615,1711436585126035547),(1616,1040453574143320214),(1617,70126110207819738898301060),(1618,1044962120431894662),(1619,1044949476249747589),(1620,70126110207823587592184006),(1621,544988887400448032),(1622,29319919527918515347783700),(1624,7674750867053080666247),(1625,111234384876643507996762153),(1626,8620910554218544978298013603348521),(1627,4501501003276764282912),(1628,8117490733720645304465),(1629,15053002578593220976646),(1630,106397573627092320303743008),(1631,108210667235642776568061984),(1632,13134644785966536564809),(1633,828761847977156758),(1634,14899929159),(1635,12027664488512367419431),(1636,170431214927919),(1637,1396172512689307655),(1638,421967749342159459622477478531062644752388),(1639,1612345298024800335),(1640,495449291633590304),(1641,1585320400517718048),(1642,563003284097769510),(1643,12544240884268098854917),(1644,14020088513050138124341),(1645,3088737),(1646,9445746397715132653728),(1647,563009333962178640),(1648,1724945734069534770),(1650,7416419867933875011729),(1652,7416419879479216906373),(1653,210563859578960),(1654,549498535080083536),(1655,1035941177416278153),(1656,1035949974515990728),(1657,1720502064537452638),(1658,29319919527919614859411478),(1659,37782658546663396620116021),(1660,56631627595846),(1661,6789217058628868120709),(1662,828750302635237509),(1663,1657384043010195473),(1664,12618036865013211799574),(1665,25636429921),(1666,463924094107779104),(1667,188022797295701),(1668,828750302635262087),(1669,544988887534764112),(1670,563005484933185584),(1671,756688860038086696),(1672,1121527164670107745),(1673,1477220814515544081),(1674,633901773343188453965512908825),(1675,107606942218116409841975316),(1676,12544240884268099248148),(1677,1603340847884836900),(1679,8389599342),(1680,1531276106215890964),(1682,29058572310),(1683,2924665),(1684,16040706225),(1685,19949194593122984313012228),(1686,7674768869354546274440),(1687,8120606745),(1688,66524815949841),(1689,3088695),(1690,66527366127657),(1691,8255381526),(1692,8120606742),(1693,563016480653590596),(1694,169328817643540),(1695,999917324977979526),(1696,83022926888985),(1697,563005483121025065),(1698,4612181467719021535264),(1699,7859069662060277170216),(1700,9187491980684071280800),(1701,9187491980684071280793),(1702,15385147560759206117436),(1703,981897982155882520),(1704,828755250907390085),(1705,1153045214363123867),(1706,8634089656273023344775),(1707,1153045214564941977),(1708,68723973562421),(1709,120960574890117),(1710,1013431976714698897),(1711,122060220080181),(1712,66524815892497),(1713,1540401503171960854),(1714,34714098371530974360876913147404806476809793323014),(1715,1153060608667254977),(1716,14020088513049064284205),(1717,1585320401457192977),(1718,51682885673013),(1719,20804984882),(1720,7416419872881677353108),(1721,7121298999747529801873),(1722,7932928713543084351635),(1723,8117414157133347471493),(1724,175926222856217),(1725,9445746397715132317841),(1726,2924853),(1727,8301904129062719373460),(1728,9187491964736656031892),(1729,436900847075991577),(1730,20804182041),(1731,1153058409173942441),(1732,29058850869),(1733,12101555048698482335814),(1734,292766964483620886),(1735,1121502420356219028),(1736,1441187617638187025),(1737,170431214952489),(1738,9187518998432538239112),(1739,1121523865665151129),(1740,2150158273189152981948456065581074),(1741,20871856238),(1742,1878068121400131637),(1743,175926222913561),(1744,29058572313),(1745,14899929223),(1746,210021687181415),(1747,118210788909191),(1748,127558852731015),(1749,136904701452423),(1750,1013411081496985736),(1751,1720443784515035223),(1752,1585320401456799761),(1753,15385134050510482612274),(1754,15906668685),(1755,1585320401323090000),(1756,120960573808661),(1757,2941237),(1758,7416352313939464470676),(1759,1153045214430617760),(1760,202316381265968),(1761,8301904129062719357064),(1764,991319),(1765,114861087508179586625536036),(1766,981897982155816976),(1767,462804790410955565399615852606480080601094),(1768,202315508604967),(1769,126041880375618785197236244),(1770,36573990994972748963717145),(1772,292766964685078550),(1773,8191322730618124664967),(1774,59152795997940253360276976861945643044),(1775,1040455223679312073),(1777,209461327659056),(1778,563017027993174061),(1779,8634089656273022886021),(1780,1261043631469543432),(1781,1585320401457225760),(1782,13909331475868269846596),(1783,28991873121),(1784,3969679664935280474793129573946818688950059052),(1785,1116976830227726456),(1786,25692072013785570260287513),(1787,252559716987521837668862312452),(1788,8412679160296561352741),(1789,75263048690887397167366297),(1790,55617081717386495296479377),(1791,9298059812248247607377),(1792,2150158272886700134584118252052486),(1793,51177306242105847302383458256748167174),(1794,1657385142522028080),(1795,210014103674967),(1796,6789163015433339715719),(1798,262470492037476332790507159556),(1799,1139532215585275928),(1800,11363649242107862130708),(1801,1387164214124421140),(1802,8560118009301034123397),(1803,9445746396615688069273),(1804,262472305979671137239970709570),(1805,51510120437479476006584577754678140981),(1806,207266130001999),(1807,1044962121572753543),(1808,17614096571487847391846150224063021060),(1809,990909029500002437),(1810,8117526773515532419205),(1811,13134536681430517702697),(1812,881506398985849658978429337620),(1813,1925311),(1814,130857454854183),(1816,767615918434168576065600299017),(1817,10920927384338698674184),(1820,828750302635278483),(1821,828750302635253896),(1823,170431214854169),(1824,25636610151),(1825,27716984935),(1826,68726389776432),(1827,1261021641035620360),(1828,1333122117772058632),(1830,10330559516384411435016),(1831,193520556802128),(1834,210014909087841),(1835,210015110414433),(1836,210015110357089),(1839,2535571103424878000936832075251758),(1840,163284389371945),(1841,7932928701997742456979)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2689477,get4 s2689477 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2689477 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7842ec85db0375 0x14447c85690ab2 0x8e401b887b0b12 0x1a4c12686a680a3) (w 0x172c30581f31bba 0x18b402385ad0b5e 0x2fcc1948c290c5e 0x9f444d857d053e)) (q (w 0x14426a81ff0a7e 0x1e5c372856511d2 0x1e2c4a1878d1222 0x8e401b887b08ee) (w 0x218c3028b1e8377 0x237c31985df11fa 0x1ba447c8d110c06 0x6ec2ac81e1042a))) (q (q (w 0x14426a82390b12 0x333c66489d080a3 0x172c30583eb04a2 0x2d742e38c570b9e) (w 0x226c2be85a91266 0x247c02888f104fa 0x300a0ddc9431412 0x4b436c421385fe)) (q (w 0xaf42384217825e 0x8e601081d28433 0x98612682510a69 0x1e4c38f81bb0f15) (w 0x21ec13e83290bde 0x17bc3cb86e5006e 0xbdc17e86b08377 0x1ba64c3832888ef)))) (q (q (q (w 0x127a414c5a9101d 0x28e40f885b1036e 0x18ac31682c10c32 0x250c4f4892714ee) (w 0xca436d86dd123e 0x218c17f8605055a 0x226c2ec85df11fa 0x23c401b887b04fa)) (q (w 0x23e42ee88c500a2 0x25c1e240378376 0x7a460482c880a3 0x1e2c5048797159e) (w 0x261e1ad882e8377 0x1aaa573c4af1491 0x12ac30b4afd8d1e 0x115455f4b078c0e))) (q (q (w 0x17602e8da69657 0x226c2be85ab13a1 0xcbe15e832e96bb 0x2eba5e7cd4311f9) (w 0x282e0e58d1b1416 0x7ee11f858903f5 0x1e6c18182fb1415 0x23a45d7c58d1417)) (q (w 0x21240fd88f10bb6 0x7ee16b82df10c6 0x246c57087a9147d 0x1e6c42482e30fee) (w 0x23a446282ff0b1a 0x177c2ed85dd10c6 0x180c52481fb10f6 0x2926721879c83f7))))) (q (q (q (q (w 0x176c474858d0c2e 0x18142ee88c5095e 0x3444478863511fa 0x7ec2c4863911be) (w 0x24ec3d6862e83f7 0x2c5e26d8121162e 0x380a601c2ff0089 0x364c16082cb019e)) (q (w 0x26945b081f1055a 0x2b3c30282ff14ee 0x1ebc49387b715c2 0x2a5c2ac4c099c82) (w 0x39044784a978b12 0x250c3d48acf152e 0xbfc3028b610f3a 0x7ec43d85df10c6))) (q (q (w 0x23a20fdc5d911fa 0x7ee0fd8a978bb6 0x31de2c6843719bd 0x1d9c68d82010a91) (w 0x1d6c65a4c799222 0x1e743d187a51412 0x390c3ab4caf8a4e 0x212448688b4996b)) (q (w 0x24360fd85690ace 0x22d465785731091 0x16342d48c770c2e 0x2b9c48688f10c0a) (w 0x177c2ee8863118a 0x24362ec88fd03f6 0x6b41a282f51681 0x159c42488b50396)))) (q (q (q (w 0x23f40fd80370ad2 0x18e42ee88c50bb2 0x177c431890d11be 0x2b9e1c28b5a921b) (w 0x31de1ad8cb50a65 0x2122657c5270b1a 0x32bc45a85731416 0x218c48688f10b1a)) (q (w 0x7ec2ee88c50bbe 0x3902486c5d911fa 0x2a5a505c7690f66 0x64c4b7490d921a) (w 0x10dc6db496f89c6 0x177463b88c4952f 0x22d42ec88fd0b1a 0x15bc47485270ae6))) (q (q (w 0x31de0fd856911e2 0xeb2657c0950fa9 0x334257cc53315f2 0x339e2d48ce389c6) (w 0x212268ec199086e 0x4140ab4c7798ee 0x17645e788629a47 0x31dc486887b0bbe)) (q (w 0x163c4e8490d91d2 0x24ec3d64bcf8b22 0x31de48389391277 0x369e30b8ac3157d) (w 0x2d6a52aca551671 0x10cc2e44db79416 0x17443b38c9a9b8b 0x16a459c8a550f62)))))) (q (q (q (q (q (w 0x176c4864385870a 0x2dae1aa8b6a921b 0x390264dc1cb057d 0x378c5b04dc794ba) (w 0x39044d683289baf 0x7ec2ff890c9bc3 0x24361ad846c83f7 0x3846f1c4c708e5)) (q (w 0x38be15286aa9c17 0x2e4a4cfc4af133d 0x152c2994e3583c2 0xabc15f454b8a6e) (w 0x137c2d886289c6f 0x3b41ad8b309c7b 0xd6c2558c669c97 0x394e3268c5e9ca3))) (q (q (w 0x396e0e580ed0589 0x39760e683630a6d 0x1c2c0a180d50c8d 0x304c26c80ed15fe) (w 0x2b8433e889b0afa 0x3563ca87470f2e 0x1fda59dc0ed1675 0x1b941968c138322)) (q (w 0x7ec47c85f70f2e 0x399e42482931ccb 0x3452734c5b91a3d 0x7ec47c86370632) (w 0x23f4523878a9a2b 0x237c733887b1a2a 0x23e442487f70bee 0x10945968e6b83f6)))) (q (q (q (w 0x6343c9871f0b92 0x249c2c68617094a 0x21ec68a88fd0c0a 0x237c2fb878d1cce) (w 0x7ec47c87f71092 0x39b6226851c965b 0x38645f28e6f916a 0x63446f889b0afa)) (q (w 0x29d2738c7d5094a 0xfb46128d3b0402 0x2ab44888acf1ce2 0x135414a8e1d0f2a) (w 0x249c2c686170922 0x21ec68a88fd0c0a 0x237c2fb87970f1a 0x29d60fd88f90fee))) (q (q (w 0x29d4738c5bd1a3d 0x345447e8b2d1cd6 0x212446f8e6710f6 0x29d60fd88f90fee) (w 0x84403c807308fd 0x15f425589d1049a 0x23f223fc3e91136 0x21ec596cd1516ee)) (q (w 0x4fe09f82109ce7 0x34844e882fb1231 0x23142f4886301da 0x16542c985af0b5a) (w 0x15f42e485c70bce 0x25f43cb8ae11136 0x17dc3c9871f0f1a 0x39d60fd88f90fee))))) (q (q (q (q (w 0x23f43028e690c31 0x249c46f887b1a2a 0x23e43fb85f70f1a 0x17a44314e6983f6) (w 0x16e430b847f05f6 0x1a947348d1f0b5e 0x39d42038605124e 0x21ec68a88fd11d2)) (q (w 0x237c2fb87970f1a 0x11fe3fb81fb11f2 0x11fc734c5e71189 0x23a44248e671cd6) (w 0x2ddc47c447f94ea 0x16ec68f4e6b83f6 0x249c30286191ceb 0x7ec47c85f70f1a))) (q (q (w 0x274417588969cef 0x347c2dd86170922 0x2b3c44d857d1cee 0xa041458e6b0c0a) (w 0x1e5c43d8d1511fa 0x17dc3c6892711be 0x39de0fd88f90fee 0x102c4698ab905cd)) (q (w 0x185a173c58909d2 0x39e62c98ab98966 0x249c73582e71cee 0x23f43028795155a) (w 0x17dc3c6887b1a2a 0x1fdc0fd88f911be 0x23a473488f111d2 0x23f43c589431c82)))) (q (q (q (w 0x17dc733887b1a2a 0x1fdc0fd88f911be 0x39c4424847f14ea 0x21ec68a88fd08fe) (w 0x7ec47c88df1cce 0x23e2173c7f71092 0x11fe3fb81fb165a 0x139c32cc6590e15)) (q (w 0x1e5c33e889b0afa 0x7ec47c87f70bee 0x29d646f887b08fe 0x2cb620385ad0b8d) (w 0x11fc5968e7914e9 0x18143c9871f124e 0x1e3443d8d1511fa 0x7ec47c88df0bee))) (q (q (w 0x179c474447f8fee 0x39cc47c4a758b1a 0x39a63fb884903f6 0x23f2738c4e713a1) (w 0x231443d8d1514ea 0x237c73382e708fe 0x386253ac8490fee 0x185c2e4849107d2)) (q (w 0x11fc7348b2d14ea 0x1c7c493889b0afa 0x345447e86050f26 0x17dc3c68e6710f6) (w 0x21240fd88f911be 0x23f223fc2e70fee 0x1fdc43d8d151cea 0x196253ac1fb11f2))))))) (q (q (q (q (q (q (w 0x387430b84910966 0x226c2be8e6b14ea 0x23f430289270cfa 0x17dc3cb878d1a2a) (w 0x21ec3fb81fb11f2 0x39d423f4a7591be 0x399c43d8d1511fa 0x23e43fb884911be)) (q (w 0x1e41d94e7383f6 0x226c2be8e189ceb 0xfa473a8e6e9cef 0x13542488e7707da) (w 0x387430b83c11cd2 0x6d453a88c51ce6 0xb9c23f82950faa 0x21ec68a88fd0c0a))) (q (q (w 0x1e544938aad1cce 0x1fdc42485f70f1a 0xb9e46f81fb11f2 0x2dba1e0c5e510c5) (w 0x2464431447f8d62 0x140c25389d10bca 0x226c2be85af0b72 0x29d62c785910fee)) (q (w 0x11a42358531027d 0x171c31485010b9a 0x4fc2d68a74827f 0x25f43cb8ae10d4a) (w 0x1d1c3c589430f1a 0x17dc3c9871f0f2a 0x29d63fb81fb11f2 0x16bc431891913a1)))) (q (q (q (w 0x137c26d85c7040e 0x163c53a84ff09ae 0x226c2be852b0b22 0x1e4c38f879715c2) (w 0x7ec47c87f70bee 0x29d62f088e89233 0x10ac32c49199232 0x19f444d857d0a12)) (q (w 0x1e543a384d90f2e 0x7ec47c87f70bee 0x396c43146598b1e 0x14ac32c84db040e) (w 0x1fdc2fb879715c2 0x246453a81fb11f2 0x16e45ef491991fa 0x226c2be813f0b5e))) (q (q (w 0x1e344be87970d4a 0x1e543a3878b1286 0x23e42fb87930e3e 0x1fdc48c825103f6) (w 0x218c0768654827f 0x4fc27e84db040e 0x7ec47c87f70bee 0x19406a413f8a56)) (q (w 0x218c07681cb0292 0x196426f84db040e 0x19f4295858f027e 0x23e43fb85f70f2e) (w 0x35647e8a7503f6 0x4fe3fb819305cd 0x135c26f8c5713a1 0x142232ac89b0afa))))) (q (q (q (q (w 0x17dc3ca8747027e 0x4fe0fd88f905ce 0x1e2c4a1858f0ca9 0x19560fd88f90bee) (w 0x196635581e70c8d 0x246627e8b0308d1 0xfbc48c83f11955 0x135c26f86550ede)) (q (w 0xa2c2dd85bf027e 0x25f444d80d50502 0x1c7c3c589430f1a 0x212417385f70f26) (w 0x23f422d81fb11f2 0x3754533886281ab 0x23f453a81fb11f2 0x35447e845b0fee))) (q (q (w 0x138c73540d59092 0x185a06ac2e701aa 0x218a09fc6070922 0xbec30c42e78bd6) (w 0x19564e883ef8c12 0xf0248cc42b13a1 0x16bc3554a7585fa 0x129417a86249607)) (q (w 0x243c507846b0582 0x1e2c570897d1286 0x3b42f987970f1a 0x299c2f18863118a) (w 0x161c732887b0c6e 0x237c3fb81fb11f2 0x9244e84bdf91fa 0x183416085ad07da)))) (q (q (q (w 0x18bc236846b0c16 0x2f8c487862d141e 0x1e2c570897d1286 0x3b42f987970f1a) (w 0x299c2f18863118a 0x23e444d857d17be 0x2f7e47e87f703f6 0x2f7a68ac6051671)) (q (w 0x2f7e0fd88f916ee 0xb9a4a9c56b12a5 0x122408982cb055a 0x3756146832885cf) (w 0x10dc09e4e5b8602 0x171c12585c0827b 0x22d41bf813c8497 0x78447889530abe))) (q (q (w 0x18b414f89e31a6e 0x1e2c4a180d50b12 0x17dc3ca8747155a 0x7ec47c8bdf0fee) (w 0x254e0cf8b2e827b 0x12da1e0c0ed0781 0x4f25efc6d10e6e 0xfb45ef4e6589d6)) (q (w 0x17241928b3a9ccf 0x1c7c1f483f107da 0x1aba59dc5ef0f26 0x2cb462b828d050a) (w 0x1cd438a86ad0b5a 0x226c2be8b3b096e 0x1e4c38f878b1286 0x17bc3c6897d1a42)))))) (q (q (q (q (q (w 0x7ec47c83c1027a 0x23f43fb85e510c6 0x16b460b89308e6b 0x11c0128a7505ee) (w 0xb2c57f87e70c56 0x17542e688630592 0x1cd423584710bca 0xf0444d857d1786)) (q (w 0x25f43cb8ae1159e 0x17bc3c589430f1a 0x7ec47c87f711fa 0xc6471583408e6b) (w 0x63439a887b0c6e 0x1af446f88fd006e 0xf042f787970cfa 0x7ec47c88fd0fee))) (q (q (w 0x142a1e0c8fd08b6 0x138c09e445b895a 0x1cd615282ca8d7b 0xf5a1e0c6bd0781) (w 0xf0409e813f0b1a 0x2cee353869287af 0xcf2732ce6511a5 0x8fc734c3110642)) (q (w 0x35416980370486 0x39be20583ac9cd7 0x39aa173c2e71189 0x304e609887b031a) (w 0xa142dd8ab913a1 0x226c2be83d71362 0xf040fd88f9134a 0x310431585ad05ce)))) (q (q (q (w 0xf04302813d09aa 0x237c0d68e6a87af 0x39be2038e6e9cd7 0x250c1eb8e6b10f5) (w 0x1e2c3728acf124e 0x23e42f887970f1a 0xf5e6098e6503f6 0x7ca609c58d0b81)) (q (w 0x39ae2d78b3b9676 0x18ac72082cb008e 0x246c18182fb14ee 0x3540ff87f70afa) (w 0x1e5c5708acf0c0a 0xf042f8878b1286 0xb9c15681fb11f2 0x218c732813d09aa))) (q (q (w 0x17c43cb8acf07ae 0x35635e81fb11f2 0x2e5209ecb5f1265 0x2a4c53342e797e6) (w 0x12221e0c1fb11f2 0xf04469890709aa 0x23e42f8878b1286 0x37921ebca6703f6)) (q (w 0x79c32386ab0602 0xacc302889b0afa 0xb3c13382cb056a 0x4b436c80190226) (w 0x82235ec0d5025e 0x1b6435e884905b2 0xf5c097812d0442 0x21ec3158797159e))))) (q (q (q (q (w 0x17c43c589430c0a 0x234c0fd88f914ce 0x3540d380d50782 0x886188833c8413) (w 0x39a21e0c10301a9 0x8fc10481b305aa 0x82606a80370486 0x6340d8886b0fa9)) (q (w 0xf5e0fd88f901aa 0x38414b8caf02a9 0x1b9406a880d0652 0x1e5c56782cb0226) (w 0xab40fd88f90be2 0x17c46c487968d7b 0x218c0fd88f90fef 0x18ba657c8df0412))) (q (q (w 0xdfc26a8b5b1cd6 0x17845ec848911d2 0x7fc35e8a7505ee 0x1e2c4a18a090afa) (w 0xab416580470226 0x17c43cb8acf14ee 0x82443181fb11f2 0x17842bd46bd87ae)) (q (w 0x23c4232855f0732 0xb946c982931c62 0x16241eb86bd1092 0x78406a8ae10d4a) (w 0x17c43cb8acf14ee 0x218c0fd88f910f6 0x23f465788d30412 0xb423943d791be)))) (q (q (q (w 0x11c0db8e1888cb 0x18ac2088491093e 0x29dc483880d0596 0x186451c83f1055a) (w 0x250c1eb860505fe 0x1e343c58acf124e 0x15f443d85f10f2e 0x237c10488631136)) (q (w 0x359a1ebc1fb11f2 0x161c35ec637099a 0xdd608783748b0f 0x218c2c387bd11f9) (w 0x364c47847bd8412 0x2f666b7848894eb 0x2a445ec4caf855a 0x250c15687bd11a6))) (q (q (w 0x17c43cb878b159e 0x218c1eb858711fa 0x7ec47c88df0412 0xf5e2528a968413) (w 0x161e0fd8dc911f1 0x27423dec5cb0a91 0x1b5418348df8812 0x4a46b146d58c96)) (q (w 0x4ac32344dd89ba 0x1b940cc832a952f 0x23e46b1c5f70f2e 0x359e43d820903f6) (w 0xca453b8201057d 0x8063728acf15c2 0xb5401b818d0441 0x36261048abb01aa)))))))) (q (q (q (q (q (q (q (w 0x36243ea81af0441 0xdc2fb87950e8e 0x35416a81fb11f2 0x2546b587d48443) (w 0x8846b34d89916a 0x157c1bf8ad89bcb 0x16240f081e911e2 0x38ac6f24e318412)) (q (w 0xe6456c88b49bcb 0x23c4101855f06fe 0x29dc6c982bf03c2 0x1e545678ae1155a) (w 0x162415685f10f2e 0x23e42c388d30412 0x3794431884903f6 0xb7404d89d68407))) (q (q (w 0x35c46c4822293af 0xafc07081e10386 0x1d1c156880d14ee 0x1e5c3ca8acf15c2) (w 0x37944318209006e 0x80c16e81fb11f2 0x23e42f88d6701aa 0x37944318a7b03f6)) (q (w 0x23c201bc1fb11f2 0x16240f081e91766 0x9fc2578b468407 0x15f419685050492) (w 0x1f5256cc8490412 0x3540c681a1146e 0x2b641c04bb38412 0x21241018c0f1766)))) (q (q (q (w 0xf043cb8acf0dca 0x80e43187950e8e 0x824718820514ad 0x2ab43cb86e51092) (w 0x66456c42058f2a 0xdc1048205181e 0x1d1c3cb8acf0dca 0x80c45a83810f2a)) (q (w 0x218c01b858711a6 0xcb412486aa8407 0x79c0cc80190c8e 0x1b6415982b503c6) (w 0x4bc09682cb059e 0x1b9456782030226 0x35444d857d0f2e 0x82401b858711a6))) (q (q (w 0x7ec47c85f71092 0x23144cf8a668407 0x7ec47c88b50bd6 0x35c2102c8e90412) (w 0xb1c0eb8205042e 0x161c46983c10d12 0x80c16c803705ea 0x29d2101c0d510c6)) (q (w 0xd6c71442059316 0x22d42f088e90396 0x212446280e1040a 0x151c60d8b5c840b) (w 0x23a41bf88f10a4e 0x129c2f0848b1316 0x234c5d985051bd6 0x23f417b82fd0b0e))))) (q (q (q (q (w 0x1d1c3c58a0905fe 0x84c46285f70f2a 0x23e41018209006e 0x78457d421783f6) (w 0x1e14411837f0abe 0xd6c4c3831d11e2 0x226c2be85890396 0x25f43cb8ae10d4a)) (q (w 0x1e54556878d1222 0x7ec47c82090bee 0xbfc47e85e111d2 0x80c01b8213118a) (w 0x81410b43819092 0xbfc47e858711a6 0x24443cb8ae1159e 0xdc10985f70f1a))) (q (q (w 0x22d40fd88f90406 0xab46b742058702 0x1e5c5678205042f 0x7ec47c82030bee) (w 0xe6c245420590f6 0x109c6e886aa8703 0x12b422c8a030c8e 0xd6c68c8be108da)) (q (w 0xab453b85e111d2 0x1b6401e8381116a 0x15f4070810101ee 0x161c46980d51136) (w 0xbfc47e82f705fa 0x25f43cb8ae1159e 0x17dc3c9871f0f1a 0x23e41048213118a)))) (q (q (q (w 0x274201ec87b03f6 0x129c3ea8283085a 0x14142848deb0346 0x15f404d8bb302aa) (w 0x35610480d51136 0x129c213825f13a1 0x14142848deb065a 0x664104889b0afa)) (q (w 0xf406a88b514ee 0x2b3c37282f705fa 0x17dc3ca87470f2e 0x82401b8213118a) (w 0x21ec0fd88f90406 0x21ec1018a7b040a 0x88201bc1fb11f2 0xdc121823f0642))) (q (q (w 0xf612885c8806f 0xf841ee84f50911 0x161c469820909f2 0x23e401b886314f6) (w 0x694691403783f6 0x7ee1ad8ae881ab 0xde01b84e30411 0x191a101c35b12f5)) (q (w 0x71c357420581de 0x66c43542098da6 0xd8461684688427 0x8fe24a87828443) (w 0x12da121c40d131d 0x102c1214381879a 0xf06331807e8487 0x8421e6c6071459)))))) (q (q (q (q (q (w 0x1940a243dd80e6 0xf86304861880cb 0xb12216c2490da9 0x1aba24ac2fd039e) (w 0xc44018457d8566 0xf82018c2d50206 0x69401843e185f2 0xcf60d2833c8063)) (q (w 0x161e00d80210421 0x160e2c285830f05 0x162631b82d5144d 0x1b66202840d0b81) (w 0x24c23c2c5af0c5d 0x1f560e582ad038a 0x1e0a411c6d30e21 0xa0435547118e22))) (q (q (w 0x12ac38548498516 0xbec71b48638966 0xe061e4838090f7 0x270a354c17f0d51) (w 0x173c30b489b8392 0x231616a82c6916b 0x2cb42488dc117bd 0x23a60f4854c91a7)) (q (w 0x189e31385a90e21 0xc3a122c0370489 0xdc48a430f806e 0xc3601b830c8e23) (w 0x42005c0370015 0xdc00a4011806e 0x23e01b808e802b 0x26ea478c03718b5)))) (q (q (q (w 0xdc6aa48f9806e 0x245601b8de691fb 0x2b4a185c0370615 0xacc3c14037806e) (w 0x267e0008d2a92f7 0x1df24bdc60912f5 0xa4c2e449bb8016 0x216c018887294cf)) (q (w 0x192c1824a758fde 0x2b4e00a874e860b 0x111c22088fd0016 0x54008875291fb) (w 0x15ac1de4ad98016 0x2cb625f8d4e95f7 0x544ddc0111375 0x2ece089815696bb))) (q (q (w 0x30b600580150e65 0x188262dc0a10075 0x173c15f462185fe 0x2c0088ad29a33) (w 0x380c123832895a7 0xbf43574d23857e 0x69c18f4d2b85ee 0x1fbc076885a9aab)) (q (w 0x362629385369acf 0x20e26e0c09502b9 0x163429d4de585f2 0x3dc08087729bcf) (w 0x38ae04a81549c53 0x3f607e810d0ea9 0xf0c1df857107ed 0x73c15f410d8136))))) (q (q (q (q (w 0x112c56943f785fa 0x30b60088c2c9c63 0x379a71bc2851361 0xd747104e6588ce) (w 0x394075864e9c43 0x39ae1a48e669cd3 0xeca739c5af0c55 0x16bc2e14e7587d2)) (q (w 0x39c07786849cef 0x38540ef82249cf3 0x39f612681d49cf7 0x355273fc3e90759) (w 0x279c2ac4d558206 0x294e22a8a529d03 0x1bfa741c56910bd 0x193237fc35b00ea))) (q (q (w 0x25345b04e858032 0x3a1e25f8798929b 0x3a26222844b0f31 0x2d7a344c1030d11) (w 0xc6c5b64b5f8b52 0x12061bf848096db 0x33d6089818d19e9 0x3a2e04880870e9d)) (q (w 0x1562746c5910a75 0x39da747c62b0b4e 0x12c5364e91976e 0x3a4e12385c294db) (w 0x18341598ce118ad 0x272e4e582ca99c3 0x3a565508a470f39 0x16ae2d581ef0a91)))) (q (q (q (w 0x1f0272fc5931cbd 0x132c00a4e978362 0x27ac2344e99897e 0x27cc2e58b2693d7) (w 0x2c9e2c6846913d6 0x1df274dc5cb1bb9 0x3a760d38b211c76 0x37da74fc2670c55)) (q (w 0x19e40a34ea19ba2 0x3a8e4f98abe8cf3 0x27aa743c4cb1d0d 0x3a644dd49eb86b6) (w 0x13245ae49bb897e 0xa1473b4ea5897a 0x3a9e03381449cef 0x3362754c5a70ab5))) (q (q (w 0x111c3cc4eab8b76 0x1b945708d229d5b 0x6dc38685d69a47 0xafc29886208baf) (w 0xbfc4f489271a9a 0x29b2310c2ad095e 0x11f448482cd0816 0x1bf457a4a6d88aa)) (q (w 0x3abe5aa8b929a9b 0x8b4114826b03f9 0x3ac60d38d5084d7 0x2742759c5ad13a1) (w 0x11b275ac4b30956 0xd6c5934eb78a5e 0x36bc2dc8aec964f 0x140c25784550c0a))))))) (q (q (q (q (q (q (w 0x1c744be89430e82 0x136c257845508d6 0x67421e850a9d73 0x25f43a08b189d77) (w 0x3b422a84af08d6 0x11ac4bf85029633 0x3af62b4860292ff 0x25e275fc1911245)) (q (w 0x73c4e84ec185c6 0x3b162578b269d87 0x3b1e0df81c10449 0x22ba70ace1503bd) (w 0x3b266c387f11d82 0x3aa2765c22117bd 0x2a243d04ea986fe 0x3b3614b832c9513))) (q (q (w 0xbf40ea4ecf8342 0x912768c2c10586 0x3b3a14ec2a3053a 0xa8e21e81a1130a) (w 0x26162368e6708d5 0x33fa733c4cd0a41 0xbd40be4cff852e 0x3b5612686d49da7)) (q (w 0xeca76bc0990459 0x10cc5ef4ed980f6 0x3b765048bb09db7 0x72c73082c30d72) (w 0x7243ea4edf855a 0x24c60e489308fab 0x155c0f0837f1515 0x1dc5c34ee18ab2)))) (q (q (q (w 0x2e4621c8b909dc7 0x1d843ab86a51db9 0x3b7629381cb0a6a 0x3882772c5d313d9) (w 0x13ac54443498692 0x2b843ae87869513 0x34423c3c7270e46 0x4a45444e218b4e)) (q (w 0x16bc4e84a89855a 0x16bc2d68e9a9dcf 0x3a6e614862f0c5a 0x1be202cc0590ab9) (w 0x23e41154ee9836e 0x26c4ff48f993fe 0x27fe3ee82dd1022 0x140a01bc03711f1))) (q (q (w 0x26c01b48f98e82 0x1da45d8403785ba 0x3bae0e586cb156e 0x23aa776ce810ab9) (w 0x4439e4eef8bc2 0x246a778c0150016 0x1a3473ecadd1cfa 0x3bae7758d929de7)) (q (w 0x3aa277ac9ad141d 0x2b845354ea983c2 0x3be614988289def 0x3bee5c487b713c5) (w 0xaa25accb591a35 0x3bf606580c304de 0x1a8277fc64d1a55 0x16bc75946a183c6))))) (q (q (q (q (w 0x1edc2e98ad09d67 0x69c3c84135826a 0x3c0e1428d2a9e03 0x1002557caaf1435) (w 0xdac2698449014a 0x71415f4f058b3e 0x2c2e0808b0a838b 0x5a277acef51469)) (q (w 0x283c1604f078942 0x1b6c36e894313d2 0x1ba41604f098652 0x41463d4f0b855a) (w 0x1bbe1f686ee98f7 0x35526fdc2e31bf5 0x6c47364d5585b2 0x280e1a68a029e1b))) (q (q (w 0x29c201bc56b006d 0xd2c1c84a7189c6 0x397e2bf8e5e8723 0x3afa5e7c57f179d) (w 0x7bc6454ebf8236 0x2ec60e58bb09917 0x3772469cbad11a5 0x280c1b34ddd980e)) (q (w 0x251e4a38a6c86cf 0x1e42536c57f1b9d 0x4d44f14791831a 0x25f448641358b52) (w 0x10cc0388e0c9b9f 0x3836469847080e3 0x3c3e0cd80750291 0xeba788c1910ff1)))) (q (q (q (w 0xcaa038c3ad00e2 0x182c4e84ef59dea 0x4d60f481349e27 0x84278acc29168d) (w 0x260c7674aaf955e 0x5524c1c1a1087a 0xd240384f17811a 0x3c662d789ee80e3)) (q (w 0x24ca78dcbcf0a65 0x32346644f1d8f7a 0xa143584c8d8b66 0x3c643574f1f851a) (w 0xac278cc2f705fa 0x125624a82c503a2 0x374a78ccf031e31 0x9fc4e84dd393d2))) (q (q (w 0x240e48181429e43 0x3c0e1958f030659 0x3c8e050810f02f9 0x1252792c26d0489) (w 0x64c4b044959a56 0x3ca615782c09e4f 0x4745ed8ea91329 0x265607f877c823b)) (q (w 0x2cf25edc0ff1145 0x250c08e4e819d02 0x47626d8121123a 0x3aa64a48dc9139d) (w 0x3cae17e828d1e15 0x1e22796c5dd0fd5 0x178c42b4f2f86aa 0x3d60f380f49e63)))))) (q (q (q (q (q (w 0x842799c949139d 0x287400a432f865e 0x1b94352832e943b 0x17bc66d889c865f) (w 0x190433680f2913b 0x165c58140f38002 0x212421985c90b8e 0x175415f45978e16)) (q (w 0x277639f89dc8cdb 0x29da581c0cf01e5 0xa5c3df4cdb83c6 0x1a43264f358526) (w 0x1f0e77187c29e6f 0x2f9a771c4510a39 0x19343134be78256 0x1e246dc82c48c4f))) (q (q (w 0x1ba63748c9a858b 0x213a6dcc2ad1935 0x308279cc2e105b6 0x247426e4f3b86aa) (w 0x8dc19044dd923e 0xd5454e43218466 0x7341af85369e7b 0x3cfe1598684839b)) (q (w 0x2b27a0c4410a35 0x10b42c340ad8cce 0x24ec511442d81e6 0x1f52333c1291272) (w 0x244465949399852 0x1c7c3c58a090f1a 0x1734480493b8f26 0x13ac3334385870a)))) (q (q (q (w 0xce619c80c88ccf 0xe42480c28b13a1 0xe4623c847b0092 0x110e22484431859) (w 0x5a224c2a70445 0x3c0df81c11bfa 0x2a5a23dc0130012 0xfc45e84125824a)) (q (w 0x1e543a3850b0b82 0x14ea511c7930e3e 0x147254bc01d003e 0x6ac7364bd18362) (w 0xf7614a83dc9967 0xe126fec3e50e15 0x32141654e6d89b6 0x3a6e5068e9a990b))) (q (q (w 0xafa4d4c7891351 0x1a4c0e886a705ee 0x3d0e1fb81f31bee 0x157264bc35b192d) (w 0x2fb27a2c3990ad6 0x17544f64f47886e 0x27b60e5835b181a 0x3d263d486e5016d)) (q (w 0x35227a5ccd905fe 0x25744c74d49835a 0x3d3e07681429e9b 0x19627a8c5670aad) (w 0x218c079465983c6 0x18aa7a9c0010c8e 0x2b844a187a91d56 0xab41608f0b0d72))))) (q (q (q (q (w 0x11c6fb4f558c0a 0x3d6615282cc9eaf 0xab407180e90cb2 0x1d741af8de69eb7) (w 0x38440a286bf054a 0xc0c17d86ab1eb6 0x72c03c8cdb0f36 0x7bc7574f5b855a)) (q (w 0x3d765ba88709d5f 0xd0a683c4eb1a0d 0x5ac01d434384e6 0xee41a9825b04ae) (w 0x12146d185a3076a 0x3740b786250bc2 0x162c14b87788077 0x1094251816f0c4a))) (q (q (w 0x5ae25e851f0a36 0x12f428f81ad10e1 0xec24442579292 0x16940d688070077) (w 0x147c1ea816b04ae 0x1e4a0b5c4bd0a36 0x5bc2f78625081e 0x1f4c2d484250a3e)) (q (w 0x16946ef851b089a 0x146c226816b0f9a 0x168a0b5c949097a 0x6ac22842578bc2) (w 0xf541ed816b04b7 0x5ae25e851f0a36 0x147c1ea83db04b5 0x169212dc4bd0a36)))) (q (q (q (w 0x176441688d50076 0x146c28f83d504b6 0xee0b58949097a 0x21ba0b5cdc910e1) (w 0x1f2c4e781ad10d6 0xec12d844d0bc6 0x12f428f851b031a 0x45408c864e8077)) (q (w 0x345c42e425b879e 0x252442c43b59596 0x3ccc46a43b990ae 0x201e6e48818881f) (w 0x84268bc3950909 0x72c03c8b1b04be 0x3d062788f409e67 0x30827afc9111841))) (q (q (w 0x223c7084f6186b6 0x345e2788d16911f 0x391a66ec4f119b9 0x6b4563407380e6) (w 0x3d027b1c6371c8f 0x25246284f65899a 0x4412a4f6798c2 0x6e42284f69882e)) (q (w 0x3dae31b8dbf0632 0x385a7b6c3190371 0x3dae31b81b31ed6 0x385c5ae844b099a) (w 0x6cc28f84ef1b7e 0x250c6794f6f8c6e 0xa7c3c58ad903c2 0xf8c1a985f11df6))))))))) (q (q (q (q (q (q (q (q (w 0x24540088015185a 0x3dbc7b58e890896 0x147c6df84d509de 0x18dc2ec81b31c2e) (w 0x13c46bd4cf3899a 0x33ce2f28cf29af7 0xb7431b82a7144d 0x18dc14d8a269ed7)) (q (w 0xee277803a944f 0x3db60d986371ed9 0x3db422884cd1c2d 0x33ce6798f6b0c6e) (w 0x33cc0d984cd1b7d 0xa6c1114cf38c6e 0x13542424f6b8136 0x44c1658a0f1edb))) (q (q (w 0xf8c00588f102b6 0x31140e58b5c9edf 0x2b6465285630bca 0x373414a8e490422) (w 0x250c7b78061012e 0x1e5c3c58acf0d4a 0xd0c7b58c2d0be2 0x2c00883e311e2)) (q (w 0x337401d8ac70f32 0x18dc2ec81b319e6 0x39242af8ad88687 0x1a944a18f6f00c2) (w 0x17c43cb878b159e 0x444788c2d1502 0x9f42ec87990016 0x2b1c1f1830d068a)))) (q (q (q (w 0x18dc01d8cf319ba 0x43435e4a818366 0xc341a28a810542 0xf8c1a888f10b6a) (w 0x2b1c0058011002a 0x6cc6798cdd0076 0x1c4419f410d8c6e 0x289c0ed85890626)) (q (w 0x434119823d0686 0x2b1c66e803b0016 0x4360d9863719e6 0x1e5c5678d6f0915) (w 0xb545ae82ad0be2 0x23c42ec8799021a 0xec563800b07c6 0x18dc0d98cf319ba))) (q (q (w 0x76e0988486821b 0xec478810d1905 0x3d94008430d8c6e 0xc3631b803b061a) (w 0x3c1f181311295 0x18dc01d810d061a 0x5400586371c8e 0x18ba186c6370076)) (q (w 0x11c21a1c4df0b5a 0x19f40758149003e 0x16263a0897d0e96 0x1c462ca858d1c05) (w 0x289e0a3801b0285 0x50c0a4803f182d 0x18fc3124a8199ae 0x1ebc63c87b08c7f))))) (q (q (q (q (w 0x149c68a85a9062a 0x25c42a4ac78b1a 0xc0c0e24c798f82 0xfa412689d0838b) (w 0xc12105c5c90416 0x82e105828b0526 0x26c42f98d331815 0xacc020868487d3)) (q (w 0xb2c1678a27028e 0x2b3c5e1867d07d2 0x1212605c5f30f2e 0x73439c4c8386a6) (w 0x1c6c18086590bd2 0x335e3028dd6839b 0x257c3d18d271871 0x1ac43b8859c99e7))) (q (q (w 0x1dc621a8ba08b3b 0x2e8630486071cbd 0x2742693c2ff0651 0x17444864d339982) (w 0x15726ebc9ed1b9b 0x380e40c83990382 0xf8a723cdc910b1 0x16a43a94e49897e)) (q (w 0x4c11a80371ecb 0xde120800f0012 0x3c7211ac1c10abd 0x1b2c56787690f6e) (w 0x3dae0f48d930483 0x20827b7c5d91061 0x176c4104f718ade 0x30227bacd431ee7)))) (q (q (q (w 0x177c3be8f779016 0x3de60098009001e 0x7047bc8eed1049 0x24009874d0476) (w 0x846fb4f79801e 0x1cca7bdc047019e 0x3ddc41285691eea 0x3dd600780090026)) (q (w 0x3dd47bec5df1005 0x24009874d1ef2 0x3bb27bacf6f001e 0x15847404f798ace) (w 0x3dd67ba882c9d03 0x15642ae823b13cd 0x132c7244f7f8382 0x3e067bf88249c93))) (q (q (w 0xbfc7c1c5eb1005 0x3c00980090e92 0x39fe1f68e7e9f0b 0x249427383f11c31) (w 0x249c4a18a390c32 0x17c4208878d0f16 0x3e143028d1f16ee 0x20c27c3c8271016)) (q (w 0x1d247c38f898bc6 0x1d3400780130012 0x3e1e00780130012 0x1ce27c5c5e11041) (w 0x2400985e115ee 0x17cc3ca8aad001e 0x39246354af79062 0x249426a881d034e)))))) (q (q (q (q (q (w 0x31ae2f6860f16ee 0x14742128af51f15 0x13541bf81a7099a 0x39262f98795155a) (w 0x1df439c87431e85 0x11c09185e50bc2 0xa7c5f985cb04ce 0x3924316862f141e)) (q (w 0x31ac4188af7103a 0x1e2c57089111286 0x202c2f987970f1a 0x3e1c1bf874d104e) (w 0x201c4128235073e 0x4c00780090e7a 0x2bde26a862e8e87 0x31ae243811306f9))) (q (q (w 0x17dc3c5894315ee 0x1d0c2d38f81083e 0x272a20fc807001e 0x272e56787439286) (w 0x121c3cb878b0226 0xe642da84210be2 0x8ec2d38dc90ea2 0x209400780090026)) (q (w 0xe6411a4af7883e 0x3d0e1498cd69c93 0x3e064128e49100d 0x3e1e23984a50c39) (w 0x107e20f8af71f01 0x17bc3c68927147d 0x3e066e48f7495ef 0x3e1e1aa85311f0d)))) (q (q (q (w 0x1174001838b0da1 0x202c308849301a2 0xe5048527104e 0xe2e66783830759) (w 0x33cc2cc80031471 0xab453581d11f0e 0x1e5c5708f850e92 0x17c43c5878d124e)) (q (w 0x38400780130012 0x107c7c48f85101a 0x4c00487490e9a 0x179c4104003801e) (w 0x2400987490006 0x4c3a48f83001e 0x20c2001c00f0012 0x179420f845d97e2))) (q (q (w 0x18463ee8f751006 0x2420f8d350e65 0x2dca368c013001e 0x102c4e848218996) (w 0x278c2e5860b0a8e 0x209c40589330b52 0xf9440682f705fa 0x33243c589431412)) (q (w 0xab42f88797159e 0x19340f88a7696e7 0x3e0e413880b1a56 0x7540f88c330599) (w 0x202c355868f0c8e 0x18343544c33904e 0xca419582471866 0x1b9436881ff127a))))) (q (q (q (q (w 0x39c0778f8314d6 0x28241568cc916e6 0x1e5c5708acf0f16 0xc3a6841f0be2) (w 0x1f747ba8f810c22 0x1b46009800f0012 0x2dce0ab8dbd05c9 0xb2c3ff81131c55)) (q (w 0x1e5c0708acf1b26 0x65400b85f5101a 0x1d3420f832b031a 0x243ee8f75055a) (w 0x26bc3088013001e 0x2b3c5ec4c339eea 0xf8c27785f10f2e 0xbb453d848697b3))) (q (q (w 0x13340d38bd909e2 0xc942e34bd9855a 0x202c2d48b6f17d2 0x202c5a889d1104e) (w 0x1e543a3878b1286 0xbf435887930e3e 0x1e5c5678cc905ee 0x20c45ec881d0be6)) (q (w 0xab420f800305fe 0x1d443688c33104e 0x1d343ee8f751f02 0x184400780090026) (w 0x81607382048007 0x250c00185b117a9 0x2f6440e85f30f16 0x184461982ff1062)))) (q (q (q (w 0x3e043a886d1083e 0x3c00480130e9a 0x1532001cf750fba 0x11aa20fc1f1070e) (w 0x1846073854d88b2 0x27fa368c2dd01a9 0x27fe00183a70ae6 0x2f663ee81a50005)) (q (w 0x5a619c4af15bd 0x4c0308095170e 0x280a6dec00f0012 0x2e1c259806b00c6) (w 0x38400b890d08e2 0x36f4111815d054e 0x3d843af8aad13e6 0x176c39c858d06b6))) (q (q (w 0x6fc4ff873d17b2 0x176441888270382 0x4c004800305c2 0x1ce2031c7dd001e) (w 0x18c39985db1dd6 0x18e00780090026 0x18c035c5dd0e91 0x18e00780090026)) (q (w 0x1b425c3c4d51989 0x364c16587ff0226 0x2b3c15680030fba 0x243a485f50f2e) (w 0x18c451800f0026 0x1b4600780130012 0xb2c3ff811313ad 0x17d43cb8acf1b26))))))) (q (q (q (q (q (q (w 0x228c15680030fba 0x3c009800900c6 0x280c3058d9c93af 0xd741ab83490a86) (w 0x10ec0308dbd16fe 0x7040df847b0446 0x2ab43c686d1104e 0x49c0918a770f2a)) (q (w 0x1ffc16e82ad0596 0x17d43cb8acf1b26 0x18c45189d70e7a 0xc00780130012) (w 0x29c440e42238fba 0x11ee00187dd021a 0x2e841d68bef14d9 0x220c2a085450e22))) (q (q (w 0x10ec23d88310b8e 0x88c13e82a7002e 0x1ffc091812703de 0x202c6c982cb14ee) (w 0x37243a882ad0006 0x1e5c5708acf0da2 0x1d1c556878d12fa 0x17d43c9871f0f2a)) (q (w 0x18c45189d70e7a 0x18e00780130012 0x7a43ff803717a9 0xc3ee84e3053e) (w 0x95201bc78b1286 0x3840ae4223882e 0x150613e8a1888f7 0x20b22a1c5e51005)))) (q (q (q (w 0x200c2a1845d0bbe 0x3bec7be406380c6 0x2400989ff0e66 0x18c26f8811001e) (w 0x228c01b85f088bb 0x3c004801308ba 0x172c71e40379022 0x1e2c50489430a8e)) (q (w 0x16c401b83830bde 0x256c7b9445d80c6 0x1da43d9898e8da3 0x20b42ec86d11062) (w 0xe0c2d884df08ba 0x18c201bc063006e 0x18c2d887690f66 0x11762ec88310c0a))) (q (q (w 0x23a44ad8f710ffd 0xe0c0018d9708ba 0xdc40e84ed0b62 0x3df222ec7dd00c6) (w 0x1ccc39c858d1dba 0x117440889ff0ada 0x4c2ec86391062 0x2074001800f0012)) (q (w 0x102c48b445d806e 0x16c40f488e90a92 0x13b47a688308c63 0x16c46e48751021a) (w 0xdc40e845d1146 0x1f7400780090026 0x18c201bc0630006 0x17d43c58a091286))))) (q (q (q (q (w 0x228c16e873300c6 0x1f74001803705c2 0xde00780130012 0xa4c56d8b290659) (w 0x2fac4e84063833e 0x202c6f284b10c2a 0x12440cf8839104e 0xa1414687930e3e)) (q (w 0x17dc3cb86e5157a 0x150a22ec3230006 0x209c40586d31a56 0x169c11a8f648a87) (w 0x12b473f8a2306fe 0x117441884df0a86 0x1b945568abd050a 0x22743cb87950922))) (q (q (w 0x4c41c85f712c2 0x209c405800f0012 0xc8c001819f086e 0xdfc0318732846b) (w 0x4c2ac855f0ad2 0xc0e0800f0012 0x1d4a031ca1f0646 0x1cfc4a1806313c6)) (q (w 0x2400984e30a12 0xc0cf8437001e 0x18e11a882d0646 0x228a11ace430db5) (w 0x250c487445d8bde 0x18c66e488a28a87 0x1b462578c9711f1 0x4c00485e70e91)))) (q (q (q (w 0x17844184711801e 0x1e543a38503095e 0x1c4621b87110bea 0x157c3a9854514ed) (w 0x3c00480130b4e 0xa62441c37f0382 0x1a9c2e586b7063a 0x2ec614862917fe)) (q (w 0x220c2e08e050b22 0x286c41885e50efa 0x209c1ad8c9715ea 0x1e5c567896100c6) (w 0x1e2c4a1878d1222 0x1e543c9871f155a 0x4c38887390be2 0xc7621b800f0012))) (q (q (w 0x15ec05d81ff0531 0x103435b85590762 0x2d3c4e886a7104a 0x204c13185a707de) (w 0x12a42c685c90b82 0x17ac418877d0962 0x209c40581c10bc6 0x1ce40318437074e)) (q (w 0x1d2400780090026 0x1d1c38f8503063a 0x1e4c4888927155a 0x17c44b0878d0f2a) (w 0x2421b85ed0e22 0x20b2031c00f0026 0x1b4205dc0630bb6 0x20c4035831d886e)))))) (q (q (q (q (q (w 0x20b405d87390bb2 0x3c004801300c6 0x3b46eb406389c6 0xd5c2c9890a80d7) (w 0xdc7bc88248177 0x2f5235bc23b0382 0x1b462f7878b1286 0x31741c747118b52)) (q (w 0x151a409c8271016 0x1b42416c549198e 0x1c444128e490b4e 0x18c4088dc90ea2) (w 0x3c00980091146 0x220e2548c9e8da3 0x205e2fb88170f19 0x1e344be892715dd))) (q (q (w 0x172c445489d8be6 0x23a659987529117 0x20c42ed858d0e71 0x1b4400780090026) (w 0x242e16f897891f3 0x245e2b38ea91c05 0x159c68889e71949 0x4c3998edd104a)) (q (w 0x275e11d800f0012 0x10f40ce879f1029 0x26413e80170bba 0x15cc16f82291d8e) (w 0x1ce42ef877d13ae 0x176441885db11f2 0x6fc00780090026 0x1b4403188110382)))) (q (q (q (w 0x89c04c80168f3f 0x24009827d052e 0x275e0e081bf001e 0x23e441886051551) (w 0x243cf874d033e 0x3df247cc013001e 0x1b4441888f905fe 0x24009879f0e9a)) (q (w 0x15cc4eb48f9801e 0x18c40882930ffe 0x245c40849d78da2 0x204a48bc6d100c6) (w 0x151c2a484350096 0x16a42e58e070b8e 0x18c5a883431266 0x282447c89170ea6))) (q (q (w 0x1b8438f86db1286 0x4c3a689d7157a 0x1adc3cf800f0012 0x18e03188110da2) (w 0x2052368c6391215 0x32942ee837f153e 0x3dba3cfc00f1c06 0x1e7c409c753175e)) (q (w 0xb5c3be81cb0d6e 0x18c40e86d10e66 0x1ade009800f0012 0x1df435b85671025) (w 0x3c004873305ae 0x18c40e86d10026 0x1b4476e87328d6f 0x1d4c2ec88310b1a))))) (q (q (q (q (w 0x18e435b86030ace 0x240098063103a 0x195235bcf7d001e 0x97c14586d90866) (w 0x2c6c10883af0766 0x375c070815d00c2 0x72c413880b1ca2 0x1ddc55687610d4a)) (q (w 0x1f743ae87a51222 0x2a743af89f300d6 0x1df40d6835b0b1a 0x1cf42ee88150bbe) (w 0x20742ec88310d6e 0x24009873900c6 0x135468a428b801e 0x6b423884a50a3e))) (q (q (w 0x1d5c3af894313e6 0x1df43a980ed1ec2 0x163430185df0ad2 0x20541ad85d91062) (w 0x18c40e86390bba 0x3c00486b70e7a 0x15a4412475f8026 0x1d7c3ee80371b2e)) (q (w 0x18c40e828b0ffe 0x3c00480130e72 0x72c571806a8517 0x3a4071868480d7) (w 0x38440e281e705f6 0x2b847998b1b14d6 0x72c413880b0d4a 0x38423afc2ad00f2)))) (q (q (q (w 0x3d6a3cfc2ad1c16 0x247c33d88271016 0xd543cf86b90d82 0x16343af8761153a) (w 0x18c40e85e31062 0xb7c399806b0e92 0xb5c3be82e10eaa 0x1ce435b873d0516)) (q (w 0xa2e00780130012 0x352235bc2df1b0d 0x176c1454755894a 0x20c46a1877c8517) (w 0xa2c3a685d90bbe 0x1ccc00780090026 0x3a0439c8f7f0ad2 0x24009823b0382))) (q (q (w 0x3ddc3a9475f801e 0x4c145874d0ebe 0x177c3be800f0012 0x3c00480131062) (w 0x16d4724428b8bb2 0x33ca3afcd170476 0x299439c479f8b1a 0x3c00980090bd2)) (q (w 0x228c2f7878d124e 0x4c00780090516 0x45c54b86849027 0x30bc0a48e37023e) (w 0x1e5c33e88271016 0x228c2fb878d1222 0x3c00980090516 0x163418082f90322)))))))) (q (q (q (q (q (q (w 0x24009874d0d0b 0x119c69d48f9801e 0x242e2c685d3116a 0x1c8248bc4671529) (w 0x1ab439e80670db2 0x2094346875f0c82 0x379c61084ab03a6 0xba40ff89170eb2)) (q (w 0x18c40e88271016 0x24442c68139056e 0xa2c3c6870f124e 0x1e4c38f8795155a) (w 0x3ac00780090026 0x17dc39c88f901ca 0x1d34180828b1146 0xba600780090026))) (q (q (w 0xba416380e10d09 0x1ce417a81bf0e9a 0xba600780130012 0x7060e081bf0891) (w 0x1e4408898b11d1 0x63c00b81c10e66 0x46c0a2814300c2 0x3c00481390262)) (q (w 0x6fc16380e10026 0x1ce43cb867d05ea 0x228c2fb878b1412 0x3c00980090516) (w 0x2cc19c414385d2 0x20445fd844d0a4a 0x51400b806100f2 0x2274252811b00e6)))) (q (q (q (w 0x1634031881d0476 0x228c2fb87970cfa 0x3c00980090516 0x1cc485889680e7) (w 0x6b40a182d30e66 0x1e34567892705d2 0x18c40e85f70f2e 0x4c39c828b1146)) (q (w 0x204c2f4800f0012 0x112c0654073902a 0x1cc2f288308287 0xb540818c2a80e7) (w 0x6fe0df87dd0006 0x201c0df85eb00e5 0x24009828b1146 0x18145584073801e))) (q (q (w 0x3c1458630837f 0x379a0e0c0090026 0x313c6af423b857a 0x24007875105d3) (w 0x387470d43398026 0x43419c88308893 0x1df4031881d0fba 0x228c0e0875100e6)) (q (w 0x3c00980090516 0x70630a844880c7 0x1cc3be8d2f00c5 0x4c004828b1146) (w 0x34bc3be4063801e 0x228c031800300e6 0x3c00980090516 0x7842af87528007))))) (q (q (q (q (w 0x3e0018c828013 0x44c17385d90f31 0xc1e983d907be 0xd4c007848b09aa) (w 0xacc0e640138006 0xb3c19485d3056a 0x1cf439982930596 0xb6c0ae8097012a)) (q (w 0x1df408182e70f32 0x1b945678911127a 0x44c48387b70f5e 0x6546a780170916) (w 0x1d3c00784d50322 0xd4c1ef83470026 0x63400183d307b2 0x4e04c83c2801f))) (q (q (w 0x185a031cc9d0659 0xea429940738b26 0x278c2d38008839b 0xc1a989ef0cba) (w 0x2619686db1286 0x24145c4d51905 0xce600780030526 0x2f0c16580671e7d)) (q (w 0x19dc3648147144e 0xd4c26a81da8893 0x155a0edc1390006 0x278c2d387530ad2) (w 0x18c600183530c5e 0x197624581130891 0x197477885730025 0xa1400b86310f62)))) (q (q (q (w 0x76c0048297051a 0xd1c38d83390e66 0xf641a9835107be 0x26007800307a6) (w 0x46c605401388ba 0x1b940edc32d051a 0xd1c38d80130f2e 0x2600488a3001e)) (q (w 0x1df2009c4b30175 0x5743a782ff0206 0x2540d882e30bb2 0xa5c14980170e66) (w 0x2fcc36d832b065a 0x44c27a82e70f32 0x353c00783530916 0xf7c1ec83d30012))) (q (q (w 0xc64184d50006 0x394075864c8013 0x5e13a85b4801f 0x20b205dc55d0aae) (w 0xd1e38583398dea 0x1eb21a8c0791c99 0x1df4483845d855a 0x44c2ec85df0e9e)) (q (w 0xd4c24284d50916 0x19c1a446318006 0x1d3c1458b768cbb 0x179431888a30006) (w 0x18bc4b287528517 0x44c24684d513c6 0xab453b82cb03c2 0x2b3c4a1828b0efa)))))) (q (q (q (q (q (w 0xd4c2f887970f16 0xa2e31888a30006 0x32921a9c4e31e4d 0x3724630448d8ace) (w 0xf7c1e983d90516 0x222c39146778006 0x3d9a342c46b15da 0xf7c1e983d90516)) (q (w 0x172c447428b8006 0x72c3618aa1116a 0x177414543d98b1a 0xa2c33b88a28517) (w 0xc0c0e78d188517 0x325c6a646779422 0xaf461c46c9886e 0x2444493890d0a76))) (q (q (w 0x368a38dc35b12fa 0x13bc6d1473989e2 0x1d460ca89b28e7b 0x27aa3a9c7850d5d) (w 0x185c3afc5cd0b96 0x159c1cb8ca88f5b 0x249c55a8c9a8fbb 0x80c234480793d2)) (q (w 0x3812101c97d1222 0x16344ed480b8526 0x204e17f8a329023 0x2d8240ac2931a4d) (w 0x1e9415f881d8b9e 0x346c3b0875d15c2 0x9f41a248278b1a 0x155c21084849063)))) (q (q (q (w 0x16602c8ca48843 0x35c2445c39f1685 0x9ec2da488f85b2 0x19c08f8c1e913b) (w 0x23a617d8658916b 0x5f205cc4c70171 0x1eea0bbc17705e2 0x10a476d42f1806a)) (q (w 0x23e627784888f77 0x176114805d04d5 0x3bba4b2c1051bc5 0xaf44c249b38bb2) (w 0x27ae0ca8d9093af 0x114a4ffc12d0915 0xe5400544538832 0x106c3ee48f191e2))) (q (q (w 0x287e7a880bb07a2 0x127420c83f516b9 0xbd452486188833 0x1634722827d068a) (w 0x10945c64a238c0a 0x112c2228b5c953f 0x54420b84869563 0x2ad62788dbf0a36)) (q (w 0xf2e1ea84cb0795 0x17f46df8d5316b9 0x5e401380a702ba 0x2af608081a702fa) (w 0x1f7442c8b2b10a9 0x1e8c212888b1322 0x12fc30b8b8d16ba 0xbd455e84a50996))))) (q (q (q (q (w 0x18142c685dd10ae 0x176c42e82931392 0x176c42e829319ae 0x6c40ae49919392) (w 0xa5c11687c1006a 0x3ac255ec09104fa 0x17b44c8883312e6 0x2da24c8cd97109e)) (q (w 0x4040aa4adb834e 0x2bb65aa8ba895c7 0x21742f6897310a6 0x18144c8885f0bb6) (w 0x21745058ba895df 0x70c5ac4b298bb6 0x20cc0488abd0452 0x282c5c981e11652))) (q (q (w 0x217457788530b1a 0x217c6cb884f0bb6 0x252a4c8c9c91322 0x217a55eccdd02a2) (w 0x1dc1bf839f0ec6 0x5443e084870522 0x34320a8c4f10362 0x54429184250526)) (q (w 0x176c42e89c909e2 0x180479c85ed12e6 0x1d444e441519322 0x12940a888591e72) (w 0x148c21181728ea3 0xf6c046891502aa 0x1f04148875082e7 0x3ce42f6897302e6)))) (q (q (q (w 0x26443008151026e 0x26ea0a8c1a7094a 0x5ce00381010796 0x54642a8151034e) (w 0xbe0ae802f0195 0x108e3d1875b1ec1 0x20cc3e081b11aa1 0x1f023a8c293052e)) (q (w 0x1d440ae808d171e 0x1634080885502a2 0x176c4e484a510ba 0x222c0b94751834e) (w 0x11543af8da68ec7 0x177442b876310b2 0x21742c684a510aa 0x1d444fb89c90bb6))) (w 0x75f89f2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,163),(4,968354193227153473),(5,119860593524869),(7,14942245541958624911366),(8,119860593524871),(9,14021056788617746817097),(10,119860593524883),(11,16040706215),(23,515038673424395041308585033861),(24,8412706195644597207193),(27,10939588632),(29,1153060607929049303),(30,1657368647431487533),(34,53330676514869),(40,8560226109437932413073),(44,1044962120431894679),(46,70126184008297484823855240),(49,292761466791264278),(50,10330361342607443001351),(53,3726625148993387438105),(56,446468079496842751911339335604305127424006),(57,1711436586065559629),(66,564564738657337360201624461447),(69,69823878703367138647023751),(71,65893984345899656381866117),(86,14610172612438741082118),(91,175926223011865),(92,1031448024021803156),(93,127558852657350),(98,15034212557),(106,959372835851280534),(121,3099161102320341663748),(122,207993875794613580256837255172),(126,815235105438089240),(133,7416419867933875028103),(134,1139534415212847257),(142,15238055566997742870553),(146,1787976885251268612),(153,1153045214430625945),(154,6912983081),(155,14362534021),(158,1720571877619720262),(159,1711436585126060123),(160,12138101729434332725256),(161,68009641311114617072746632),(168,5050877131127475421289213278068788),(181,117660630065216),(182,1657385140911349777),(185,557139818430824126238969339956),(187,623988277804270929959900577932),(219,15089819494550180372486),(220,9445872500153832145056),(221,207264854622249),(222,8120606758),(223,14095024016102747807804),(224,513197319437215162792805538278832102416437),(226,11363757328498919055401),(230,107598382897339361682595911),(233,10773132750418941878276),(234,10773348923201055662084),(236,8449478083853298245780),(237,96718530158654020435312665),(238,16040902862),(239,1026919682631049348),(245,2150190453584585897409895756611588),(249,10847144907794660253702),(252,1121523315238314152),(253,1032498819066746063026261762121),(254,126455515504774),(256,15975173134797156794409),(257,126034243351505880654315556),(258,14647097636781151133702),(259,8412530502476195242009),(260,17614319690372888063741565640026431525),(261,275397331484014561838581438164485018375809367177240614),(265,66524815761425),(267,20804984885),(268,102762089250996398223433765),(269,130857454854279),(270,8121073758),(272,107606942186589563183054925),(273,1035942826683719814),(280,1806001728584532012),(282,21542969447),(284,10773132750418941878293),(285,107599010086621373790593045),(287,15237452008780970213426),(288,170981440938022),(289,210015110160455),(290,102266259734690),(293,202317522141229),(298,1035941177416278150),(299,139104127385772),(300,1067474069577007252),(301,262470492037476332790977060868),(304,1603336999258267693),(306,170427658133519),(308,15680227885003563122702),(309,70126183868677649702387846),(321,175926222905361),(325,9798992004),(334,837766848812695697),(335,25300811814),(337,53332622712849),(338,1787965337627713540),(344,51177427936563469212387987540404125700),(354,8458527442285725207711897794977828),(371,8120942614),(372,118205889585205),(374,8302025743298712887456),(375,15385134029617613914138),(376,7121204411509360500869),(386,32038895677780574549164076),(389,77379554359465331444269218),(390,76472860093845647872565441),(391,139100905914530),(394,563009333962194992),(395,3468402264857574031380),(398,4612140935322375200841),(399,7416419872882147139732),(400,1564845),(403,30527775292244086355132436),(407,1072075721021279122924192833544),(409,66524815949849),(410,153933305774088),(411,815239503753166984),(412,983032594112195068440603115592),(414,7121298999747529801881),(417,25636380751),(419,487302628465916385529978100308545297252418),(420,262470492295739760873408970758),(423,216060880781411),(424,84627943648308485461057558),(425,66526963638297),(434,11953868506667541897220),(435,3791296842547965798876687812898302277837701124),(438,8560226109437932544153),(442,125908847075461),(443,1026937276964864197),(444,1026932878649892996),(445,1026937276696404100),(446,210014841978902),(448,1567320846489067599),(450,56631157776457),(453,108210962383546307593183300),(455,12027664488512367419398),(456,56826647007791321735487001621160362056),(457,12027736550504854511622),(464,999917328669024391),(466,112163407962244),(474,7221379687042859955882811900461076),(476,117661972725812),(480,123615321566895229081010180),(485,8301958159063772708997),(486,563016480049553468),(487,15053020595190753755202),(489,923326993851793540),(491,1585388571379556425),(492,4612140932570844307476),(494,1333088032106160145),(495,986377388634980484),(496,1711436585125814331),(497,119860593524899),(500,544971292194111510),(503,1711436585125765173),(507,11363649248705133297709),(511,16913375373),(519,139104865665144),(521,7933005284632488460420),(522,129661352860747545828704270),(524,1004424226965717044),(526,14430101654),(527,1612349146650976263),(528,1044962121573064902),(529,14056905429558061867081),(534,27039163081117694652061855594541856641097146712070),(535,8121016414),(545,8043721778971679006760),(548,8539156908491013134474557767491606),(553,1008928926104912016),(557,12986944723789992796192),(558,25703129110),(562,990909025943101573),(567,15827720793143261036564),(571,15089914069593136472110),(573,828750302635163669),(575,262472608100405034161413668908),(576,12618469214426065682454),(582,9187518990735486812294),(586,67132261031769992436841700808414363654),(589,124826092304153396034289690),(591,15053034108739421585474),(604,1071983720276877513),(620,1585320401255964704),(622,27716755543),(626,262472003526792244406432153644),(633,15034212566),(635,14021128846212858519629),(643,3579091739247529689110),(660,213861857525859),(670,3726512548007251353608),(672,97315168567397),(673,27716730963),(677,881501563282706316697627066372),(678,1531274456545263635),(680,119859250946199),(681,1121523314164293729),(694,1153058409174081720),(702,1819512526996881452),(705,227056332455986),(707,1333091880732368901),(708,13023815693936053395461),(715,8032745358954830512807285652668457),(718,307042076882518952194490089516),(721,130307430383788),(722,1139534415481462938),(725,196819494387759),(730,16040706222),(731,136897519493157),(747,588028202835370778104799794103038349844486),(764,8120967193),(776,1531274456545533971),(782,1711436585126035516),(783,309517654471344368206515503124),(784,126035128835760413234176053),(785,1657393389731881008),(787,68623646877479010144931293207361273860),(792,1121514514514231428),(799,76473708738658527365038268),(800,1751936540138848260),(801,93698540142612949106049062),(802,1769950938648330244),(803,1787965337157812228),(804,4612100396326377136148),(805,1751958533056086060),(806,1823994134176776196),(807,1842008532686258180),(808,1603340847750471748),(809,15385147558010427047996),(810,517249969098023311461261407400700556984364),(811,2150170654704944627616125928456236),(812,262463237744544753136515039236),(813,1445714860523782161),(814,2150158272886700121074966758309897),(816,3318025),(817,3350793),(818,7674750867053080682629),(819,87),(820,3481873),(821,3514641),(822,1387154318989631524),(823,3252501),(824,1612345298024325127),(827,14020912673430744506413),(828,24181209923189713613799432),(829,3514649),(830,3547417),(831,3189150858733708117910822758813858586238697476),(832,3318043),(833,3350811),(834,309517654545131344502293037076),(835,1013411081497002132),(836,1031427680908943513),(837,3547423),(839,3252517),(842,3252519),(844,3350823),(845,19931643926),(847,3449129),(848,454899300049477673),(850,3547433),(851,1769972931565568044),(852,124826092151012864009969687),(853,1783483730447679532),(854,14352044320389790793794),(855,1819512527466643500),(856,1842030525603495980),(857,14499618272979467206722),(859,1153058409174016169),(861,8120942630),(862,139104060448961),(865,14056905428455328612372),(866,53332018634777),(868,4612140935321771122758),(871,68726389661734),(872,1121520015763841193),(873,14942340130748496445506),(874,37480611406061045989883948),(875,3350845),(876,202317387915335),(882,3547457),(883,563017030879133756),(884,30527775292244086959243305),(885,37782953658532082641051652),(886,3318085),(887,3431418694817707868166),(888,3187015),(890,3252551),(891,3318087),(895,37782658488106155902181393),(896,3481929),(897,2695289),(899,1603350193733673028),(900,218259904036963),(901,14610298737421724516418),(902,224307217989731),(903,1878069770868924493),(904,8121016417),(905,1878068121400131634),(906,3318109),(909,1032479775680821736645954445365),(911,3481969),(912,12101519022649973981192),(914,235851754471449),(916,8188272734),(918,563003285574426694),(919,549498534475718697),(920,391858252256026646),(921,756685010740740136),(922,14648110946697108201476),(924,123709488226439),(926,123709756727431),(929,227069955784726),(931,3514721),(932,954843394345042004),(934,864771401797632064),(935,1134987379439861884),(936,5050877131127475398756370391506996),(937,14906689644895398215724),(938,1121520017173127261),(940,15385071001765033975876),(941,3449189),(942,3481957),(943,5050891987617647496272231453990964),(947,3449191),(948,3481959),(951,7464233776522707283905759834374210),(952,1657385142790660173),(953,1008886589873487968),(956,66527701893168),(957,4058720595962860273696),(958,810728206269186100),(959,11363505130768278126597),(961,1860053722890649650),(962,25636356143),(963,12581165902558564524052),(964,15385039458423552778281),(967,114861087508175736120287285),(968,1153045214429700129),(972,1117012568181407864),(973,563005482785480745),(975,563016480653344828),(976,20804460594),(981,3137877),(982,114852565035852490252918857),(989,307041169819187842249151553602),(990,1612356293946564646),(993,99139001406682379873419305),(994,8117490733720645353617),(995,70126110207819738898407560),(1002,6287809440369762416709180925820934),(1005,1040449724912705683),(1006,616563963442872296830263722185),(1010,25301868669),(1011,544968543817842708),(1019,8120885301),(1022,8117526769116613181588),(1024,197370525311070),(1026,1035946125218201747),(1027,126035128835757662777286697),(1028,14094325903190494806141),(1029,13577299087540454170665),(1030,66524480446484),(1031,60479649620016),(1032,1878069770868981796),(1033,4611978781543580860448),(1034,1441220604597805097),(1035,68727597793372),(1037,9150490359409638965264),(1038,1711436584656011315),(1039,544991083806138388),(1040,1013431975708008608),(1041,262474119626695511910847709250),(1043,4612149944718371233828),(1044,56631358922800),(1045,123314344747336099095494722),(1046,886463599641378489965073776712),(1047,13134545706772720951337),(1048,9445602263833815285809),(1052,66524816048160),(1060,1783483730447704105),(1065,126455917699124),(1073,119688268305299409180672066),(1077,66524815818769),(1085,1387177408666705956),(1089,1711436585126076507),(1091,163284725137456),(1093,127008694264015),(1095,7416406362082795241620),(1097,851249055828189225),(1099,20804157465),(1100,68009936535594184767242373),(1101,1387137825039876101),(1102,16040706191),(1103,6493974569610130817105),(1105,1116972980930379896),(1107,14315051745353585434628),(1114,544975689233932295),(1122,7121289988698641997972),(1129,111225750629473961313321008),(1135,2251609936497483573855380341899308),(1140,20771337532983820851159295846537904132),(1144,8043748802220925706402),(1148,123709756727446),(1150,9298172442926567202940),(1152,2150158270771006118241827769663529),(1153,1589788262325731348),(1154,846777897163497605),(1155,25636610142),(1156,1540282755446382614),(1157,114852565094399284938694677),(1158,12544240880419607224340),(1159,25636356179),(1160,3416421),(1161,4058770140507771895876),(1163,14020088505352013258773),(1164,2150175605558518084890695901233196),(1165,1387155418501259289),(1166,3383639),(1167,3383607),(1168,2547993),(1169,382835107532316694),(1170,25636610145),(1171,3416445),(1172,37783433305411993916112928),(1173,37783433354953239219109968),(1174,37783433354953239219109920),(1175,37783433323428041827393568),(1176,3456759802112509794808898893726209897132081158),(1177,25636585575),(1178,8117549265121833009292),(1179,210027525423126),(1180,63476924608178565469458703892888043526),(1181,1697916440059617321),(1182,20804182038),(1183,20804460597),(1184,12544348973408069525524),(1185,3383679),(1186,3137917),(1187,56830784619348350871534148931916283908),(1188,712789),(1189,1013428127551529110),(1190,1661896990164557884),(1191,4612235518062315143248),(1192,833250051756654632),(1193,11806479210458210803737),(1194,12147720312),(1195,1157562001754161216),(1196,833250047998459944),(1197,1612349146651205702),(1198,3137657),(1199,3448953),(1200,544988887534608416),(1201,563010432869728304),(1202,123709353918617),(1203,3121473),(1204,3137889),(1205,9445854489600122683432),(1206,1153058409375342761),(1207,549495785898246169),(1208,1544781406935744532),(1209,833250051756556328),(1210,549490835948273696),(1211,3121461),(1212,1153058407294894249),(1213,1860055372158091323),(1214,3416405),(1215,29319919527918515348176916),(1216,1044962121573015718),(1217,53332488495121),(1218,56494705102122083274512523221138948116),(1219,107598198429891477224464425),(1220,238718270457430036),(1221,127008023060630),(1222,833231906056503320),(1223,210015110414430),(1224,75264192573669749831016500),(1225,25692699239112873404039188),(1226,7859123705255805616180),(1227,208915598712924),(1228,29319845709414273399390228),(1229,67076719509569),(1230,833265441161150488),(1231,1918569481602930360324),(1232,66524010545172),(1233,123160269398222),(1234,1711436586065338413),(1235,25636610158),(1236,250084442072927238925756735520),(1237,999917328266346631),(1238,3137857),(1239,2629753),(1240,66524815949856),(1241,16979525732),(1242,549499632041197600),(1243,2629943),(1244,292761466791313440),(1245,8302030241950336450612),(1246,66524010323973),(1247,990909029768831124),(1248,8744783632612264771732),(1249,169328347742228),(1250,3137905),(1251,3023207),(1252,16711122996),(1253,238071984275478),(1254,139104864895060),(1255,16979525716),(1256,262470492037476332793191841836),(1257,136902620020788),(1258,109959216431156),(1259,3791295481418416997865935587144255596971597861),(1260,1445673074249875464),(1261,15385147566807594008612),(1262,1855536378629718081),(1263,436893148682518560),(1264,563003286044246048),(1265,25636429918),(1266,1044947826982305928),(1267,16040648878),(1268,3416373),(1269,175926222856209),(1270,30528992889953937791459348),(1271,495447640419729440),(1272,563006585048891472),(1273,3514709),(1274,9297843613625530097688),(1275,6641553030194527731764),(1276,7822144650911939199040),(1277,7895931627206777421888),(1278,88520954478656),(1279,118210788794515),(1280,3449209),(1281,32039670540121858879045636),(1282,1013394038865428616),(1283,1013411081497002120),(1284,3383655),(1285,24093106279),(1286,25636356187),(1287,25636356147),(1288,1711436586065240109),(1289,1531270607113969684),(1290,1153045214363574432),(1291,60479448416304),(1292,68726859538480),(1293,1477234008990973960),(1294,999920077381402771),(1295,75264192600717739834286278),(1296,563006582632611872),(1297,77378373727299019823964261),(1298,106115020038280),(1299,1261025489527685125),(1300,1040445326731427912),(1301,292766964483670048),(1302,563017031751532604),(1303,1391681012522254396),(1304,136902620119112),(1305,2398346974700297814048),(1306,2398346974700297781268),(1307,7416311777694326096017),(1308,208915598639164),(1309,828750302635261961),(1310,7416419867933875028113),(1311,208915598770236),(1312,9298185943824139460677),(1313,563000534983131174),(1314,27716984929),(1315,27716984926),(1316,25569501287),(1317,828750302635163781),(1318,3800322039550977507336),(1319,170430141210649),(1320,3449175),(1321,83021517217877),(1322,4501469476429635403846),(1323,175928370536496),(1324,3449161),(1325,29319919473868721810046984),(1326,3137847),(1327,67076517937190),(1328,1153058409375146137),(1329,29319845686892426971840520),(1330,208915598712892),(1331,1657384041869484073),(1332,37783433305410893599178784),(1333,169328817643556),(1334,56494725391956002173115378825762603014),(1335,1603349094557589540),(1336,23623114769),(1337,486428896494166033),(1338,564568365877355874538238672920),(1339,20804182054),(1340,7674768860557446594696),(1341,10134429749),(1342,23690428510),(1343,68726255525980),(1344,56497869158021764166160151371535556628),(1345,27918311521),(1346,1724931989905834064),(1347,68725987049552),(1348,5839167541),(1349,3210102802481169088534),(1350,10920927384338698674214),(1351,292760366608547862),(1352,25637412989),(1353,8389599319),(1354,208915598770268),(1355,1603340847749865477),(1356,68725986705446),(1357,25636380731),(1358,13134568224770857803817),(1359,941321048845680688),(1360,1711436586065633372),(1361,8412616123095850721344),(1362,4612122914324849532953),(1363,1585320401322975264),(1364,4612235516959917572128),(1365,175926223011881),(1366,3514697),(1367,29319144656560684773179400),(1368,8302016732799110881332),(1369,68725986730022),(1370,77379554481079565893968025),(1371,3481897),(1372,14020088513050138288205),(1373,1585320401456857105),(1374,77379554458557169307951257),(1375,12544240884268099321929),(1376,136901278072884),(1377,3121493),(1378,1026930674592751688),(1379,563006585048907817),(1380,12101392913613734617113),(1381,8412616116498780954676),(1382,15385147574503101579341),(1383,3547447),(1384,29058547750),(1385,1135026966690889852),(1386,1026919679476473908),(1387,210014909079601),(1388,1035947774888738918),(1389,1013411081497002117),(1390,1387155418031357977),(1391,68725987049545),(1392,3547445),(1393,720660063086248069),(1394,1026930671908069381),(1395,1612345298226176073),(1396,1032498819066746063026261762116),(1397,1477234008990990404),(1398,549499634591768617),(1400,1603349094557589572),(1401,30528956027997586176131104),(1402,12101519022650443767878),(1403,68727597793340),(1404,32644723813294625893433412),(1405,8523332621290513662121),(1406,1319612968828518444),(1407,11363577184513824161817),(1408,46732801212441),(1409,3099161103420054618116),(1410,2695449),(1411,1711436585126027349),(1412,109960827248721),(1413,8117414157133347430533),(1414,756683907134595081),(1415,20804059161),(1416,171154379704025096),(1417,9187383865151929393300),(1418,77380587534779238151618708),(1419,60479649800217),(1420,4612122915425703338009),(1421,10920927384338228887560),(1422,554659404659050867546205044872),(1423,67076517961766),(1424,905324690909896837),(1425,117661972824128),(1426,136901277941812),(1427,4612140932572992127049),(1430,8302030241950336221208),(1431,1441220604597805088),(1432,15384967400829514850324),(1434,124523971655819917963730985),(1435,10920801280799883444249),(1436,210014909030494),(1437,262474118076930293647676858374),(1438,1121523316177813670),(1439,3121509),(1440,4612140928723895943204),(1442,123709756727494),(1443,37480611392548597437677612),(1444,114861087508179586625798212),(1445,67077121941551),(1446,846777897162416149),(1447,33551491928950896100589612),(1448,25636380763),(1449,563006585048530982),(1451,25636610135),(1452,4058770141607484588068),(1453,196819494412358),(1454,981897982156111924),(1455,196820836606022),(1456,1711436586065633340),(1457,130857387212871),(1458,138552827412575),(1459,210563725131824),(1460,828750302635278469),(1461,117107921231941),(1462,1139511872942538905),(1463,15053020599039849799746),(1464,68727597662268),(1465,614079015092344711674588217492),(1466,8389320789),(1467,8389599326),(1468,846777897163235461),(1469,126458065182804),(1470,127558852092039),(1472,1657385141381111849),(1473,563006584579031088),(1474,4612235516961729675312),(1475,14429184071),(1476,238051180060713),(1477,1013430327111630998),(1478,563009333223882800),(1480,12101501001654058950673),(1482,3375225),(1483,8560329696077853819015),(1484,684626311486185496),(1485,1134986279256465449),(1486,954842291477291049),(1487,1026899886588960809),(1489,1603350193599430724),(1490,1135032455792238659),(1491,14020660528483909926972),(1492,1612349146651205673),(1493,210027525423129),(1494,24696938544),(1495,563006585048571945),(1496,13209201878897367883817),(1497,828750302635261975),(1498,1531274456948449300),(1499,210014908588079),(1500,1261054627055607827),(1501,1711436584656314453),(1502,549492487162134560),(1503,53332421550112),(1504,20803928083),(1505,20803952659),(1506,1261025489527668755),(1507,544961945942654984),(1508,1860034480363323417),(1509,1531277205727518788),(1510,3579091739247865233428),(1511,32946955232168386186657838),(1512,8302034753246813429905),(1513,307041169782294350802996265026),(1514,25636487265),(1515,210027525890142),(1517,9150544409203177455736),(1518,20804755494),(1519,307041169819187842248950251586),(1520,11363649242107861958661),(1521,210013029539887),(1522,99135643833552435346219033),(1523,1396163716596441095),(1524,1585320400853245984),(1526,24696938576),(1528,8389599335),(1529,27716730902),(1530,23690199062),(1531,17614096554156082120664081284723015724),(1532,66526963695648),(1533,8302025743298712903840),(1534,1711436584052031547),(1535,210027525054511),(1536,13134568224769045602309),(1537,68725986828341),(1538,127008492937417),(1539,195720251220004),(1540,563006582699860021),(1541,299613528476544790095561170966),(1542,30528992813381748808515604),(1543,170428396429350),(1544,1612345298225864751),(1545,1657393389731881040),(1546,544994935318528068),(1547,6896281739058667973788143892611076),(1548,13208332681420103868489),(1549,108211847827261846859669536),(1550,544953148775759880),(1551,544953148775776264),(1552,1603340847884836932),(1553,495449291633532976),(1554,1603336998922854436),(1555,25636462686),(1556,25636356155),(1558,981897982156013608),(1559,544953148775776276),(1560,1071984270166909129),(1561,68725986992201),(1562,14094897806459651350560),(1563,1612459098283761702),(1564,114861087508179586625601596),(1565,108312969494662),(1566,107599010086635118155767844),(1567,10330505466592283009044),(1568,1441220604597854240),(1569,10551758312384275628054),(1570,1026940575633997924),(1571,10920927381589449711621),(1572,207262304305184),(1573,8389599329),(1574,18135842874288826065534996),(1575,14966300793),(1576,981901280825409620),(1577,118207567093831),(1578,8120705041),(1579,25636487227),(1580,2941049),(1581,7231862348606625349765),(1583,14905446628855839596585),(1584,981902380337037398),(1585,56631627595814),(1586,7564052382712339792012),(1587,1531274456948449348),(1588,2398346963153747886100),(1589,14094312389642162217070),(1590,495452590638350377),(1591,21542715414),(1592,1540340480276619286),(1593,1950076232515371016),(1594,1715930838434857028),(1595,68725785681942),(1596,6641516992599805034512),(1597,84122639843412),(1598,8560329699926614810760),(1599,20871880801),(1600,1585320401323024416),(1601,8191322731717166416004),(1602,24092491798),(1603,14942340134597927993410),(1604,14610298741271156064322),(1605,1612459097813557295),(1606,56631157473327),(1607,1008921229187940551),(1608,12987070831177568526368),(1609,9445602263833815416977),(1610,233653603532848),(1612,1878060425020194884),(1613,11363649245956354228265),(1616,1040453574143320214),(1617,70126110207819738898301060),(1618,1044962120431894662),(1619,1044949476249747589),(1620,70126110207823587592184006),(1621,544988887400448032),(1622,29319919527918515347783700),(1623,170439202234421),(1624,7674750867053080666247),(1625,1013431976714641553),(1626,23958888551),(1627,4501501003276764282912),(1628,8117490733720645304465),(1629,15053002578593220976646),(1630,106397573627092320303743008),(1631,108210667235642776568061984),(1632,13134644785966536564809),(1633,828761847977156758),(1634,14899929159),(1636,170431214927919),(1637,1396172512689307655),(1638,421967749342159459622477478531062644752388),(1639,1612345298024800335),(1640,495449291633590304),(1641,1585320400517718048),(1642,563003284097769510),(1643,563005483121082416),(1644,14020088513050138124341),(1645,170427859460137),(1646,9445746393866841956512),(1647,563009333962178640),(1648,60479716868155),(1649,60479649742880),(1650,7416419867933875011729),(1651,56631359045664),(1652,7416419879479216906373),(1653,210563859578960),(1654,549498535080083536),(1655,1035941177416278153),(1656,1035949974515990728),(1657,4612231013362706186300),(1658,48664835593099931642683474),(1659,37782658546663396620116021),(1660,56631627595846),(1661,6789217058628868120709),(1662,828750302635237509),(1663,1657384043010334737),(1664,12618036865013211799574),(1665,25636429921),(1666,463924094107779104),(1667,22951944277),(1668,828750302635262087),(1669,544988887534764112),(1671,756688860038086696),(1672,1121527164670107745),(1673,1477220814515544081),(1674,210015110357086),(1675,123709488226505),(1677,1603340847884836900),(1678,56631358988353),(1679,8389599342),(1680,1531276106215890964),(1681,71946493676246669232047892989447651334),(1682,29058572310),(1683,1441220604597805104),(1684,16040706225),(1685,14905446628856040955950),(1686,7674768869354546274440),(1687,8120606745),(1688,66524815949841),(1689,3969702804136231098608645083420124049188438060),(1690,66527366127657),(1691,8255381526),(1692,8120606742),(1694,169328817643540),(1695,999917324977979526),(1696,83022926888985),(1697,563005483121025065),(1698,4612181467719021535264),(1699,7859069662060277170216),(1700,1121520017173348545),(1701,9187491980684071280793),(1703,981897982155882520),(1704,828755250907390085),(1706,1013420429225042073),(1707,1153045214564941977),(1708,68723973562421),(1709,120960574890117),(1710,1013431976714698897),(1712,66524815892497),(1713,66526963572796),(1714,34714098371530974360876913147404806476809793323014),(1715,8264952076524132671509),(1716,14020088513049064284205),(1717,1585320401457192977),(1718,51682885673013),(1719,20804984882),(1721,7121298999747529801873),(1722,7932928713543084351635),(1723,8117414157133347471493),(1724,175926222856217),(1725,9445746393866841620625),(1726,2924853),(1727,8301904129062719373460),(1728,9187491964736656031892),(1729,436900847075991577),(1730,20804182041),(1732,1603338098971279396),(1733,12101555048698482335814),(1734,292766964483620886),(1735,1121502420356219028),(1737,170431214952489),(1738,9187518998432538239112),(1739,1121523865665151129),(1740,2150158273189152981948456065581074),(1741,20871856238),(1742,1878068121400131637),(1743,175926222913561),(1744,29058572313),(1745,14899929223),(1746,210021687181415),(1747,309521886043794948981476966473),(1748,127558852731015),(1749,136904701452423),(1750,1013411081496985736),(1751,1720443784515035223),(1752,1585320401456799761),(1753,15385134050510482612274),(1754,15906668685),(1755,68726389776454),(1756,1387164214594281513),(1757,2941237),(1759,1153045214430617760),(1760,6789163015433339699345),(1761,8301904129062719357064),(1762,1657384041668223024),(1763,20871880807),(1764,991319),(1765,114861087508179586625536036),(1766,12544240888116389945364),(1767,15385039467770878173204),(1768,202315508604967),(1769,15385071001762416369684),(1770,175926223011885),(1772,292766964685078550),(1773,8191322730618124664967),(1774,7220787912409933663549492291813412),(1775,1040455223679312073),(1776,563006582632710192),(1779,1603350193599184932),(1780,1261043631469543432),(1781,1585320401457225760),(1782,13909331475868269846596),(1783,28991873121),(1784,3969679664935280474793129573946818688950059052),(1785,1116976830227726456),(1786,25692072013785570260287513),(1787,252559716987521837668862312452),(1788,8412679160296561352741),(1789,9187383869000824160409),(1790,14610744602581732540482),(1791,9298059812248247607377),(1792,2150158272886700134584118252052486),(1794,1657385142522028080),(1796,6789163015433339715719),(1798,61151384132409519189228543474475073556),(1799,1139532215585275928),(1800,11363649242107862130708),(1801,1387164214124421140),(1802,4706083584322330994628697534021797),(1803,9445746396615688069273),(1804,262472305979671137239970709570),(1806,207266130001999),(1807,1044962121572753543),(1808,1121523866067132513),(1809,990909029500002437),(1810,8117526773515532419205),(1811,13134536681430517702697),(1812,1008890439170834528),(1814,130857454854183),(1815,262463237744553761984097738756),(1816,76170628652454438862200956),(1817,10920927384338698674184),(1818,1612380483202375781),(1819,66524815941664),(1820,828750302635278483),(1821,828750302635253896),(1822,1720442134777831503),(1823,170431214854169),(1824,25636610151),(1825,27716984935),(1826,68726389776432),(1827,117659824758836),(1829,126034243319974085320417305),(1831,193520556802128),(1832,12544348975607361216585),(1833,2150098845719447346883892655210500),(1834,210014909087841),(1835,210015110414433),(1836,210015110357089),(1837,175930249584685),(1838,13134536697925339521029),(1839,37782953658532082238308398),(1840,163284389371945),(1841,7932928701997742456979),(1842,107599010086635119296413717),(1843,9445872500154973159584),(1844,15089819494548301324294),(1845,37480611550193828399530053),(1846,56631359103049),(1847,1477232909882040388),(1848,262472003194750851079660224556),(1849,25636585519),(1850,12101482989454908489736),(1851,202317387800623),(1852,2150145887743171664255145149112326),(1853,574473093789347045242760929446),(1854,762659319474357767117593583620),(1855,1477231810236194886),(1857,9187527986387922763828),(1858,1824030971037630470),(1859,1117016417478754424),(1860,9150598490336890331256),(1861,9297920205609078169724),(1862,1603336997244870692),(1863,1720502616507859066),(1864,1720577375983206447),(1865,1657385143259996197),(1866,563017030409371740),(1867,8301845569623179034640),(1868,123709890871443),(1869,115465550332414659532439588),(1870,557133772990069310000443998260),(1871,210014908571687),(1872,7464179298092780476264407829102596),(1873,15827761329388399509577),(1874,9335065932723052249140),(1875,10330505457795518857223),(1876,2072663),(1877,114852565098908380782043185),(1878,74961702832839809687953528),(1879,549499634591768623),(1880,1013411082570768517),(1881,33551602609415338357899308),(1882,2535563671855448907461402672087084),(1883,102762421355449467036540948),(1884,563003285574426644),(1885,1585320401322582033),(1886,1153058409308160169),(1887,46733606690841),(1888,1153058407294771353),(1889,17614319690372888063741565640496234533),(1890,4612140935321771196489),(1892,77380439762640221418094616),(1893,32522202726094008448461711847363246010570252075074),(1894,175926222782481),(1895,175928370536465),(1896,6247705145133200958469876819853316),(1897,990879888884990013),(1898,37480611406061045989883941),(1899,70125113957525223174865041),(1900,54503702581409386520854173716939063300),(1902,486445391383273513),(1903,463926290513469460),(1904,71939646596699985308696598),(1905,557140121178904981742852243600),(1906,30528513261094473547677716),(1907,274854728576339464525260996652),(1908,12064553466461813907462),(1909,56631627259945),(1910,127558852395174),(1913,960734561463297069618152284164),(1914,3468280652822080651284),(1915,238048294379556),(1916,56631358922793),(1917,56631157497897),(1918,515041091128496350622567727240),(1919,2150098845719558045365482201071620),(1920,1153045214430175327),(1921,14906410421716555046944),(1922,1139536613565079697),(1923,122608030015634),(1924,3468280652822080782356),(1925,292766964685078548),(1926,8302034753246343667857),(1927,10330505479785952739345),(1928,1116976278525190177),(1929,304565289076457720656460890156),(1930,945823670625571699057339252780),(1931,5903647236803349586053),(1932,122105418914195276265070624),(1933,7220787912409933663550592340410414),(1934,1720571877619720230),(1935,1842030526073356337),(1936,17614096554156082120668583234478899241),(1937,8117526762517664243845),(1938,860289795288826018),(1940,1387141674538803220),(1941,35737685041172),(1942,136899398893592),(1943,15385471822129722204201),(1944,139100301197364),(1946,92368640942129),(1947,122406432757876082136391684),(1948,1121498022309003316),(1949,1603389776487833701),(1950,13134969048988199067689),(1952,9445746396616157946057),(1953,563005483121082409),(1954,1040449724912836774),(1955,202317320953929),(1956,209461327659033),(1957,4612235516959917514777),(1958,68727597809758),(1959,10330559516384881221654),(1960,1121527164602753222),(1961,2535563671855190409825249164050436),(1962,562985691576180756),(1963,252559716987521837669197955076),(1964,119997324875342711259078660),(1966,963875881762857024),(1967,1878060425154437188),(1968,13134568225872584286281),(1969,1139534414541824193),(1972,8486484173537817460935),(1973,60480052174889),(1974,14430027871),(1981,252559716987521837670137520149),(1987,940898810617582739228304310309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2689477 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21743af8a2310bd 0x18e40a884f913ee 0x27242ed8751109e 0x1d463028e9482a3) (w 0x3a723afc6391445 0x1d8e0a88093000a 0x5cc0aa8abd026d 0x1d8c30081a70202)) (q (w 0x4de4c881510126 0x135428f86011641 0x20cc42f81a7158e 0x27244c885730ace) (w 0x54609b85db10ba 0x10ec17a894d0b91 0x9c3e0817d052a 0x1814080858d011a))) (q (q (w 0x5f4053845082e7 0x14946df82f51616 0x3ce4300829319ae 0x176c42e817302ba) (w 0x215409b89c91322 0x29e08081a702a2 0x1d6c29985d11b4d 0x181409bcaa10f46)) (q (w 0x1d8e242885882e7 0x282c5ad8ae706fe 0x176c42e815110aa 0x26442b4885f1392) (w 0xba48ac0a71066 0x10ec13e87c10362 0x13546768315084a 0x24442f8605122a)))) (q (q (q (w 0x29c41989730ad2 0x176c42e85ed0b1a 0x54442a89c91322 0x29444848856805f) (w 0x241c3d884c70252 0x13141dc40a789aa 0x29e23a80a710ce 0x13c40a8c4cb16b9)) (q (w 0x29e24e80a710b2 0x176c42e84d50ea1 0xbe41808eb48773 0x127650c8cd70b5a) (w 0x25cc79c82930e5e 0x24262c686050bda 0x18b224ec2930939 0x24561a2827d16ce))) (q (q (w 0x263c4a6c5ad1d69 0x1e740e389431852 0x245417a8b611682 0x159c2928855084a) (w 0x12744278d970c72 0x29c3978ac710be 0x24240d3858d0c0a 0x13541dc85dd10ae)) (q (w 0x214443085db10ba 0x18e45118e82814f 0x1cbe2ed885d1b2e 0x10a43e08c791a59) (w 0x170413e8297084a 0xbe475a85ad0b86 0x1c7c5b089a51cee 0x241c3d787b3124e))))) (q (q (q (q (w 0x216427884ef16ba 0x135443088511292 0x213c0d3858d0c0a 0x242405388330e5e) (w 0x21440d385dd10ae 0x13542ed885d10c2 0x355c053c9c90772 0x163414b8b8c8773)) (q (w 0x20ca484c42510ba 0x213c5c6872f052a 0x21742c687c11212 0x69c29184250bb6) (w 0x1cbe1dc80a7094a 0x148c39784bf1561 0x219c1dc80a7034e 0xa4c54f85228e5f))) (q (q (w 0x1cbc4b98f39034e 0x29c2f688670b1a 0xee425285db10ba 0x4b43be43b98bb2) (w 0x1df6244872f825e 0x1ec45288d071649 0x219c3be885916ae 0xbc05383b90c66)) (q (w 0x29e07b8686805f 0x32621dcc6e51d9d 0x17044a787770b96 0x182c59c477d8b1a) (w 0x1bcc37a86b31912 0x2fa460d83468deb 0xce619c86aa868f 0x2b3c0f48bdd15d9)))) (q (q (q (w 0x3772484cba90eda 0x199c42c4915838e 0x286c03483929323 0x30da4fbc43715ea) (w 0x2ac255ecacf0ece 0x2b9e28f852509de 0x2b9c25f8d7b02a1 0x31cc3db41518356)) (q (w 0x1354483818f0236 0x12940a88d490f82 0xbc3f080791392 0x148c0da87c082a3) (w 0x19e2573c4250876 0x14ac50f4679831e 0x21542ee83990ace 0x6445104aed9582))) (q (q (w 0xbc3f089c90526 0x1f82577c83310be 0x304a594c02f1c7e 0x176c42a885d15ce) (w 0x1c7c59488330da2 0x39043db87b3159e 0x217c42989c90c72 0x17443aa8da69653)) (q (w 0x21741d38acb15f2 0x177442b8cc51392 0x176c573885d0b1a 0x181431c8b2915da) (w 0xb7c75e47559392 0x20cc0a8875095cf 0x2bb42ed885d15ce 0x54626a89c90c72)))))) (q (q (q (q (q (w 0x272456384d50ea9 0xb7c419885f1582 0x2be60d68a229583 0x217431c885f0bfe) (w 0x180a594c9c90bb6 0x2b0631c8b291582 0x2ca6594863912d9 0x20cc0f486cf1391)) (q (w 0x2ca4560885910be 0xa8615081de8d9f 0x2dda560c8531a3d 0x256a594c1450302) (w 0x1e8c504875b039a 0x2c920e6c5270f3a 0x2d6c42f4b2b895e 0x1962599c37f0732))) (q (q (w 0x29f46484b418566 0x2af43d84a7d8c0a 0x181455ec62b0f6e 0x214c43281e91392) (w 0x2b2c5924b438a7e 0x21744e4858d0a66 0x2d84607820a96ab 0x1a943bb87a51542)) (q (w 0x1d84488875d159e 0x1814430885116aa 0x16b44e4885d0b1a 0x82c2e98a988417) (w 0x24aa105c9c90b5e 0x181410584a909ae 0x10dc4e4885d0b1a 0x82e43285db10aa)))) (q (q (q (w 0x157c42b837f0d91 0x78442a89c90bba 0x169c68885670416 0x2d0c42f85db10ba) (w 0x16344e4420b90ca 0x185a495c5db10ba 0x18143d789271656 0x395c432892b1392)) (q (w 0x82e43289c90416 0x287a495c2331cf5 0x10dc50488551666 0x2a844a788590f3a) (w 0x169c42b84af1292 0x18142b48d110bba 0x2a664e4885d0b1a 0x250c37ac6f51059))) (q (q (w 0x10d42158b2b9412 0x2a844a7879d039a 0x218442884af1292 0x2c94293858d0c0a) (w 0x217454c885f10a6 0x21944e4820b1066 0x2a662718cec8417 0x176c1054b25886e)) (q (w 0x108c3d6420b90ca 0x2a842e88c748847 0x2174565858d157e 0x5443aa4b43874e) (w 0x2194105885b0d9e 0x82e2b3860282a3 0x142a0a8c1511321 0x138c4b046cf9206))))) (q (q (q (q (w 0x240e2f188668eab 0x258603780670c8d 0x342a1bcc5e706f1 0x216c252842509c6) (w 0x10646024b55899a 0x26ea5abcdc910b2 0x7842af49bb87ea 0x17dc3cb86a5041e)) (q (w 0x2d9e419829500ee 0x1824143828f1a65 0x2a842e485cb0c0e 0x1e3449389110b1a) (w 0x155a143c7930e3e 0x2144143885d0aca 0x106c201842510c2 0x17bc22287c1082e))) (q (q (w 0x105c22287c116ce 0x219c25289bb0836 0xa1e5ab885516aa 0x1d1c42d83d710a9) (w 0x2d5c14385ef0f2a 0x10641438c8f0ec6 0x219c5608b5707ea 0x64c3f0428796aa)) (q (w 0x21742c68b84851f 0x2ac43e082970bb6 0x213c30284a5084a 0xa1c43289c902a2) (w 0x266a1ebc85b097e 0x54442783d7084a 0xa1c43289c90c0a 0x28244a1813c850f)))) (q (q (q (w 0x3c8a1ebc5a9027b 0x46c173441985ea 0xd0c2d78bce85cf 0xd8479846078a66) (w 0x3cc4433476390ce 0x2b2c5998afa9337 0x20cc2e484251336 0x1d8c4e881c7048e)) (q (w 0x214c5e7853306aa 0x214474d85af0b5a 0x172c3178c2910c2 0x2444723862d0c16) (w 0x1c7c3c58a090f1a 0x272443285ef0f26 0x332a3b1c52b120e 0x12e442946718ce2))) (q (q (w 0x27244328e470b4e 0xdfc2a348338c1e 0x26ee2e884851337 0xe642b182750ab9) (w 0xefa0eec1dd0b6a 0xf5c42f42758112 0x1354635837f0732 0x17bc3c589430c5e)) (q (w 0x27244328e471066 0x247c3a148338c1e 0x219472384870226 0x21945ca860f1392) (w 0x1d0e26a860f1392 0x391c3a18c591665 0x2724432883310ba 0x87443247438c1e))))))) (q (q (q (q (q (q (w 0x1d0e3a1860f1392 0x2fcc419c1131315 0x1e2c723874310a6 0x183c4e488650be2) (w 0x1d0c42983991eda 0x183c4e488651c8e 0x2bee61d83c28e87 0x1d8a1a3c4d9068d)) (q (w 0x138c2f8878b1286 0x2444578862c8ec7 0x17bc4af878d0f62 0x2bc620683ac92bf) (w 0x2d5626f84270c52 0xeb41d980430725 0x137c213850296af 0x8ac150822896cf))) (q (q (w 0x2dfe54988588543 0x34624b80d11b31 0x122a24bc3a30915 0x2ddc4334b8d825e) (w 0x1cbc0168964971f 0x424232402d8912 0x13542f18b8e88cb 0x240a016c02d171f)) (q (w 0xb442d4b939896 0x1774432402d9726 0x1dda016c02d1727 0xa1c0be4ba19ebe) (w 0x9f405081a30196 0x6646b189b105ea 0xdd456a8618850f 0x216c0d884c70832)))) (q (q (q (w 0x1e344938109050e 0x12640b042878be2 0x1934055818b030a 0x20e418086af0d02) (w 0xa1c3e081950506 0xb2c2e782b3056a 0x17c43cb8acf0d16 0x644308851135e)) (q (w 0x71c2cd85348157 0xad432c85e710ba 0xb2c16785d30566 0x1e5c3c68acf1222) (w 0x6940ae89590be2 0x42400c886110a2 0x1cbc5c980ab109e 0x2ae481802d0226))) (q (q (w 0x240a141c9c70b81 0xa1e3c58943120e 0x138c42d81051409 0x2ac01685f1050e) (w 0x282c4ad402d9726 0xa1e08789948157 0xdd62ee8b8f10c9 0x219220cc24d0a75)) (q (w 0xb43f085dd0bf2 0x131c340c85b0933 0x128c06e83de8e5f 0x1f0206ec8f106de) (w 0xeb403a84251aba 0x17bc3ca8aad075e 0x368c1bf80dd10aa 0x11cc24283550912))))) (q (q (q (q (w 0x1f8440186810e5e 0xdd42ee8865005a 0x289c45a864e81bb 0x139c33e818d079e) (w 0x2ddc3cb851d09da 0x33424c85ef10b6 0xdcc1b48c8310aa 0x2184428847307e6)) (q (w 0xf9401687e11006 0xdd424481131b46 0x219406e85e310ce 0x37606e84cf0bba) (w 0x178c43384971581 0x177443280dd050e 0x1f045588a7886eb 0x154617818d031e))) (q (q (w 0xb43f08287009e 0xdd408983d501c2 0x1562ee886501ba 0x216c617802d051d) (w 0x1f841ba811300aa 0x3842ee8865005a 0x13c45ae402d81ba 0x368c143405589de)) (q (w 0xb424c885b00aa 0x924196402d81ba 0xa1e2138cd281bb 0x30e2147c2f31e49) (w 0x170a1bac911124e 0xf2a1f9c5a91742 0x12660d380070202 0x25f442e858d0769)))) (q (q (q (w 0x194448643b59222 0x24444be835b0b1a 0xe3c37887168947 0x12c2028297087e) (w 0x15240558ced062a 0x181429385a91416 0xb8c3fd40ab8b1a 0xe6457d4315909a)) (q (w 0xeec677438f8fb6 0x30321ddc41d0916 0x11b42ea84cf8ba2 0x367c0c889d88ca3) (w 0x252441f46818226 0x6543e746f1907a 0x231c4a488d48e2f 0x39dc09f89d08e5f))) (q (q (w 0x37b42fb4803920e 0x2b5c19448b586b6 0x1e2c4a187970dca 0x249c17f860519b2) (w 0x130c61649038f1a 0x6d46bd49598976 0x3c22c890c92b7 0x1bc34686910c82)) (q (w 0x115c236499580ce 0x1bcc37c86b31cd2 0x21745e7895e938f 0x16b430585e11596) (w 0x30a4317862d0b5e 0xb442b885109aa 0x2a541f58d8a92bf 0x2ab43c689271cfe)))))) (q (q (q (q (q (w 0x148a1f5c5ef0f2a 0x176420749d989de 0x28160d18b0a881f 0x1672513cd591811) (w 0x1c1e5459d8afe 0x10861cf84208797 0x80a3eec3d10fb9 0x301c74d420386b6)) (q (w 0x30c13780b294f3 0xca443840b38196 0x1fec076886684df 0xffc12c81769583) (w 0x966005828a82ef 0xffe2c188230e25 0xc0c51f824f14d5 0x1e34493879715c2))) (q (q (w 0x36fc2258c44849f 0x47c73445838a4a 0x116a0a3c149028e 0x39a45e2445b8862) (w 0x51c03780670c9e 0x51e2c6853880df 0x19c4b084ed0159 0x2ee46218187030a)) (q (w 0x6444d8886b183e 0x17bc3cb868b0cfa 0xcb41468c0a80cf 0x4b40978772815b) (w 0x61e17582ca830b 0x51229cc5631301 0x265a036c06d01d6 0x112c56c449d893a)))) (q (q (q (w 0x225408d80668ee7 0x30414e82e480cf 0x376c0ad81710206 0x121c111805300ae) (w 0x217c18d8a048183 0x44c0978d3907be 0x22c403387f30182 0x18dc22688f310ee)) (q (w 0x14740af81670c66 0x13bc2d28165142a 0x252446784cd104a 0x11143b940678356) (w 0xd542cf84008183 0x2f7c55f846911ca 0x18bc487860b0b5a 0x183c47788950c5a))) (q (q (w 0x1e2c4be894307ca 0x59645885ef0f1a 0x1c64146843f0ef1 0x16b435989d1179e) (w 0x18b4317860b0b5e 0x13e447788951852 0x23944ae83a7016a 0x18cc47981651e0a)) (q (w 0xf94052863710ee 0x149426a84f115b2 0x13e403380c10a3a 0x252446781ab099a) (w 0x30626a82e680cf 0x59622284f10a39 0x19e03385e31181 0x233c0b3cdc9081d))))) (q (q (q (q (w 0x1d414b868082e3 0x21dc10987f28447 0x1f4c0dc81ad034e 0x84e2ec88f300ce) (w 0xc6443b81951071 0x19c3e9821305ea 0x1fca109c5d911e6 0x69c24388770446)) (q (w 0x146c4588f69035a 0x2b642788f411b7e 0x1f4c266803b0426 0x23ca0b8c17100ce) (w 0x21dc14b85d91a62 0x19c3e981710c6e 0x1ce1f6807280cf 0x5c62048407131d))) (q (q (w 0x3b5a109c24f0be5 0x164c5fb4223854e 0x186c30b818704a2 0x177475f88c8849f) (w 0xc6e2658ad2853b 0x50603a81411a25 0x6340a081ab0fb1 0x13bc718414181da)) (q (w 0x235c28f8dbf0a4a 0x24342388455094a 0x344c582814487bf 0x349439343ed80ea) (w 0x3b41f687d907be 0x25c468043df8282 0x29041ef440788aa 0x23242fd85731172)))) (q (q (q (w 0x27242ed88ed0bba 0x252446b43df8236 0x17742fdc8c9087f 0x1a041dd8a068d03) (w 0xf7c3fd85ff0ad2 0x4bc75886308e33 0xf7c3fd85ff025a 0x1774464843f0e32)) (q (w 0x235c5b28d6c87bf 0x574745812d0bff 0x2b0418a81a70e33 0x17b44aa80e101da) (w 0x21342ee88c91392 0x272417187188ee7 0x303238cc5dd1192 0x14fc156805d0386))) (q (q (w 0xa744e447798a4e 0x1c6638c87fb1047 0x1c6443f895712d9 0x235a38cc3df09f2) (w 0x101e45c88c9080e 0x27240a081a70ff5 0x290438c85dd1192 0x177446485db1172)) (q (w 0x21fc14e83148283 0x21fa38cc84d0da2 0x1de2412c6d11046 0x272441287fb0136) (w 0x1de62ed88ed07be 0x26c5898519078d 0x146414e87fa8a33 0x1c64301877906aa)))))))) (q (q (q (q (q (q (q (w 0x21fc3b983df1392 0x504340884d0da2 0xd41354141909a 0x3643e3805b0e9e) (w 0xd402e426b8296 0x2904203812f0c62 0x1fec18a814b04d6 0xf7c2ee88c90bb6)) (q (w 0x36429f8773109a 0x146a0414b8282 0x3640a581390222 0x17742f689550282) (w 0x21fc4ab8ae68223 0x52e27c88230283 0x1d3a135c4551219 0x22e404d808b1c76))) (q (q (w 0x69c4be8d5104d6 0x17b44aa82170d8e 0x23242ed88ed1392 0x1d3a045c8d70bba) (w 0x22c097812d1d62 0x23d40a587fb062a 0x22e42687730222 0x29e5b480a70c61)) (q (w 0x1fec18a8a610a26 0x213424b848907be 0x13e40a0829d0116 0x23d2088c9c9109a) (w 0xdfc26a811119f2 0x176c476848b0912 0xc52045c6810116 0x1fea088c08b0236)))) (q (q (q (w 0x23d46d4811b014e 0xdfc26a851319f2 0x44c24584890c06 0x176c47683df0d02) (w 0x22e426808b0222 0x3b32053c1b11b81 0x1b432741118336 0x52e52083b28283)) (q (w 0x23b2135c5dd1191 0x23d42d4856d1212 0x232214ec08b0416 0x11ba18ac5dd0bfe) (w 0x303425286c10ba2 0x112c15685251c22 0x16dc56988ed1482 0xc546bd88f90bb6))) (q (q (w 0x55c07080f910ce 0x1c006809d0362 0x1774464808b03fe 0x2b6c3a7429d853a) (w 0x180c1dd848b0746 0x1774464843f053a 0x2adc5cd8210853b 0x23415682cb0d96)) (q (w 0x4b44e485b70e9e 0xa74089804f0d02 0x262214ec08b00c2 0x56c0ae811301c2) (w 0x27242db82ad034e 0x11ea14ec29d0116 0x13c418d4315834e 0x1a040d3852313b2))))) (q (q (q (q (w 0x38cc47641338266 0xcb436f85db0d3e 0xc6e3ec819500ee 0x2b4c45c844b1736) (w 0x69c28f84ef11fa 0xb8443f808b156a 0x1a0414e82db10ce 0x44c03143a38266)) (q (w 0x2e6c3ec8487032a 0x28545698445082e 0xe8c28683f50a2e 0x219c15686810266) (w 0xa7417082db10fe 0x26dc49e40638116 0x1f64243811313d6 0x1f62099c445082e))) (q (q (w 0xbd450286db13d6 0x24f46ec874f123e 0xa76089812f025a 0x2b4c45c844b0635) (w 0xa4c14e88f911fa 0x255c28881330a2a 0x10fc045806309f2 0x8dc0b441339392)) (q (w 0x2340508efd02ea 0xa7408087d9097e 0x4bc096874f13d6 0x247c17a86db0d02) (w 0x27240d3893d1bb2 0xa4c31c81ff0226 0x22c27c806312ae 0x176c1bd41698266)))) (q (q (q (w 0x5dc04e80a50802 0x4d447a80f71316 0x122456984d50a1e 0x18e40ff874f083a) (w 0xadc099845f0116 0x5a447c8063034e 0x14e029848a8267 0x2934243839f11e9)) (q (w 0x24d40ca8ad30a1e 0xa401387d90796 0x14c0998007011a 0x69c045829300c2) (w 0x23e427c806312ae 0x17f40ad400782d2 0x1c03181a702d2 0x9e0498ae2800f))) (q (q (w 0x9ac4e480070d01 0xa62d48908800f 0x14e1de83fb1951 0x18e0f485a91579) (w 0x2ec2099c69b166d 0x398416686cb0ed2 0x176c43388ed055a 0x46c04581e90bbe)) (q (w 0x2f2209ac0070ff6 0xdfc46b86b908aa 0x232424681f915ba 0x17746d589c90b6e) (w 0x1c3fd808b03fe 0x9aa09ac13511ea 0x176c4e488ed00d6 0x1fec04581351172)))))) (q (q (q (q (q (w 0x3b944c94007800e 0x5a60ce87d8826b 0x1d3a0bac1071b59 0x34aa07cc10701f2) (w 0x72432741078d42 0x234040874e82ef 0x4bc096874e8103 0xc6e33388d6853b)) (q (w 0x223a1d1c1a30fb1 0x235c0818905053a 0xf7e2f588c91292 0xfd645c8d6305ea) (w 0x70c0938d8903e5 0xb1c1178187181e 0x1a6436b81030612 0x29045748cbd1056))) (q (q (w 0xadc45288fb11da 0x1e344888797159e 0x17cc3ca8747155a 0xe9c0ff85eb1192) (w 0x92417a868905ea 0x1b940cc89b10656 0x3c52117c5f30f2e 0xa2413f8d631286)) (q (w 0x17cc4d8884d0f16 0x66415b88fb045e 0x2d1a117c4e310fe 0x2b3c19581870492) (w 0x26c41f487970dca 0x2ca13fc1990be6 0x1f6422680a11a2e 0x69c42689af13d6)))) (q (q (q (w 0x23ec13f88e31aaa 0x24c0978113056e 0x23244a488d7053a 0xb641ef427f8bd6) (w 0xfd4188887e8513 0x223c14e817511c6 0x252446b83a705b2 0xa2404d85eb1192)) (q (w 0xa262ef88ff0206 0xa2445c82d9045d 0x3a2c0b780de87bf 0x5be16c82c702b2) (w 0x5d4471831107bd 0x235c0b7829d029e 0xb1c2f588c91292 0x35d4745414f85b2))) (q (q (w 0x252446b814f02ba 0x53e16c85eb1192 0x2546ff85e90295 0x232414488b900c2) (w 0x694117414b8bd6 0x5be14488b905b2 0x5bc0a987030295 0x252446b829d05b2)) (q (w 0x53c0eb85eb1192 0x52c34388e28297 0x235c0a781d7053a 0x17ac46482d91292) (w 0x11641a4414b92aa 0x40c0a5414f88ae 0x11c40a7846a8297 0x42e097810a829f))))) (q (q (q (q (w 0x252446b812f1985 0x23d20b7c5eb1192 0x4bc19b41758376 0x21346b087d90102) (w 0x23244a488d70296 0xb5443f800d0bd6 0x262c47a416f82de 0x5d20ddc29f03d2)) (q (w 0x1354243837f0732 0x252446b827f0376 0x23240a5884d0be2 0x10ec3ec41758bd6) (w 0x252424488d68377 0x6ea0ebc5eb1192 0x10241a480cd0102 0x23ec03083b1075e))) (q (q (w 0x169c47a815516c6 0x182c02381e103d2 0x18b45f9829f0c5e 0x5bc07c81d709aa) (w 0x1e54556878b1286 0x23240a5884d0be2 0x3360ba88b90bd6 0x79c273899f1309)) (q (w 0x104427185d5056a 0x2fcc16582cf0032 0x334089829d06fa 0x4e415b88a511f6) (w 0x1e5c567894911ae 0x1e2c4a1878d12fa 0x23240a5884d0be2 0xac14e40cd8bd6)))) (q (q (q (w 0x238a0bacd7f02ba 0xc44462817509c6 0x17ac464894911ae 0x21fc16a816f01f2) (w 0x2f5c0ab4175819a 0x33443f82d502ea 0x1e5c3c58acf1286 0x3360b780f90be2)) (q (w 0x33447f82db1985 0x296c2ed8a4082df 0x23fc00388e309c6 0x37fc03081971172) (w 0x33a467d815d0fb2 0x5bc097829d01f2 0x23fc00382db11c6 0x23244a488d7019a))) (q (q (w 0x177c47f40cd8bd6 0x26c414883a281f3 0x21fc066884d031a 0x3340d280f90296) (w 0x52e2938c14819b 0x11c448683f11405 0x1e9c583416f86b6 0x243437989f30d66)) (q (w 0x11c2a28a030726 0x311c56484330852 0x172459b85c3028a 0x19d434e86fd0eee) (w 0xd6c251858d0526 0x3974501417580f2 0x79c48582cc8377 0x10143858647054a))))))) (q (q (q (q (q (q (w 0x2ab47288be51592 0x2b3c4be89270e1e 0x17c43cb878d0f2a 0x179446b85df11aa) (w 0x3ac1ad88d11112 0x396076885901ca 0x235c03585e510b1 0x2344444817483af)) (q (w 0x1d845d1417583ae 0xe4a117c1d706b6 0x14744e384d5158e 0x2b2421284050092) (w 0xd6c468888917ca 0x128c37e427f83ae 0x8bc33e814504fe 0x174425284b3035a))) (q (q (w 0x1e41ad890d08e2 0x14ac10388cb03ae 0x5d4438806b10b2 0x174466081ba82eb) (w 0x1c9c33e83348377 0x32ea0bac07902ea 0x3940ba41d79cd2 0x5d6016885681cb)) (q (w 0x24442cd8261147d 0x6bc51e4207924e 0x8be35688a6835f 0x2a5209fc13f16ed) (w 0xa2a13fc51d094a 0x56c5908e3b00b6 0x1bb4583836480b7 0xa261f386af13a2)))) (q (q (q (w 0x36320bac4af02e9 0x11ca148c2f90566 0x2bbc427429d86e6 0x185a19ac5ed02a2) (w 0x2b0c4cb43379d6a 0xd2642e86051686 0x39cc48384ed1d69 0x249c4a189a507c2)) (q (w 0xdfc57a86fd0df6 0x21842128ab1168a 0xd242c6860510a2 0x176c42e86ff0f82) (w 0x215c01787e110aa 0x27243338859005a 0xd962f68151109e 0xed45b080e11da5))) (q (q (w 0x241a1b9c85d124e 0x15405283730f5e 0x6ac1b2851d09aa 0x1bfc3e08349094a) (w 0x213c42a85db10ba 0xbc3f085ed02a2 0xb442b89c90c0a 0x14721a4c66710b2)) (q (w 0x2402a81ab1d32 0xe5442e837106d6 0xf141e38b330736 0x4443e0844d0132) (w 0x1edc3d886e50ece 0x214c19a85730c56 0x18141a483a715da 0xbc3f0866710b2))))) (q (q (q (q (w 0x17b40a8884f1392 0x6642718bbc805f 0x216c0ba89c880ab 0x181402a4175805e) (w 0x213c017885b00ab 0x27240ba85ed02a2 0xc745c386c8805f 0xbe017899082a3)) (q (w 0xb8c5898cf502b1 0x94c01a81de82eb 0x1f1c2a9822b0452 0x1bc1e741df8ae6) (w 0x182c248862c80df 0x116c143806e84a7 0x40478b406f89b2 0x1be0c9806e866b))) (q (q (w 0x2f1a1a4c5e110cd 0x219a1b2c01f004a 0x2e5442d8743148a 0x393a1b5c02f10ca) (w 0x1e543a38855086e 0xdac01788650be6 0x1d8c432436b90b6 0xd221b9c85d005e)) (q (w 0xb41b58857095e 0x264442d837310b6 0xdae08f8ea68693 0x1d603a818f183d) (w 0x302a1b9c4c71ab9 0x1e5c37281911cb6 0x9242e143b58be6 0x257c24243df8c32)))) (q (q (q (w 0x391c2fa878b1286 0xf9e01788650e86 0x219a056c1910159 0x16e448b43e787ce) (w 0x17c43f2848487d3 0xfd6017886507ce 0xfd442c8a9307cd 0x21921f3c02f10ca)) (q (w 0x2f021fac02f16fe 0x6c0aa80f10226 0xd243f081a700c2 0xfa41d743fb81c2) (w 0xf9c1bf83fb0762 0x1e344938797159e 0x21942f88795155a 0x16e413f43e9805e))) (q (q (w 0x25ec75a427f884a 0x2a542e484610492 0xfee2d685af147e 0x25ec165803f1405) (w 0xd741fd8e5f0566 0x1c2413f83b1075a 0x1f840d383e90946 0x2b3c3c585af0692)) (q (w 0x2ab43c689270f2e 0x17c43c9871f0f2a 0x1c2c3378b7709aa 0xfac42888610b5a) (w 0xf9c1bf802f10ca 0x93c233814484ff 0x258408d83af076a 0x139c385827f1786)))))) (q (q (q (q (q (w 0xe6442b885507d6 0x21845bb83f5005a 0x14fc1f3837f10a2 0x19f456785ad0c0a) (w 0x2ab43c689270f2e 0xbc43285f10f2a 0x9fe01788651a3e 0x10941d8865d0759)) (q (w 0x135427381b50a42 0x1d450785ad0f82 0x18dc08d889706fa 0xe7c752837f10c2) (w 0x1e2c4a1834907ce 0x2b3c5e18795155a 0xb442b85f50f2e 0x219c3a188551c8e))) (q (q (w 0x1d6017886504fe 0x213c056c11b0159 0x17d43cb86e500ea 0x2184428802f10ca) (w 0x10ec74b851c80eb 0xf9c1cf8ea5084a 0x250c03a87e112be 0x1d0c42a85f50f16)) (q (w 0x219c01788651c8e 0x2b2a03ac34904fe 0x2ab403a83ad0bc2 0xb442b85f50f2a) (w 0x219c3a18e4710aa 0xdfc017886504fe 0x4f43c5402d87ce 0xb442f88530bee)))) (q (q (q (w 0xbc43283e706fe 0xbe1f188f0805b 0x37ac284824911bd 0x2f545f18b511852) (w 0x1b944a187470656 0x26c43cb878b0f2a 0x78c56840758332 0x9fe2058546827b)) (q (w 0x68c196865b0f99 0x176446a4349831a 0x28042c688d70be2 0x664149832d0dbe) (w 0x39445d439f9196 0x1cf439c801081cb 0xf8e3238596876b 0xbbe30682b305dd))) (q (q (w 0x84091812701e5 0xab44098a351b1a 0x55c04a82e481e7 0x39cc4e843e782aa) (w 0xfa6483862b0822 0xfae3158eab0651 0xa2a1facb5f1671 0x130c14e43fb81f6)) (q (w 0x101e0978496853b 0x8aa15ac2b51681 0x57450f833b0aa6 0x15cc17085dd03be) (w 0x102e188802c83bf 0x7e221fcb750fd9 0x3fc145444d8da2 0x1814373445b821e))))) (q (q (q (q (w 0x11ee33388ba88df 0x3b7a246c6c30c2d 0x25dc6b4450d81da 0x9cc0fe450f838a) (w 0x9ce63f8d8483fb 0x210441f8b191079 0x14560f48ab28a27 0x145e66684590e25)) (q (w 0x16cc0f78c8b04d1 0x2ffc134451984ca 0x9942d981ef0a43 0xbec3048a2c8a8b) (w 0x361452e89068a8f 0x185479e84728aa7 0x9d414545b7894a 0xa2a13ac7db0732))) (q (q (w 0x17f601381550112 0x26fa2ffcc4f1041 0x42c14546098986 0xa2a318cce91aea) (w 0x3204540465b9a12 0x18c616a86308cbb 0xe41d283fd18c9 0x81c4e843a5858e)) (q (w 0x33606687fa840f 0x23321fec0ed1181 0x38c37746879b92 0x1a264a18dae81c7) (w 0x336234dc6051e95 0x1c72364cd2712ce 0xb2344c9410d12 0x18cc01d46e79806)))) (q (q (q (w 0x1bb600388e28077 0x21c2377c9491195 0x321c78146ff9292 0xa5444383dc8e07) (w 0x374c07085b68e33 0x16de0e5891113b6 0x1c1239cc44b0a49 0x1dc0d08b91065e)) (q (w 0x12bc302848c8343 0x1bf4689432f8b1a 0x82e31c820a8e0b 0x1ee23a1cceb1b5d) (w 0x27a4162476394e6 0x129440342c58396 0x3a8c3604773858a 0x159c1cc8a1e8d83))) (q (q (w 0x12342e686848ef3 0xcbe076832e891b 0xa4c342c19913bd 0xabc17b86e88f73) (w 0x1dc1d1815c8f83 0x174409a43a380c2 0x279c50f413593da 0x249c6e547e18ace)) (q (w 0x1fba3f2c58d1222 0x1ac3f648078322 0x2a409c8cd1156 0x3bd2005c4cb097e) (w 0x1a40dd48238322 0xd6c380875d0766 0x3b434488708377 0x72c09a4689954a))))))))) (q (q (q (q (q (q (q (q (w 0x18e4573413586b6 0x188e1498622904b 0x213e0fa829b0449 0x3844428cd7d1bcd) (w 0x249c5a448538396 0x277242ac58d1222 0x163423744dd89ba 0x7844a18e8e88df)) (q (w 0x181451c8a430f3a 0x21661718f2c90af 0x38414b80a70f95 0xc8c31e8f5519ae) (w 0x17742ed88bf0c1e 0x180c42c82ff1e5a 0xb242dc56910b2 0x216e42d885d8bbe))) (q (q (w 0x216c2ee85d91191 0x1956508865490b7 0x163421b8e210e85 0x77e04d81de90bf) (w 0x14ac42f88a912d6 0x22f42ec88c903fe 0x217e2b4886f1b2e 0x22fa430cc711679)) (q (w 0xb440f0886110be 0x1edc3d88acf14a2 0x22ec26d89070252 0x365c45e85d91192) (w 0x1fac2b4885b10de 0x398a094c02d055a 0x354470f874918f6 0x177c09442d18ad2)))) (q (q (q (w 0x1fac42c81a505a2 0x4a62ee885b10de 0x117c2ec843f0bf5 0x2dd409442d18252) (w 0x25ac2ed81de8e93 0x15a40ff88ab0bbe 0x17ec2578adf0646 0x17ec3a4845f0bb2)) (q (w 0xb44094845f0bb2 0x1fb46cb88ca83bf 0x17643a485fa85a3 0x77c168812908be) (w 0x252409441df8ad2 0x1f3242cc8cb0e93 0x3d5414b80e1014e 0xbfc3f682e319ae))) (q (q (w 0x29e01688590e92 0x1d260948a890059 0x29c3a485db1199 0x77c09486ff0bbe) (w 0x1d262ec86ec814f 0xbfc42b40a7814e 0xb4156856910e2 0x17642fd84af0bbe)) (q (w 0x17642fd8b7508be 0x29c0ef812908be 0x77e17e8eb2814f 0x1e74567891d128d) (w 0x117431748598f52 0x121424584d50226 0x216e2ec87fa88bb 0x3d5a42fc129095e))))) (q (q (q (q (w 0x29dc07380ef04be 0x2b3c5988329127a 0xd6c3db87af0dca 0x3d142d387e90c56) (w 0x7fc000853f0ab2 0x1b1c4938a6490c3 0x1fc443081e114ee 0x1bb417f86050bb6)) (q (w 0x217c2b480a70bb2 0x217e2ef802d0252 0x215a430c5d119ed 0xb417f82ad0ad2) (w 0x1fc242bc85f0bbe 0x215c42d485f8bb6 0x34a42aa892a90af 0x1edc1f5455593ce))) (q (q (w 0x247c56789270db6 0x15640f08a770d8e 0x22c17f86050aaa 0xc8c0ff80bb0c7a) (w 0x180c2ec85db005a 0x215c17184210ad2 0xfae05385690bbe 0x1fc43bc81510fd1)) (q (w 0x1fec094845f0bb6 0x1f8c41287ef0bb2 0x2ea094c0a707d6 0x1de668881518aaa) (w 0xfac4c685db0bbe 0x15a421081ff0bda 0x118c38d4857814e 0x1c6e2c688550946)))) (q (q (q (w 0x1d3442dc12d0911 0x69c52f8d5109aa 0x544302855903c2 0x17b44c685db10e6) (w 0x108470f83eb03fe 0x15a42ef802d055a 0x4a42ec88570dda 0x6140ab4151814e)) (q (w 0x20940d28e291aa2 0x4a470f885702a2 0x15a405383eb131a 0x2c6a053c5ed03fe) (w 0x71443d80610cb2 0x3bc3528ae102ba 0x1d840d280e101ce 0xab40e58a9d10a6))) (q (q (w 0xd6c2c685df005a 0x236446e8841115a 0xb842ed81f90002 0xbd44188e328253) (w 0x2b840ae8c9b00c2 0x214c3b080e10d4a 0x19620a8c1cb1bce 0x71443d812301de)) (q (w 0x2b8453b82cb1c22 0x72c1568001159e 0x1086097828a87d7 0x18e4418c35b02a1) (w 0x177c01682ad0366 0xbec1f4485785c2 0x143c30d84e70b26 0x430289070c2e)))))) (q (q (q (q (q (w 0x21963db87a9055a 0xb0416182fb1261 0x44c0918d8101c2 0x2b8453b82cb03ce) (w 0x239c432850f159e 0x143e30282ad0002 0x22cc4cb83eb0f51 0xb42ed850f10ae)) (q (w 0x3a64399450f8bbe 0x13546a58da30016 0x222c28788430ea2 0x176c05381f90252) (w 0x17042d686548017 0x2c7c493871f1ba2 0x241c2c687af0f66 0x181400088471086))) (q (q (w 0xb45238b348253 0x193a287c6050bbe 0xb2c0e483cf0246 0x2b3c35282110b5a) (w 0x1edc03b896303ce 0x241c3e88b9f163e 0x143c47388af0b06 0x109415686050252)) (q (w 0x385c01684d509de 0x431c85df1a96 0x1f3a094c5db03f2 0x5745398185011a) (w 0xab442980e11b1e 0x22b453a835b0b1a 0x69409488d91082 0x2c25284b30956)))) (q (q (q (w 0x29c17081f90bb6 0x814424400b8646 0x196458d8a8d00d2 0x1a9457081c510f6) (w 0x14ec07380ef0ec2 0xab4000858d10a6 0x1fc4094c1cb06b6 0x11342ed802d0fd2)) (q (w 0x1fd43ef87ef0bbe 0x232a005c0a70016 0x39e20c2c00b16ea 0x4f45f381c510f6) (w 0x214c3b08acf15c2 0xab42c68001153a 0x21644cb413d8396 0x39c2338d810226))) (q (q (w 0x4f4572853f01c2 0x6cc41888ab1166 0x18e42ef802d055a 0xe42287c52b0416) (w 0x352c26a84790db2 0x14fc23584a50956 0x1cac3bb84551166 0xd8428787871ba6)) (q (w 0x20c445588b3027a 0xb4156820b0b1a 0xe460d986390bbe 0xe461c88b75107d) (w 0x1fd43ef81290fd1 0x82c2ef802d0722 0x61605381850016 0x2c0c282e1087d))))) (q (q (q (q (w 0x176c5ba88cc830b 0x3cb2005c1850016 0x177445e41859b2e 0xd120c2c1850417) (w 0xe463cd82f50a82 0x1aac272812518ed 0x1e6c2d7830305f6 0xd7c46180010722)) (q (w 0x20f40d9815106b2 0x22a42ef802d055a 0xd7e31c82e10bba 0xaac14784cb0f89) (w 0x123c190826d18a2 0xbec4e8833f068a 0x16bc2d682f50606 0x22ec44583910f36))) (q (q (w 0xab40a8835906be 0x22fc45485df005a 0x6cc2ee88c3107a 0xc2b0800105c2) (w 0x29c79686390ace 0x2e00581850416 0x1d220a8c6ef1179 0x11141b9400b8016)) (q (w 0x29c7a187de830b 0x39dc738890684db 0x10243d780010866 0x1ddc311858d14ce) (w 0x1fc4136830105f2 0x1f8c3fd87f50bb6 0x9b605387df0016 0x13544108b2d0a39)))) (q (q (q (w 0x6343f487dd120e 0x299c212832d04da 0xa4c36e87770f5e 0x1fc405387df0b1a) (w 0x1fec3f785dd0bb6 0x1272136c00b0fc6 0xa4c0008a190b5e 0x176c3f8826d124e)) (q (w 0x1f7c3f187f50ff6 0x2c2ee87eb014e 0xb2c15a82ce84db 0x16b478d428f8002) (w 0x30a42e5860b0b5e 0x250c000862d0c5e 0xaae36e89110db6 0x287a136c5d904d9))) (q (q (w 0x1aac09284e50902 0xc0c48e836306c2 0x14ac3cd8b35027a 0x159c22a86050002) (w 0x4f62ed8874824b 0x21e42ef802d024a 0x4964378871106a 0xad62c6835b06e9)) (q (w 0x80219fc5db11b1 0x79c73c4201855a 0xbf454686a11c22 0xa4c00082ad05ee) (w 0xd7e1308df0868b 0x55a1b0c4210911 0x1ea40c68acf042e 0x18142c68b611552))))))) (q (q (q (q (q (q (w 0xdce17f8f5501c2 0x29dc2d681e71ac9 0x247c4f489070c56 0x1ea43db80cf0723) (w 0x8046ec86db0dba 0x239c4218293102a 0xab417f8f5506e6 0x42ed85df005a)) (q (w 0x9b42ec86ed0c0a 0x15fc1c84373814e 0x1b743d487b7019e 0x8046ec86c90db6) (w 0x18140008293102a 0xe4617f8f55055a 0xbfc53285db1085 0x102637682db005a))) (q (q (w 0x29dc15f8e731ef5 0x2b3c5708943127a 0xe4420487a90f3a 0xb415682ff1eaa) (w 0x14fc302837305b6 0x9b42ec86ed0002 0x2cd4437426d814e 0x16343d789430b6e)) (q (w 0x30c409243738f36 0x21bc094886d0ace 0x20d43cd82fb10f2 0x18ac73985a70bba) (w 0x29c136883506e6 0x2c136813d0016 0x163409b41258c0a 0x2172094c60506b6)))) (q (q (q (w 0x176443f4125824a 0x2c1368125026f 0x21d41b989248017 0x20d42ef802d0bb6) (w 0x2c09b8605014e 0x418188e8824b 0x4f642d8360826f 0x9b65c882030df9)) (q (w 0xd864578c33117d 0x2b8470880e11b1d 0xab456782cb0226 0x1e6c17a833c86e7) (w 0xc41b9802c867b 0x129425785dd107a 0x24943db85db014e 0x2c27187510016))) (q (q (w 0xd8622f836086e7 0xdcc1b085dd117d 0x176c05381f90016 0x35d45bc865a86c3) (w 0x69451281030622 0x5740408b9a8623 0xe8c0d2812d155e 0x4d452080e11b1e)) (q (w 0x72c45c85dd1192 0xb417085db11da 0x21342f685d901f2 0x29c2ec81f906c2) (w 0x176418d40818016 0xd8609280810637 0x1eb420881bb0f49 0xd6c18e8ec50efa))))) (q (q (q (q (w 0x6ee21b84af0b1a 0x2044558b751461 0x20f419e88be863b 0x20fc19e88cc86e7) (w 0x9e41bf83730e5a 0xb43f08a1f04e2 0x159c2ee85df1a22 0x20400580a7063a)) (q (w 0x2332138c2e10bb6 0x2dd441f88d10376 0x176c040800b014e 0x16dc541427184e2) (w 0x22ea13cc02d0f36 0x204333831d8bba 0x206092836104e2 0x6ec3f585df04f1))) (q (q (w 0x1f7c00587f50b1a 0x1d8a092c0a70102 0x189458a858b0352 0xb409a80e10632) (w 0x14ac05387df0bca 0xd6c3f187fb0c6a 0x20409285dd0fd6 0x1a477489f684e3)) (q (w 0x1bf47078a1b0806 0x40e581350406 0x9e6252835b0fbe 0xcf621b87411c9d) (w 0xb5c19e831303f5 0x9c42528279005a 0x4943fd85dd0fd6 0x1f8c053800b0a7e)))) (q (q (q (w 0x1fc2092c0810cce 0x49442f41fb8bc2 0x3bc09b41258102 0x2dd43fd427181ce) (w 0x1fb213cc0810bb2 0x1fa4053827903f2 0x2047968081024a 0xdd47c387e48103)) (q (w 0x2e5a092c9270b1a 0x40c016427996fa 0xcf65378cd88627 0xca21b0c43709b9) (w 0x3424004437384be 0xb6c6ba810319f6 0x204373800a8013 0x178c45f43918bbe))) (q (q (w 0x10dc34243a39292 0x176447644098526 0x2322210c3910bb6 0x22e40708105026a) (w 0x138c1558a56887f 0x2a3c0f18d2a88f3 0x55408981990dd2 0x1a432687d90346)) (q (w 0x39c07781a100c2 0x23241ad8135155e 0x72c149843f0bba 0x23ec45c802d055a) (w 0x42f6884d01f2 0xe4405380810016 0x138c15540f98842 0x2a0d0c4210016)))))) (q (q (q (q (q (w 0xaae210808108f2 0x39c0778f37020d 0x72c09a86e9155e 0x24d2083c001055a) (w 0x10c579443f89a6 0x64502807b094a 0x554097812d0e66 0x20aa23cc1a300c2)) (q (w 0x11e452d8a6309c2 0xbdc69586b10cc2 0x66421b884705ea 0x11e40d0832a88f3) (w 0x20f40048199005a 0xa5c14981a31076 0xaac79a828d050a 0x29c040800b0002))) (q (q (w 0xd6c41e41a18842 0x2f4c28442ab9076 0xd6c1ac82870a16 0x2a143c199086e) (w 0x79c546435989c6 0x198c004807d005a 0xa8c5848b6f0346 0x1b7c34f80010a12)) (q (w 0xa4c19686e30e8e 0x26004802c80fb 0x84458481cb0346 0x1414253807d0a12) (w 0xa1c454836306b2 0x1a7c38f8747175a 0xcb436f86e10dc6 0xe4400580010332)))) (q (q (q (w 0x29c21082ab0526 0x41a03ec1a10102 0x178c03e410786b6 0x10d4104407d81f2) (w 0x2f3c2e585c90a6a 0x1c7c5a8862d1852 0x16bc2d689431222 0x1b6c36e86e10b02)) (q (w 0xa4c000832d13de 0x18b42e58ddc8343 0x250c3ae8b510686 0x384426a86b90d7e) (w 0xab40e587c10d42 0x40c080802d027a 0x2c03e80e10002 0x82604082930842))) (q (q (w 0x3dc08084070e65 0x1f603e80a70412 0x24fc45581351175 0xab470886b9123e) (w 0x1bc40708103005a 0x1084053807d020a 0x25241b088a88207 0x28ea104c0810016)) (q (w 0x70c1cf8aaf0692 0x13e401682db16da 0x204149800b0842 0x22ec149835b020e) (w 0x1bc410488ab11a2 0x108405380810016 0x178c081807d01f2 0x1ee43ef407d81f2))))) (q (q (q (q (w 0x20405387e9086e 0x17ea005c07d0016 0xe44053807d83f2 0x2e2ec85dd0016) (w 0x20f2040c1990341 0x9ec06340a796ea 0x232a07ccd290b6a 0x4412c41038cce)) (q (w 0x132c74c84bf020f 0x39607288cc8343 0x1ce2083c015020d 0x35ec08342098356) (w 0x9660d58209142a 0xeb20b9c58d02e5 0x1ddc37e84290db2 0x16602c848684f7))) (q (q (w 0xa1e33e811b1bd1 0x17542e68d9b0595 0x379c17a8b4c8547 0xd6c48882b50946) (w 0x5ce257817285b7 0x1d5a1a4c4af0251 0x397a08ec535023a 0x169c62b43598b5a)) (q (w 0xe46362886e86c3 0x41a1cfc97d029d 0x2102210c4c109a6 0x373c363447980d6) (w 0xa9432382cb08b2 0x133c4c944818002 0x25f438f8e0c893b 0x3c6414286dd0dc2)))) (q (q (q (w 0xa9432686ab1e06 0x248c17b8117023e 0x3b41568001146a 0x234c4e28e72899f) (w 0xd6c48684710b9a 0x182c219870a89bb 0x39cc7378dd1054a 0x1c0438f82c9127a)) (q (w 0x1c743918acf1286 0x74400084dd0e4e 0xab4076835b093a 0x25f422b890c89bb) (w 0x10cc21487af0e16 0x16bc26e8a170c5e 0x417b83250d56 0x12740e881cf099e))) (q (q (w 0x133e1ad82ad01da 0x37da26ec2f71469 0x28cc08b80e90396 0xab40008d8d146a) (w 0x13966d087b689c3 0x78459d825d1dd9 0x24841a8450f8a7e 0x236423c88ac8a83)) (q (w 0x46c2a08d8488f3 0x1a2458b88ba8a83 0x21742ec85fb0016 0x5460a88e210ac3) (w 0x160e42e82730015 0x15722dac2791949 0x5e7a88567002e 0x17747a88ca90836)))))))) (q (q (q (q (q (q (w 0x542311c5670bb6 0x115477041518ace 0x344446588bd0242 0x196e005885d055a) (w 0x22f409084550e61 0xc8c2b046619196 0x15862b3865b0b4e 0x374c4ed80e31bcd)) (q (w 0x2a2c39581e71222 0x163409082ad08fa 0x174408e40e38396 0x38e2c681cb01c6) (w 0x144c08ec2df0aa9 0x22fc2b0886f01c6 0xe5c1d382b71632 0x17ec33085670cb6))) (q (q (w 0x176c1bf83990bb2 0x472071c00b10ba 0x123208ec85d056e 0x21c42c6811d1bf2) (w 0x233407684af154a 0x196c33080e31176 0xdfc1cb83990bf6 0x2c42e85dd0c46)) (q (w 0x4762ed85670bb2 0x1354005855310b9 0x23321cbc399090a 0x1845884147828e) (w 0x262c6ca81e10226 0x4742ee81511e8a 0x1764376887f033e 0x7e4340447d8016)))) (q (q (q (w 0x1f223ec5d908fa 0x1de203ec5dd0bb2 0x11f403e848d85be 0x176442e82b70dda) (w 0x4741e885db0ace 0x217415b848c80fb 0x4741e885db0ace 0xe6427a848488fb)) (q (w 0xf541e885dd02a2 0x24f20a8c47d023a 0x38a23ec6051b36 0xf4446580170bba) (w 0x11720a8c151023a 0x11761cc8c310b4e 0x5462b3885d02a2 0x4741e880e3002d))) (q (q (w 0x17740fc88cb002f 0x37e419740e382a2 0x2c00b88bb119a 0x38c0a8885d0bb6) (w 0x16200bc5dd00fa 0x159c00b839909ea 0x54408e83d507a2 0x1c7ae886e802f)) (q (w 0x11f202cc5d9002e 0x1b6c69386051d56 0x293c363891f124e 0x1c42e800b0242) (w 0x3d5203ec5d9002e 0xbfc03e88bb01da 0x1c005885d00b2 0x1662ee85d9002e))))) (q (q (q (q (w 0x5c2ec8397000d 0x38e26a855280fb 0x20fa02cc07d00b1 0x247c45d88cd166a) (w 0x18142a98d8509d6 0x476223810680fb 0x1c005807d10b9 0x17742ed844d0bb2)) (q (w 0x5e00b8059104a 0x2c2ec86c51191 0xcf202cc5dd10ba 0x1afc570875d0f52) (w 0x16203ec2ff057e 0x385442740598b06 0x48611981f50536 0x9620a8c27310b9))) (q (q (w 0xf743e4895b0342 0x22bc0e58dd30d3a 0x20942ed883b158a 0x2c42e88ad0c72) (w 0x7d62ec86ed002e 0x7e6005854110b9 0x1efc212811b0cf1 0x132c1048525161a)) (q (w 0x30b2119c84306b6 0x28540fc82331116 0x11e431c800b035a 0x2c07681f5002e) (w 0x1cd438541f990ba 0x12ac363827b03a2 0x4a438d849d0966 0x1bb415680010b1a)))) (q (q (q (w 0x2c42e80ed0bb2 0x324a119c35b11ba 0x8cc46c429b854e 0x3b40fa81f9104a) (w 0x7d62ed800b10ba 0x109438c41f98416 0x82429287cb0417 0x285400581070342)) (q (w 0x209441e8639035a 0x2e742528a9e8467 0x13c44ad8dbf0a46 0x6b431c858d0466) (w 0x2174412883d0396 0x176c0fc85dd117e 0x7d62ec86ed03ea 0x1c6c0fcc6c71b09))) (q (q (w 0x21b443a886f1546 0xab40c88df48467 0x4ec692432f85fe 0x3d545d38aa90f52) (w 0xbfc19788bf0b1a 0x5c00586050466 0x7d442e85d90dda 0x8ce17f8f5483eb)) (q (w 0x1642ed85dd03e9 0x1f3408d83ec80b3 0xb7c090830b054e 0x3941ad883f0ad2) (w 0x18e440c82b7119a 0x177445d885d01da 0x5c02c88ab0016 0xcbc46b40178bb6)))))) (q (q (q (w 0x22ec005885d0bb2 0x177402c801710e2 0x18ac4d68952802f 0x54446b40e58c0a) (w 0x2c00b88cb0bb2 0x47c270400b80b2 0x39466a8d8d04ce 0x5e156819f05fe)) (q (w 0x16630c89771a79 0x3962d78ceb1ce5 0x8ba005c6670015 0x25145324121804a) (w 0x26c02d836c82a3 0x1b640e8828883eb 0x3abc6768c2107de 0x42c68b5b1a36))) (w 0x1ec43b389110b52 0x181450887b30e3e 0x8be68a87af124e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,163),(3,138555177050236),(4,75263565091622423982776372),(5,2040039),(7,14942245541958624911366),(8,119860593524871),(9,14021056788617746817097),(10,119860593524883),(11,37782695453665091498975257),(19,905311496300576901),(20,6913040425),(22,1474612),(23,8043748803320638677191),(24,8412706195644597207193),(27,10939588632),(29,1139547610023682263),(30,1657368647431487533),(34,53330676514869),(40,8560226109437932413073),(41,70126110248358183530209478),(42,68725987049537),(44,4612235516959581970452),(45,7416487435122894905480),(46,70126184008297484823855240),(49,8188125225),(50,10330361342607443001351),(51,139103657795686),(53,3726625148993387438105),(54,10330559509787341668357),(55,871594416375427377095636434969),(56,446468079496842751911339335604305127424006),(57,1711436586065436741),(58,113945723088179530551541825),(62,37782916814576383022219300),(64,454916894987132969),(66,564564738657337360201624461447),(69,1135044010395533352),(71,65893984345899656381866117),(83,954855488368599080),(85,2535556246633470734847223599267905),(86,11806461201007570853913),(89,62871743399174749788635270),(91,175926223011865),(92,1031448024021803156),(93,127558852657350),(96,14966267929),(98,15034212557),(102,138550612819992),(104,2150170652589545835751205056823317),(106,959372835851280534),(110,1441187618980470816),(113,122603935539225),(114,67077457707055),(121,37782031208728509599186968),(122,207993875794613580256837255172),(124,8818480529216095002764),(126,815235105438089240),(129,15034138720),(131,14631420108),(133,7933005276386017091719),(134,1139534415212847257),(136,175926222725137),(142,1013429776953229513),(144,2150158272584468679683760567369765),(146,15385543905566645854268),(148,563005484933226569),(153,2693440830086247030806),(154,3726625148993387438100),(155,309517048606306346713332465668),(158,122060220342404),(159,1711436585998581851),(160,8296198800007641838038299002945542),(161,68009641311114617072746632),(163,881482224638678256974085783588),(165,544994935452770372),(167,841831266642862133021270769670),(168,210564866154556),(178,8302025743298712567953),(179,16980295767),(180,9297807599672186118169),(181,117660630065216),(182,1657385140911349777),(183,56494400865979539472231711412655800324),(184,210015110176847),(185,4612140935321771122756),(186,338954637734754883025254722195810819956818),(187,123615100264526885496700934),(194,1013431976244928657),(195,170428396429334),(208,15101305038),(215,7416460413524660895889),(219,15089819494550180372486),(220,9445872500153832145056),(221,37782843027617682517729321),(222,8120606758),(223,14095024016102747807804),(224,513197319437215162792805538278832102416437),(226,11363757328498919055401),(230,115154243088435036375621705),(233,10773132750418941878276),(234,10773348923201055662084),(235,2069018730951779147328130038013958),(236,8449478083853298245780),(237,96718530158654020435312665),(238,1076486219453022409),(239,2251609936497299061378097418289205),(245,2150190453584585897409895756611588),(249,10847144907794660253702),(250,70125372288507846820364441),(252,27917721625),(253,139098422280216),(254,126456656355462),(256,1950094376806293545),(257,15385039471619370197028),(258,14647097636781151133702),(259,567611759361745007864439024749683822510126),(260,1153045214430601361),(261,7711225434112753082385),(265,68727597342765),(267,20804984885),(268,102762089250996398223433765),(269,130857454854279),(270,8121073758),(272,107606942186589563183054925),(273,70125113998062017867710609),(279,37782843036627081399697461),(280,1806001728584532012),(281,68723839246356),(282,21542969447),(284,10773132750418941878293),(285,107599010086621373790593045),(287,15237452008780970213426),(288,170981440938022),(289,210015110160455),(290,102266259734690),(293,202317522141229),(295,4237563558627462511168534017347116036721639446),(297,25636347995),(298,1035941177416278150),(299,139104127385772),(300,1153045214430683281),(301,262470492037476332790977060868),(304,1603336999258267693),(306,170427658133519),(308,15680227885003563122702),(309,138555176222804),(310,2048763558144870203021163397152785),(311,11806880083053258440752),(312,309517049491786097645614063637),(313,68725986730009),(314,69823399119555766512722052),(316,1044962121103253639),(317,1873556823916224580),(319,13208364209366475989071),(321,197369720045648),(323,238048629694472),(325,9798992004),(327,11437458731452430729220),(328,562985691508899862),(333,9445602263833815359633),(334,1013427027905249413),(335,25300811814),(336,4706083587042561680726951893991556),(337,7382654998),(338,1787965337627713540),(341,7822320299544079278120),(344,51177427936563469212387987540404125700),(346,15385147562958229413948),(354,126038634221539773659914281),(360,75264192524137296929931288),(365,126037305911864475387600969),(371,8120942617),(372,118205889585205),(374,8302025743298712887456),(375,229252201406490),(376,7121204411509360500869),(386,32038895677780574549164076),(390,76472860093845647872565441),(391,139100905914530),(392,968380035106250905),(393,10268876852),(394,1013411081496887317),(395,3468402264857574031380),(397,16711860348),(398,136903559659604),(399,7416419872882147139732),(400,1564845),(403,30527775292244086355132436),(407,562996687028002841),(409,66524815949849),(410,720660063086321797),(411,517249969381982002508503476739809894318124),(412,487302628465916385529830490323858858819628),(415,136904230862944),(417,25636380751),(418,6247715050468232280630762685243433),(419,3992312526388641356197300686168207772386607136),(420,563005485268770889),(423,216060880781411),(424,84627943648308485461057558),(425,66526963638297),(428,37783027531083367066320942),(431,3969679664935280474793129573946818689151483950),(432,25637543995),(434,544973491284549637),(435,3791296842547965798876687812898302277837701124),(437,1261048029516038151),(441,1441187618913378343),(442,15385147566807593812028),(443,1026937276964864197),(444,959378884239335556),(445,1026937276696404100),(446,210014841978902),(448,1567320846489067599),(450,56631157776457),(453,108210962383546307593183300),(455,574474001627504458328219648134),(456,7822284231711914369049),(457,12027736550504854511622),(463,1032474032692810695355735900166),(464,999917328669024391),(465,139103522553943),(466,7268863942938726760596),(474,123709488201863),(476,238050777505809),(477,1049465171444154505),(480,123615321566895229081010180),(485,1013422626838839429),(486,563016480049553468),(487,15053020595190753755202),(489,923326993851793540),(491,27716804678),(492,4612140932570844307476),(495,114861530230045052840542253),(496,1711436585125814331),(497,500913258204175573393513694477280084017156),(499,614076294566438645148876439697),(500,7748189990480908060372143360655404),(501,130870832136739127093010473),(503,1711436585125765173),(505,486445391383396400),(506,1720571877149884486),(507,11363649248705133297709),(509,959350843269759108),(510,8486457093106046279701),(511,567659611894114294978831787170373013356594),(515,127008022667399),(516,53331213426729),(517,12953559092),(519,16980295800),(521,7933005284632488460420),(522,129661352860747545828704270),(524,13134568224770857869357),(526,14430101654),(527,1612349146650976263),(528,16980353230),(529,37782916823603376103792713),(534,27039163081117694652061855594541856641097146712070),(535,8121016414),(543,76472601794367327139152012),(545,8043721778971679006760),(548,8539156908491013134474557767491606),(553,1008928926104912016),(557,14295408774),(558,1044962121573015605),(562,990909026278645893),(567,68726255501372),(571,15089914069593136472110),(573,14363033684),(575,262472608100405034161413668908),(576,8052366702230015921761946546782212),(586,67132261031769992436841700808414363654),(587,127008022642823),(588,123708816695429),(589,124826092304153396034289690),(591,15053034108739421585474),(593,15385147562958229413908),(604,1071983720276877513),(615,539027874386886703214384044977435288444953),(620,1585320401255964704),(622,2398342471100670410772),(626,25703129113),(633,15034212566),(635,14021128846212858519629),(643,3579091739247529689110),(646,3800484189479333339161),(647,574473997605470168984785838086),(650,563006584780136489),(651,312064763531410136841940544801784275201095846301212676),(652,15681344921750932439087),(656,128462463042703024688775182),(660,213861857525859),(668,1040457422434017446),(670,3726512548007251353608),(672,382846104058011673),(673,27716730963),(674,15681453008141989330991),(675,563016480049291317),(677,881501563282706316697627066372),(678,1531274456545263635),(680,119859250946199),(681,68725785403417),(694,1153058409174081720),(702,1819512526996881452),(707,1333091880732368901),(708,13023815693936053395461),(715,8032745358954830512807285652668457),(718,37480722248663321169739820),(721,130307430383788),(722,1139534415481462938),(725,196819494387759),(730,8560329696077854326952),(731,1032506372676074090985997901865),(747,588028202835370778104799794103038349844486),(764,8120967193),(765,138552828133500),(766,7416311777694326096018),(767,8301958181604566212729),(771,63477857611401850640126139857625432122),(772,1013427027905683604),(776,1531274456545533971),(782,1711436585126035516),(783,309517654471344368206515503124),(784,126035128835760413234176053),(787,68623646877479010144931293207361273860),(792,7933005281335228760217),(799,76473708738658527365038268),(800,1751936540138848260),(801,93698540142612949106049062),(802,1769950938648330244),(803,1787965337157812228),(804,4612100396326377136148),(805,1751958533056086060),(806,1823994134176776196),(807,1842008532686258180),(808,102762421292389724458352660),(809,15385147558010427047996),(810,517249969381982002508687944186045084901422),(811,2150170654704944627616125928456236),(812,262463237744544753136515039236),(814,479174070493839378320782106385083955093524),(818,7674750867053080682629),(819,87),(820,3481873),(821,3514641),(822,1387154318989631524),(823,3252501),(824,13209264929291949719559),(827,14020912673430744506413),(829,3514649),(830,3547417),(831,3189150858733708117910822758813858586238697476),(833,3350811),(835,125358687854692),(837,3547423),(839,3252517),(842,3252519),(844,3350823),(845,563009331411722265),(850,3547433),(851,1769972931565568044),(852,124826092151012864009969687),(853,1783483730447679532),(854,14352044320389790793794),(855,1819512527466643500),(856,1842030525603495980),(857,14499618272979467206722),(859,1153058409174016169),(861,8120942630),(862,139104060448961),(864,11400542751698107121737),(865,14056905428455328612372),(866,53332018634777),(871,29319845686869884097708052),(872,1121520015763841193),(873,14942340130748496445506),(874,37480611406061045989883948),(875,3350845),(876,202317387915335),(882,3547457),(885,37782953658532082641051652),(886,138555176222816),(890,4259929635547814936418852426430562624873234498),(891,3318087),(895,117660629770304),(896,3481929),(897,6490633545776819385620021253677088),(898,1873537581724147729),(899,1603350193733673028),(900,218259904036963),(901,14610298737421724516418),(902,224307217989731),(903,1878069770868924493),(904,8121016417),(905,1878068121400131634),(906,3318109),(907,1008885487811174433),(909,126035128835753815359127605),(911,3481969),(912,12101519022649973981192),(914,235851754471449),(916,8188272734),(919,136353804877944),(921,756685010740740136),(926,123709756727431),(929,4612181473766536831056),(931,3514721),(932,16711123040),(934,864771401797632064),(935,1134987379439861884),(936,68726255501404),(937,14906689644895398215724),(938,66526963638304),(940,15385071001765033975876),(941,3449189),(942,3481957),(943,616562148762744662543483854949),(947,3449191),(948,3481959),(951,7464233776522707283905759834374210),(952,1657385142790660173),(953,126038375570805974517588009),(957,4058720595962860273696),(959,11363505130768278126597),(961,1860053722890649650),(962,25636356143),(964,15385039458423552778281),(967,114861087508175736120287285),(968,1153045214429700129),(972,1117012568181407864),(973,563005482785480745),(975,563016480653344828),(976,20804460594),(981,3137877),(989,307041169819187842249151553602),(990,1612356293946564646),(993,99139001406682379873419305),(995,70126110207819738898407560),(1002,6287809440369762416709180925820934),(1005,1040449724912705683),(1011,544968543817842708),(1019,8120885301),(1022,8117526769116613181588),(1024,197370525311070),(1025,4259959623264092221231461029753563924587298860),(1026,1035946125218201747),(1027,1008889885857685537),(1028,14094325903190494806141),(1029,13577299087540454170665),(1030,66524480446484),(1031,60479649620016),(1032,1878069770868981796),(1033,564565342824865011926733070377),(1034,1441220604597805097),(1035,68727597793372),(1037,9150490359409638965264),(1038,1711436584656011315),(1039,544991083806138388),(1040,1013431975708008608),(1041,3468280652822080593940),(1043,4612149944718371233828),(1044,56631358922800),(1045,123314344747336099095494722),(1046,886463599641378489965073776712),(1047,13134545706772720951337),(1049,127008023060503),(1052,66524816048160),(1060,1783483730447704105),(1064,1391681011112771620),(1066,1878069770868981828),(1070,2039860),(1071,136899399024664),(1072,37782658519636851053568053),(1073,119688268305299409180672066),(1085,1387177408666705956),(1089,1711436585126076507),(1093,127008694264015),(1097,851249055828189225),(1099,20804157465),(1100,68009936535594184767242373),(1101,1387137825039876101),(1102,16040706191),(1103,6493974569610130817105),(1105,1116972980930379896),(1114,4464598510128979419209),(1122,7121289988698641997972),(1144,8043748802220925706402),(1148,123709756727446),(1152,2150158270771006118241827769663529),(1153,207266330976309),(1155,25636610142),(1158,12544240880419607224340),(1159,25636356179),(1160,3416421),(1161,4058770140507771895876),(1162,59152694578462176571797440854535544873),(1164,2150175605558518084890695901233196),(1165,1387155418501259289),(1167,3383607),(1169,382835107532316694),(1170,25636610145),(1171,3416445),(1172,37783433305411993916112928),(1174,37783433354953239219109920),(1175,37783433323428041827393568),(1177,25636585575),(1178,8117549265121833009292),(1179,210027525423126),(1180,63476924608178565469458703892888043526),(1181,1697916440059617321),(1182,20804182038),(1183,20804460597),(1185,3383679),(1186,3137917),(1188,712789),(1189,1013428127551529110),(1190,2535576055185145854442073225543724),(1191,4612235518062315143248),(1192,833250051756654632),(1194,12147720312),(1195,1157562001754161216),(1196,8302030245798761267240),(1200,14647043593583743614985),(1202,123709353918617),(1203,3121473),(1204,3137889),(1205,9445854489600122683432),(1207,549495785898246169),(1209,833250051756556328),(1210,549490835948273696),(1212,1153058407294894249),(1213,1860055372158091323),(1214,3416405),(1215,29319919527918515348176916),(1217,53332488495121),(1218,56494705102122083274512523221138948116),(1219,107598198429891477224464425),(1221,127008023060630),(1222,833231906056503320),(1226,841887784256970507512711421961),(1227,208915598712924),(1228,29319845709414273399390228),(1229,1612398075388420194),(1230,833265441161150488),(1232,66524010545172),(1233,123160269398222),(1234,1711436586065338413),(1235,25636610158),(1236,250084442072927238925756735520),(1237,999917328266346631),(1238,3137857),(1240,66524815949856),(1241,16979525732),(1242,549499632041197600),(1243,2629943),(1244,292761466791313440),(1245,13208868674098198011987),(1246,66524010323973),(1248,8744783632612264771732),(1249,169328347742228),(1253,238071984275478),(1254,139104864895060),(1255,16979525716),(1256,262470492037476332793191841836),(1257,136902620020788),(1258,109959216431156),(1259,3791295481418416997865935587144255596971597861),(1264,563003286044246048),(1265,25636429918),(1266,1044947826982305928),(1268,3416373),(1269,175926222856209),(1271,495447640419729440),(1272,563006585048891472),(1273,3514709),(1274,9297843613625530097688),(1276,7822144650911939199040),(1277,7895931627206777421888),(1278,88520954478656),(1279,118210788794515),(1280,3449209),(1281,32039670540121858879045636),(1282,990895282383364229),(1284,3383655),(1285,24093106279),(1286,25636356187),(1288,1711436586065240109),(1289,1531270607113969684),(1290,1153045214363574432),(1291,60479448416304),(1293,1477234008990973960),(1294,999920077381402771),(1296,563006582632611872),(1297,77378373727299019823964261),(1299,68726389481525),(1300,1040445326731427912),(1301,292766964483670048),(1302,563017031751532604),(1303,1391681012522254396),(1307,7416311777694326096017),(1308,208915598639164),(1312,9298185943824139460677),(1316,25569501287),(1317,828750302635163781),(1321,83021517217877),(1322,4501469476429635403846),(1323,175928370536496),(1324,3449161),(1330,208915598712892),(1332,37783433305410893599178784),(1333,169328817643556),(1334,56494725391956002173115378825762603014),(1336,23623114769),(1339,20804182054),(1340,14094915809313087307812),(1341,10134429749),(1342,563003286044188704),(1343,68726255525980),(1345,27918311521),(1346,1724931989905834064),(1347,68725987049552),(1350,10920927384338698674214),(1351,292760366608547862),(1352,25637412989),(1354,208915598770268),(1355,1603340847749865477),(1356,549498535080108112),(1357,25636380731),(1358,13134568224770857803817),(1360,1711436586065633372),(1361,8412616123095850721344),(1363,1585320401322975264),(1365,175926223011881),(1366,3514697),(1372,14020088513050138288205),(1373,1585320401456857105),(1374,67077592113190),(1375,12544240884268099321929),(1380,12101392913613734617113),(1382,15385147574503101579341),(1383,3547447),(1385,1135026966690889852),(1390,1387155418031357977),(1392,3547445),(1397,1477234008990990404),(1400,12101564055897871294532),(1403,68727597793340),(1404,77379554359465328021135461),(1406,1319612968828518444),(1407,11363577184513824161817),(1408,46732801212441),(1409,3099161103420054618116),(1411,1711436585126027349),(1412,109960827248721),(1415,20804059161),(1417,9187383865151929393300),(1421,10920927384338228887560),(1422,554659404659050867546205044872),(1424,905324690909896837),(1425,117661972824128),(1426,549498535080108105),(1427,4612140932572992127049),(1428,84629419603996168148910088),(1429,562164749188522847492178768360566237495362),(1431,1441220604597805088),(1432,15384967400829514850324),(1434,124523971655819917963730985),(1437,262474118076930293647676858374),(1439,3121509),(1442,123709756727494),(1443,37480611392548597437677612),(1445,67077121941551),(1447,33551491928950896100589612),(1448,25636380763),(1449,563006585048530982),(1450,115464517386801925805645892),(1451,812187196989031197201966637124),(1452,4058770141607484588068),(1453,196819494412358),(1459,1585320401323024457),(1460,828750302635278469),(1461,117107921231941),(1462,1139511872942538905),(1463,15053020599039849799746),(1464,68727597662268),(1465,614079015092344711674588217492),(1466,8389320789),(1467,8389599326),(1469,126458065182804),(1472,1657385141381111849),(1473,563006584579031088),(1474,4612235516961729675312),(1476,238051180060713),(1477,1013430327111630998),(1478,118210788794503),(1484,684626311486185496),(1489,1603350193599430724),(1490,1135032455792238659),(1493,210027525423129),(1495,563006585048571945),(1496,13209201878897367883817),(1497,828750302635261975),(1498,1531274456948449300),(1499,210014908588079),(1501,1711436584656314453),(1503,53332421550112),(1505,20803952659),(1507,544961945942654984),(1509,1531277205727518788),(1510,3579091739247865233428),(1511,32946955232168386186657838),(1512,8302034753246813429905),(1514,25636487265),(1517,9150544409203177455736),(1519,307041169819187842248950251586),(1520,11363649242107861958661),(1521,210013029539887),(1522,99135643833552435346219033),(1524,1585320400853245984),(1526,24696938576),(1528,8389599335),(1529,27716730902),(1530,23690199062),(1532,66526963695648),(1533,8302025743298712903840),(1534,1711436584052031547),(1536,13134568224769045602309),(1537,68725986828341),(1538,127008492937417),(1542,30528992813381748808515604),(1543,170428396429350),(1544,1612345298225864751),(1547,6896281739058667973788143892611076),(1548,13208332681420103868489),(1550,544953148775759880),(1552,1603340847884836932),(1553,495449291633532976),(1554,1603336998922854436),(1555,25636462686),(1556,25636356155),(1558,981897982156013608),(1559,544953148775776276),(1560,1071984270166909129),(1562,14094897806459651350560),(1566,107599010086635118155767844),(1567,10330505466592283009044),(1568,1441220604597854240),(1572,207262304305184),(1573,8389599329),(1574,18135842874288826065534996),(1575,14966300793),(1577,118207567093831),(1578,8120705041),(1579,25636487227),(1580,2941049),(1581,7231862348606625349765),(1583,14905446628855839596585),(1584,981902380337037398),(1585,56631627595814),(1587,1531274456948449348),(1588,2398346963153747886100),(1590,495452590638350377),(1591,21542715414),(1598,8560329699926614810760),(1602,24092491798),(1603,14942340134597927993410),(1604,14610298741271156064322),(1605,1612459097813557295),(1606,56631157473327),(1610,233653603532848),(1613,11363649245956354228265),(1616,1040453574143320214),(1617,70126110207819738898301060),(1619,1044949476249747589),(1621,544988887400448032),(1622,29319919527918515347783700),(1623,170439202234421),(1624,7674750867053080666247),(1625,1013431976714641553),(1626,23958888551),(1627,4501501003276764282912),(1628,8117490733720645304465),(1630,106397573627092320303743008),(1631,108210667235642776568061984),(1636,170431214927919),(1639,1612345298024800335),(1640,495449291633590304),(1641,1585320400517718048),(1644,14020088513050138124341),(1645,170427859460137),(1646,9445746393866841956512),(1647,563009333962178640),(1648,60479716868155),(1649,60479649742880),(1650,7416419867933875011729),(1651,56631359045664),(1653,210563859578960),(1654,549498535080083536),(1656,1035949974515990728),(1657,4612231013362706186300),(1659,37782658546663396620116021),(1662,828750302635237509),(1663,1657384043010334737),(1665,25636429921),(1666,463924094107779104),(1668,828750302635262087),(1671,756688860038086696),(1673,1477220814515544081),(1674,210015110357086),(1675,123709488226505),(1677,1603340847884836900),(1678,56631358988353),(1679,8389599342),(1680,1531276106215890964),(1681,71946493676246669232047892989447651334),(1682,29058572310),(1685,14905446628856040955950),(1686,7674768869354546274440),(1687,8120606745),(1690,66527366127657),(1691,8255381526),(1692,8120606742),(1694,169328817643540),(1695,999917324977979526),(1697,563005483121025065),(1698,4612181467719021535264),(1699,7859069662060277170216),(1700,1121520017173348545),(1703,981897982155882520),(1704,828755250907390085),(1709,120960574890117),(1714,34714098371530974360876913147404806476809793323014),(1715,8264952076524132671509),(1717,1585320401457192977),(1719,20804984882),(1721,7121298999747529801873),(1723,8117414157133347471493),(1724,175926222856217),(1725,9445746393866841620625),(1729,436900847075991577),(1730,20804182041),(1732,1603338098971279396),(1734,292766964483620886),(1737,170431214952489),(1739,1121523865665151129),(1742,1878068121400131637),(1743,175926222913561),(1744,29058572313),(1745,14899929223),(1746,210021687181415),(1751,1720443784515035223),(1752,1585320401456799761),(1753,15385134050510482612274),(1754,15906668685),(1755,68726389776454),(1756,1387164214594281513),(1757,2941237),(1759,1153045214430617760),(1761,8301904129062719357064),(1762,1657384041668223024),(1763,20871880807),(1764,991319),(1766,12544240888116389945364),(1768,202315508604967),(1769,15385071001762416369684),(1770,175926223011885),(1772,292766964685078550),(1773,8191322730618124664967),(1775,1040455223679312073),(1776,563006582632710192),(1779,1603350193599184932),(1781,1585320401457225760),(1783,28991873121),(1785,1116976830227726456),(1786,25692072013785570260287513),(1787,252559716987521837668862312452),(1789,9187383869000824160409),(1790,14610744602581732540482),(1792,2150158272886700134584118252052486),(1794,1657385142522028080),(1796,6789163015433339715719),(1800,11363649242107862130708),(1801,1387164214124421140),(1803,9445746396615688069273),(1804,262472305979671137239970709570),(1806,207266130001999),(1809,990909029500002437),(1810,8117526773515532419205),(1811,13134536681430517702697),(1812,1008890439170834528),(1814,130857454854183),(1815,262463237744553761984097738756),(1817,10920927384338698674184),(1818,1612380483202375781),(1819,66524815941664),(1820,828750302635278483),(1821,828750302635253896),(1822,1720442134777831503),(1824,25636610151),(1825,27716984935),(1826,68726389776432),(1829,126034243319974085320417305),(1833,2150098845719447346883892655210500),(1834,210014909087841),(1836,210015110357089),(1837,175930249584685),(1838,13134536697925339521029),(1839,37782953658532082238308398),(1840,163284389371945),(1842,107599010086635119296413717),(1843,9445872500154973159584),(1844,15089819494548301324294),(1845,37480611550193828399530053),(1846,56631359103049),(1847,1477232909882040388),(1849,25636585519),(1850,12101482989454908489736),(1851,202317387800623),(1854,762659319474357767117593583620),(1858,1824030971037630470),(1859,1117016417478754424),(1860,9150598490336890331256),(1862,1603336997244870692),(1864,1720577375983206447),(1865,1657385143259996197),(1871,210014908571687),(1872,7464179298092780476264407829102596),(1876,2072663),(1878,74961702832839809687953528),(1879,549499634591768623),(1881,33551602609415338357899308),(1882,2535563671855448907461402672087084),(1883,102762421355449467036540948),(1884,563003285574426644),(1885,1585320401322582033),(1887,46733606690841),(1888,1153058407294771353),(1889,17614319690372888063741565640496234533),(1892,77380439762640221418094616),(1893,32522202726094008448461711847363246010570252075074),(1894,175926222782481),(1895,175928370536465),(1896,6247705145133200958469876819853316),(1898,37480611406061045989883941),(1900,54503702581409386520854173716939063300),(1902,486445391383273513),(1905,557140121178904981742852243600),(1907,274854728576339464525260996652),(1909,56631627259945),(1910,127558852395174),(1913,960734561463297069618152284164),(1914,3468280652822080651284),(1915,238048294379556),(1916,56631358922793),(1917,56631157497897),(1919,2150098845719558045365482201071620),(1920,1153045214430175327),(1921,14906410421716555046944),(1923,122608030015634),(1924,3468280652822080782356),(1925,292766964685078548),(1926,8302034753246343667857),(1927,10330505479785952739345),(1928,1116976278525190177),(1929,304565289076457720656460890156),(1932,122105418914195276265070624),(1934,1720571877619720230),(1935,1842030526073356337),(1936,17614096554156082120668583234478899241),(1940,1387141674538803220),(1941,35737685041172),(1943,15385471822129722204201),(1946,92368640942129),(1949,1603389776487833701),(1955,202317320953929),(1956,209461327659033),(1958,68727597809758),(1959,10330559516384881221654),(1961,2535563671855190409825249164050436),(1962,562985691576180756),(1964,119997324875342711259078660),(1968,13134568225872584286281),(1969,1139534414541824193),(1973,60480052174889),(1974,14430027871)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2689477 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27f402d85110789 0x26343f18ec90136 0x15cc27c81ff0bda 0x1edc5678d850da2) (w 0x1b4400588771a2a 0x135411784d5000e 0x21e40058877000e 0x1872144c85d0da2)) (q (w 0x249c1ba82c108ce 0xbfc237430b93d2 0x69c28881f4867b 0x7d62b982e31d82) (w 0x38407680b91181 0x289c7aa88e50fe6 0x217417f833d03ea 0x1c26a800b0512))) (q (q (w 0x17b451389d48173 0x1c05c800b1162 0x288c35b88ae83eb 0x21b431c82df035a) (w 0x2e400588b103ea 0x265a05cc5d9000e 0xdfc6db41f59492 0x2c45888ab090a)) (q (w 0x2e44a485d9000e 0x176c45740b99152 0xb205cc5dd0172 0x2c3f985df144e) (w 0x1f1a144c5d9000e 0x69c02d8b130bb6 0xb8c19ec09b0ae6 0xa2605c85dd0512)))) (q (q (q (w 0x26342ee833d0171 0x7fc2f682890fc6 0xc2a144c0b90da2 0xc2e2c68927103a) (w 0xbfc11ac235016d 0x1c1978288867b 0x371c6c2432f8bb2 0xdd6005887706db)) (q (w 0x1b441cbc5d9000e 0x217414480b9065e 0x1b44513886e865f 0x1764003800b1182) (w 0x2e419785df005a 0xe444c6432f8bba 0x177c01681ff0bda 0xbec22b89d08723))) (q (q (w 0x32b42d885b30b36 0x3514496892f1252 0x21a443c80ed0326 0x21bc257860510ee) (w 0x38ec01a874c87a3 0x29f40c6810b1626 0xf443f1809b00ba 0xb400585730722)) (q (w 0x21cc43786ff0bbe 0xcbc43f85db10ea 0x1e7421a8b2a806b 0x16a42c68aa1129e) (w 0x21ca1c8c6050a4e 0xd601a832f09c6 0x36c21e8c2ad1909 0xd21eec2a51912))))) (q (q (q (q (w 0x3db446540358bb2 0x23744ab8949045e 0xcbc5ad837f0d8a 0xfb601a82df12f2) (w 0x265c6ce84611841 0x244429386050b1a 0x1dc41ee444d924e 0x1bb447d83d10fb2)) (q (w 0xb0c0e18223089a 0x2b843a3877517c2 0x1db43b2876b1412 0x18d42b985a907da) (w 0x3b401a82df12f2 0x1f4a1e8c001055a 0xb0c75d81c30446 0x1ea43d38ae10e8e))) (q (q (w 0x23d430284af1542 0x2c15683d111b6 0x25e431a8573065e 0x88e076803505be) (w 0xf464938eb5132d 0x1bd2111c22310b9 0xe4425884fb0506 0x18142938d151c7a)) (q (w 0x304432a42838b1a 0x2d6c3b885c30db2 0x249c3b3871f1106 0xa0c3d787b10f66) (w 0x230c44285df005a 0x2c460832f117a 0x4821c8c58d0c0a 0x249c6108d1b1106)))) (q (q (q (w 0x1ebc21a842b1222 0x16341c88daf0e86 0x230c5bd88bd1192 0x2c11188851182) (w 0xb7c4bc8635065e 0x39644724121806a 0x236431a88ed0016 0x88e16f8979065e)) (q (w 0x12bc11187250f69 0x48446c88bf11da 0x25e431a85db065e 0x328a090c03505be) (w 0x1740c682f100b6 0x26c2b984e31a8a 0xb7c4bc863511da 0x3840ba405b8016))) (q (q (w 0x233422a84db1d72 0x23b4257809b00b6 0x16a416f89790c6a 0x16e3f8800b11ca) (w 0x29fa0bac5a90505 0xcec1784223895e 0x318c0f082a10456 0x33404d84e300ba)) (q (w 0x88c47a85fb0ff6 0x176c2b9800b00b6 0xd416f89790c6a 0x3cec1e3405b8242) (w 0x33b43d784251222 0x1762c686051a2a 0x8a413e81e116a5 0x88e04d85731bf6)))))) (q (q (q (q (q (w 0x9f45048e350455 0x70c68d8b590eae 0x16a42c6809b0446 0x236c4ab88d90fde) (w 0x172111c5730016 0x1fac04d839109b6 0x23045bd88bf1192 0x18d4090822300b6)) (q (w 0x176c01a82df12f2 0xd62b9832f0016 0x16a4646847f19a1 0x180c2ed857880b7) (w 0x64441a405d8016 0x82626582088243 0x147c22384ef1859 0x2172111ccdd0a4a))) (q (q (w 0x2f543db8acf127a 0x213431988410b52 0x8a6089800b108a 0xb212bc2570c49) (w 0x199c41f428385ae 0x163465a8c208543 0xbc62ec884c85af 0x88c02e85531319)) (q (w 0x17b419181ad0342 0x177c01682f10c72 0x1741db84848343 0x26344b581b30a46) (w 0x18e42f683230fbe 0xbc4005884506da 0x68219dc5df005a 0x68619d84d509e2)))) (q (q (q (w 0x20fc17885dd014d 0x2a1468a40a78342 0x29c0c988408343 0x2340cb87be8677) (w 0x29c420810102ba 0xc5c41f4391831a 0x44c14580e10216 0x25c0d78e3b02ba)) (q (w 0x210421b84ff1076 0x68204bc18d014e 0x65c3df809709c6 0xcec3ef898d0722) (w 0x2c42285ed0646 0x25e0538841095e 0x16a430284e3196d 0x2104257800b108a))) (q (q (w 0x20f204bc097014e 0x1c1a04bc0970bba 0x265a053c84306aa 0xd1a0bac175128a) (w 0x19cc33e8a090e96 0x74460641af8b52 0x13945ea431786c6 0x25c178433b8b52)) (q (w 0xe462e68cb685e3 0x20fa1dbc1811279 0x267401643c79b92 0xfb65bb884a87bb) (w 0xbc44258bf11089 0x174475b8afe889b 0x25f43cb8ae10ba6 0x14d2237c0ed0f1a))))) (q (q (q (q (w 0x212a23cc5911d26 0x181a23ec2f10e52 0x14c4317860d0c16 0x1e5c5708837057e) (w 0x173c3c589431222 0x212c2f8878d08fa 0x2f8c2e3447f85e2 0x211c23f86d50b5e)) (q (w 0x1c7c3c589430646 0x11f430685910f26 0x11f6178884b0be2 0x250c23e85b90c5d) (w 0xbc442585f10f16 0x11f435e884088fb 0x11f62c6858b109a 0xdfc42284e307e9))) (q (q (w 0x17dc3c589431412 0xf1a23fc2f11096 0x1236178884b0732 0x19f4423883700dd) (w 0x123441d87470f2e 0x212c2fb879508fe 0x138c03a406f85e2 0x17dc423883700eb)) (q (w 0x43e0878d4688ff 0xf02246c0750bed 0xb21e0cb6f087a 0x272c3c5449d8bd6) (w 0x17cc42544e18f2e 0xbc402a883489cb 0x15641e884d095e 0x15227fc2ff0c91)))) (q (q (q (w 0x65451040558bba 0xb540164513908a 0x1cc21983b285ab 0x14d6097898a8a63) (w 0xb2134c26504d1 0x179401642c7858e 0x15862f4802c8aab 0xb2169c2d30059)) (q (w 0xadc17242d985b2 0x159e4aa802c85cb 0xb20ecc1d90059 0xadc6b340318062) (w 0x3f607e802c8ad3 0xb22bccb6d0059 0xadc5b94583918a 0x173e318802c8b37))) (q (q (w 0xb2066c0cd0059 0xadc1f343a5874a 0xc46188802c856f 0x2f82016c2db0059) (w 0x2bfa16dc3631426 0x7c00e846d0baa 0x231c00588c0803f 0x48c0e4813686c7)) (q (w 0x24f453b8d3d1342 0x177e1898bb287cf 0x93c25285610061 0x47c03245e58646) (w 0x29e41108ec280cb 0x243c3c6891112fa 0x16bc2d6862d0b96 0x30a43c589430c5e))))))) (q (q (q (q (q (q (w 0x13542f0848f0d0e 0x23446df851f18c2 0x1e2c4a186371112 0x13342aa88bb0be6) (w 0x6b418c86370372 0x149c2d4882c8373 0x2c1c74886548443 0x249c302858d1c3a)) (q (w 0x1c7c3c589430f1a 0x102c0ec448f8f26 0xc7c455802d119a 0x6b40dc85fb0626) (w 0xb7445d85f30f1a 0x1ab47378d1483b3 0x1e0c34688ab0a52 0x75425584b3063e))) (q (q (w 0x384077846308ce 0x234469e8a6b145a 0x250c3cb8ae11112 0x17cc3ca8aad0f16) (w 0x84c30282ad03fe 0x222446881c0863f 0x7063028797159e 0xfa2205cd2107d1)) (q (w 0x2a542c9890709ce 0x222418f82fb0382 0x250c3c68927035a 0x84c30285f30f16) (w 0x6e42fd81d905ba 0x123a0e0c8d11176 0x222446881c10e1e 0x22ec2f9878d0bf6)))) (q (q (q (w 0x1fb20e0c1b903b2 0x17cc3cb81c11b42 0x1584233814683b3 0x9340f98041028a) (w 0x93c4e886930c32 0x390427386b31cbe 0x174c2ea82b3159a 0xb2c16782670822)) (q (w 0x2344191862b120e 0x1e5c33e8acf1112 0x250c3c689271222 0x7fc45d85f30f16) (w 0x76430281c10fda 0x1fb408d81b90bf6 0x118c1ff41478382 0x1e3415683eb07ce))) (q (q (w 0x18143cb8ae1159e 0x241c27684b30956 0x7062f9878b1286 0x1fb20ecc5611199) (w 0x14cc01885d3112e 0x119c0ec852b0b1a 0x1e344888797159e 0x5020ecc4a50be6)) (q (w 0x1965e1811b00ca 0x1fb42f282d50bbd 0x39040e081d900ca 0x1e5c33e8acf035a) (w 0x51c41f878d124e 0x241c27683cf0c0a 0x12cc2f9878b1286 0x17ec45d84ab1112))))) (q (q (q (q (w 0xec2032c8d10372 0x102a0a0c1710486 0x181453b82fb04e2 0xc120b8c90704a2) (w 0x70612888d10646 0x161c0678a030c4d 0xd9437541d98b5a 0x7642388d2114da)) (q (w 0x61c1758c0f03ce 0x16ec2d681710382 0x164c31589071ce6 0x19430d8a95132e) (w 0x17ec44488d10c0a 0x1e5c3528acf0372 0x250c3c6892712fa 0x20fc45d85f30f16))) (q (q (w 0x7244d04065828e 0x40462d414781de 0x6e648d828282e3 0xab41668cdb1c5d) (w 0x7662e885488383 0xb7c41f889b0505 0x70660781c08487 0x25f43b481d908d5)) (q (w 0x16a40e086c70d96 0x3b456e824d0486 0x129426888bb0372 0x7a4141888911a2) (w 0x2c46782df107e 0x3b742f088cc8373 0x20fc14186250b16 0x2c467863505be)))) (q (q (q (w 0x178c45d41c18632 0x6e60dc81c083b3 0x6e20e0c5ed081d 0xa0c53b86c713d2) (w 0x233c16f883f03d2 0xdb446b41b98016 0x2c46782830372 0x90e1b688ce8373)) (q (w 0xa6a127c1e91579 0x63c72587cd05ea 0x9c66c28b010d8e 0x18e446b81731195) (w 0xd6c41f82710c6a 0x4e42ed88cd1026 0x26e20b9c3a70372 0x2fa20f7c1ef050a))) (q (q (w 0x137c643882b0b12 0xbdc23b864d00b6 0x45c08f8f2b1a56 0x248c5df80ed1bea) (w 0x17d408d84e080b7 0xa6e2ec88d684e3 0x93e2d4824f107d 0x21742b7817305a1)) (q (w 0x23342b688ab049e 0x103c46b86051446 0x2c46784f9035a 0x5ce46a88bb0c72) (w 0x1fc2127c5e311ad 0x110408e42d18f3e 0x28547568524823b 0x22da175ccdd1d0e)))))) (q (q (q (q (q (w 0x199413a431f987e 0x73c41342758732 0x356c5ed43658606 0xf9e62c8b5a8763) (w 0xfae7128b450239 0x23cc2448a7b0939 0xffe6ef84ef0bba 0x12742f182e911e9)) (q (w 0x345c1ff81068817 0x177420588f287ff 0xefc027828a8817 0x262c1cc83eb01b2) (w 0x111c1b486090816 0x32c4245404f87fe 0x313c3a740d98736 0x18242f18d5b01fe))) (q (q (w 0xfae223836901b2 0x388c07d803707a5 0xfac69f40378272 0xda406c803701fe) (w 0xec40278609088e 0x111c1b480d90bba 0xbc24540378c12 0x345c1da813111f2)) (q (w 0x252c5c58010805f 0xed414540118736 0x13e07d8e23006e 0xdc02780ff005d) (w 0x28742778014805f 0x228c174849c802b 0x345c00a874f0bba 0xdbc01b83b50bc6)))) (q (q (q (w 0x56263802f08e6 0xbe43a8aa31745 0x12740058d2f10f9 0x13e0ee84b8806f) (w 0x30600580c110f9 0x3d4a06cc4e318c5 0x72c10140ff8b5a 0xda60bf82ca8263)) (q (w 0xec60f381270599 0xd6c4888c3d0405 0x32f426c8f20876b 0x1b7437e8741065a) (w 0x4bc0aa43d38332 0xb843f643eb8112 0x289c46741b98372 0x103c46b43ff8016))) (q (q (w 0xffe46a83ff0817 0x250c4998c571e25 0xa1414684290866 0x3d841f989130eae) (w 0xfce2d4852706b6 0xffe46a83ff10b9 0x5ca0a8c1511c81 0xffc43881b90bba)) (q (w 0x16a4120417391aa 0x12943c841b994ee 0xffe30280628483 0x21740b98c031195) (w 0x108a207c87111aa 0x102a211c58d095e 0x664682440b881e 0x12bc2118174881f))))) (q (q (q (q (w 0x111e2ed88d48847 0x111c46684230639 0x2c467888911a2 0xc7646a81731196) (w 0x108e281896917a9 0xa6a223c4e30b52 0x3daa14dc8d5063a 0x99c0de431d8b52)) (q (w 0x14a624688ca891f 0x23ca2a4c31302b9 0x5a43fd456d863a 0x15be33388d482d3) (w 0x177e27384ed1c31 0x249c4a1861b120e 0x18142f8878d0f16 0x13e422f8837108e))) (q (q (w 0x179c4218cf30b32 0x131c0d387fd05ea 0x25941aa8015020a 0x1f7a2f2c5e3109a) (w 0x43a173c5e505ce 0x43e17384d51b46 0x20d417a81b50ff9 0x344c3c781250f7e)) (q (w 0x12742f383551086 0x43c2f18473109a 0x1e34493891112b2 0x1f7c2fb8795155a) (w 0x43e00a883b0bca 0x131c23985e7014d 0x1e3448885e3109a 0x43c44588450bee)))) (q (q (q (w 0x3c3c0c287be814f 0x1e5c33e844d106a 0x20ec2f287df0bee 0x43c278888b002a) (w 0x2132053c0a701c2 0xf1c053810f8bc6 0x616021864e814f 0x43c0538c4b1081)) (q (w 0x29c2ee884a814f 0x265138008814f 0x6ac00482350fbd 0x5b441f884b0f7e) (w 0x16a441d83850bde 0x1ecc38f87b11402 0x249c51c84af1082 0x29c41e8d150f5e))) (q (q (w 0xc4c6728f348013 0x69c5138de112e6 0x21042f682350fbe 0x1ebc4938a39095e) (w 0x24053883d1a2a 0x2417f85608013 0x280441a85f11096 0x367a004cd150f62)) (q (w 0x1392087c1ab1e6a 0x1ec45008009012e 0x250c4f140099a2a 0x6d62f0884c812f) (w 0x123442540098012 0x274475a83cc846b 0x211400583ec85cf 0x29aa004c009070b)))))))) (q (q (q (q (q (q (q (w 0x240da4247848e 0x377c08e85b48013 0x21021e3c3990ac6 0xf1e00483c709c6) (w 0x1aca1e6c467075d 0x7cc349834f1b66 0xd3e16482cb008e 0x10441a782ad0ac1)) (q (w 0x4c3028d1f1ce6 0x242958837108e 0x25f43cb8acf0a7e 0x1e2c4a1878d124e) (w 0x20f41e3883b0bee 0x6d4005884b014e 0xf1e3798b56869f 0x9565a2873d04a9))) (q (q (w 0x176c4258d1f0369 0x6d61a788450b52 0xeb21a7c2850b8d 0x20e21f6c3570862) (w 0x13b41e740dd81ba 0x1bcc416444d89ce 0x315c31586a70b96 0x2edc12f87bc8b6b)) (q (w 0x8a611484888bcb 0x32cc3df82970a25 0x144e17888350016 0x240da84eb107d) (w 0x2c1ed82548013 0xb3c0f68304836b 0x24f20f6c11f030e 0x26ea12aca77008e)))) (q (q (q (w 0x13ae2d485cd1b4a 0x212c2f888550f19 0x2c841df860106aa 0x14c09687330126) (w 0x252c27883a119ba 0x213461688f10882 0x129426684cb097e 0x2442180a70ffe)) (q (w 0xf9c4214053834e 0x289c11443a18012 0xe84425897312a2 0x377c4228b4506fe) (w 0x2c841e58c2d09de 0x88c5fd812d0e66 0x8a668781a700a6 0x18cc4a88a271099))) (q (q (w 0xe8642285ed10ba 0xdfc1d083e71095 0x211400488430446 0x55c39987db0916) (w 0x69c6878229004e 0x262c2bb422980a6 0x2240858ca30c02 0x8a4002839b025e)) (q (w 0x29c0d380530446 0x2e3414540058012 0x20d43df8319140a 0x20dc423848d14e2) (w 0x1e543a387db0732 0x14e00288410bee 0x210c0298bbb1099 0x242fb878d124e))))) (q (q (q (q (w 0x29c41e80051082 0x137c21740539096 0x211c2d487710dea 0x149c1d38475106e) (w 0x250c50488451086 0x17dc3c9871f0f16 0x14420800900a6 0x176402a40539096)) (q (w 0x14e002884100a6 0x8a62fb83b90f2d 0x212c00588291089 0x20d43df82291e6a) (w 0x1442081a50346 0x23c04287328453 0x20a413e8f350886 0x1304269839513fe))) (q (q (w 0x2c02a88450842 0x144208009014e 0x211c11a822900a6 0x23e0028841106e) (w 0x2146878217146d 0x29c428187bf084a 0x1084269839509c6 0x249c3a38997109a)) (q (w 0x1e5c3c68795159e 0xbc42e7884b0be2 0x210c053808f106a 0x129400288410012) (w 0x1aca002c22900a6 0x197c28485c10822 0x2a5c253807f0782 0x30bc60e865d007e)))) (q (q (q (w 0x24444be87970cfa 0x2fa43c9871f0f1a 0xfe2fb87950e8e 0x1e545048747068d) (w 0xc22029c5a90f16 0x1b5c195847918ae 0x2dbc37287750f66 0x1db4504876901da)) (q (w 0x13641a3865d0a16 0x25f429381af0b52 0x11e44e8407f9222 0x315c26b84df0ee2) (w 0x250c4f1871f197e 0x1cfc3a286e51412 0x149c41b88470e96 0x2162d480091086))) (q (q (w 0x137c27d834f13a1 0x1e1448c8508811f 0x1ecc23c8c57011e 0x1fc50487690eea) (w 0x21426c8be9068e 0x20f441b88471222 0x244218527014e 0x1d941a3407f8b52)) (q (w 0x149c2d4807f0e82 0x2c02a88450c1e 0x20dc423847f1096 0xe9c23a80091086) (w 0x143ef80a7107a 0x14e293805280ab 0x138c178821d1095 0xfa03fc055106a)))))) (q (q (q (q (q (w 0x14242dc853308ce 0x1fc2718abb0a0a 0x244218837108e 0x1d1c3c68911074e) (w 0x29c41e85f70f2a 0xbc442580050fbe 0x3d6203fc055106a 0x14242dc803f01d6)) (q (w 0x174c3cb8acf1576 0x250c2e58c350e16 0x1d1c5f484d90f16 0x169c2af81e10f2a) (w 0x14c422807f00de 0x20d4178884b0bee 0xe9c00287df00aa 0x20f4004884308ea))) (q (q (w 0x138c4238837014e 0x250c03f85cb1caa 0xbc442585f70f16 0x1f7c0c98055106a) (w 0x265c426403f800a 0x2442184a5099a 0x377c08e880880a7 0x213468f85a9108a)) (q (w 0x250c02982230c6e 0x17cc3c6878b124e 0x210417881ad1096 0x2ac1c24055807e) (w 0x11d4004884309aa 0x21744d8884a80df 0x32cc3df8f350336 0x265c66c84b300de)))) (q (q (q (w 0x1f7c1d380a7107a 0x20d401f8841000a 0x24421858d00aa 0x1354289406f8c0a) (w 0x212c00588451a2a 0x1e8c4a18a010be6 0xfc420806f0f3a 0x2c272406f909a)) (q (w 0x7d43d188451402 0x213403784a500a6 0xfc42080091086 0x1b6c26a809680df) (w 0x88c08e810f0a36 0x2c319803b108a 0x15441a80050fbe 0xfc420806f099a))) (q (q (w 0x3cd40cd8c488077 0x1fe26a8cb30f7e 0x2d1c2d6860b13ad 0x18bc3168a79121e) (w 0x1e14090832b01ba 0x24444a1807f1852 0x1e343c586e512fa 0xec42585f30f2e)) (q (w 0x20d4037860f099a 0x1f7c01f884100aa 0x210c41b8847000a 0x16053883d0012) (w 0x243c5a382bd1219 0x48419580dd14f2 0x1e5c3728837108e 0xc8c3c6891112fa))))) (q (q (q (q (w 0x1e2c4a187851852 0x210c053883d0bee 0x183c002883b0012 0x39dc70e83d08077) (w 0x163430289a507c2 0x1e4c38f878d124e 0x74c010890c807f 0x14cc29d85d108de)) (q (w 0x1563c6891112fa 0xaac63384910075 0xfc426878d12fa 0x2442180050bee) (w 0x211c41b80a7107a 0x2f3c1428d9e80df 0x39dc57e805480ff 0x1c7c3cb86e500fe))) (q (q (w 0x1c8203fc5f70f26 0x26542ab808586fe 0x2ab43c6897d00aa 0x1acc1e340558f2a) (w 0x211402a858f0b72 0x183462b89330b4e 0x11d441b884700fe 0x1e54556878b1286)) (q (w 0x210c053883d0bee 0x10dc3dd40558012 0xa3445a85c900ff 0x17dc3c9871f0b22) (w 0x154737803a811f 0x15ec155806f011e 0x21343ca8aad0bda 0x1441d85f7007e)))) (q (q (q (w 0x29c41e80091086 0x18ba01dc847106e 0x250c15585ad1cde 0x17dc3ca8aad0f16) (w 0x29c00488431076 0x319c248862880ab 0x171c1428bcf0c16 0x2112037cc570b82)) (q (w 0x1bc2d385a90aae 0x20f441b83ad06fe 0x1be0048843014e 0x30a43c28a0d13a1) (w 0x1efc0298bd109aa 0x10dc219843b1082 0x211c02a806f084a 0x17b42bd82ab106e))) (q (q (w 0x250c3c6892712fa 0x1c7c3ca8aad0f16 0x20ec05385f70f26 0x1f7c0048843000a) (w 0x94c45a403b8076 0xfc01d8591011e 0x1e2c4a18837108e 0x20ec053883d0bee)) (q (w 0xee0048843000a 0x73c57b85551099 0xaac2c8853b049a 0x29c2fb878d1222) (w 0xb3201fc0091086 0x3c390804b0092 0x74c3ef8691132a 0x2442188370062))))))) (q (q (q (q (q (q (w 0x3e01080a7107a 0x286c41581850759 0x1f7c0868841086e 0x1c6c07680e7109a) (w 0x38744868021001e 0x174c2e585d1094a 0x211c29988b50a76 0x1e5c56782ab106e)) (q (w 0x2ab43c6891112fa 0x29c41e85f70f2a 0xfc00488431076 0x3e002803b106a) (w 0x137c644820502dd 0x211c296801d08fa 0x17dc3c6897d106e 0x210c2c780a7107a))) (q (q (w 0x2d54385403f8012 0x194429b82050b96 0x244441b8847007e 0x2f2c2c7878b1286) (w 0x286c021878d12fa 0x2ab41558437075a 0x2442185f70f2a 0xfe053883d1076)) (q (w 0x243401881d70fbd 0x172c2e884a516aa 0x20dc29b8d890406 0x2442182ab08ea) (w 0x250c3c6891112fa 0x17dc3ca8aad0f16 0x29c41e80051076 0x1f7c18985828063)))) (q (q (q (w 0x14b400e854b132a 0x10c01f80310386 0x210421b8a1b075a 0x163442683190d7a) (w 0xec41a800f0b16 0x24444be82ab106e 0x17dc3ca8aad0f1a 0x1441d80a7107a)) (q (w 0xb6a007c0091086 0x16341f9403181de 0x20dc42385d9109a 0x20ec42180a7107a) (w 0x14004800b108a 0x3c42582f1106a 0x261288418800b 0x3e4be82190405))) (q (q (w 0x192002c0050541 0x25240b9845f1292 0x11ea01fc47b0077 0x1fe201dc03b0bc6) (w 0x6b466e40438bb2 0x12631b8f63061a 0x14e024866700c9 0x12402981c10e5d)) (q (w 0x18dc0d68dbe8093 0x178c0244053898a 0x15616e80048093 0x14c01fc10d007d) (w 0x14cc0708dcc80df 0x1af418c858b1382 0x14ac1ad84cd035a 0x1e344be891103f6))))) (q (q (q (q (w 0x1fac02487e90bea 0xfc021805300de 0x1114733403f80a6 0x2c040c6818f0fae) (w 0x18dc39788c709e2 0x14e2ec803f00a6 0x2e441d850d1161 0xfa037c00b1152)) (q (w 0x1e6201fc0531a5e 0x2c04463405389de 0x25e2ec818d011f 0x17846da81430b45) (w 0x5141a080610642 0x19ec15386bd0632 0x63c00286cd0fae 0x46c04785411b0a))) (q (q (w 0x18dc45b88c701da 0x17642f180970092 0x38448640438086 0x14cc2e881ad1382) (w 0x167c047c7f106b6 0x18dc26486250b16 0x1fa43c6891112fa 0x178c2fa87eb0632)) (q (w 0x168404740978092 0x12f431282570b16 0x1fac18c8097020e 0x25f401f86370fd2) (w 0x178c2fa878d1222 0x17d43cb8da10092 0x43401d403f8086 0x21f201dc555007e)))) (q (q (q (w 0x199c205403f8bb2 0x4ec41c40438076 0x2f0c32684951a56 0x1264688001127a) (w 0xd541ad89651175 0x23440b781d8811f 0x6542df8ed8812f 0x191432f88390652)) (q (w 0xaf42f188bb01ce 0x36241c581d1012e 0x34bc3f6808f0296 0x7fc00085270ce2) (w 0x24444be8acf0dca 0x2ab43c58a090f1a 0xab42fa87970f2a 0x1a1c01d816b0aaa))) (q (q (w 0x12c39040978086 0xdcc6fb40418082 0x1c82053c0010082 0x26c41c9819500f6) (w 0x1cec12f865f0702 0x37dc322800f0df2 0x29dc02080a7036e 0x13e4000803101ce)) (q (w 0x25f456786e50c1e 0x23c3ca8aad0f1a 0x17d43cb8ae10fda 0x37da020c03b02d6) (w 0x1040ec407b84aa 0x4143fe404183fe 0x1d4a053c1a7099a 0x2f7c25b8e6f0e2a)))))) (q (q (q (q (q (w 0x174422b853307e2 0x29c45d890d08e2 0x10416082f505ee 0x13e400087ed011e) (w 0x24444be83a70c1e 0x2ab43c589430f1a 0x1e5c57083f70f2a 0x5ac2aa82ad0bea)) (q (w 0x234402186870076 0x12042674041812e 0x22ec076803106d6 0x19f4156860f09f2) (w 0x1e344be879715c2 0xec0b588d10bea 0x95402440318bc6 0x3a453b826f04be))) (q (q (w 0xab402080310fce 0x2b3c372803b02d6 0x1a1c2fa879715c2 0x2b3c3d085550086) (w 0xab402185f50f2e 0xa41b140318aaa 0x5cc4a485e30746 0x36e2020c031000a)) (q (w 0x2b843528005068a 0x3aa445d855511a2 0x5ac34385f50f2e 0x10e01d80410062) (w 0xa4c13782f5014d 0x37242f887970dca 0x140b583a70086 0x10e01d80410062)))) (q (q (q (w 0x17c403c82870f2d 0x10c002816b0fda 0x59c01880410076 0x1064008b5a8063) (w 0x10e09789ab116d 0x247c4a18e9f14ed 0x28244a18f1c8093 0x6c0c2408f8b52)) (q (w 0x190200dc3b3075a 0x232204bc117023e 0xe4465640a7920e 0x2e6675862a8157) (w 0x16a06ec0ed1899 0x16e0cf82ad03de 0x1a4074c04b075d 0x45e625829a821f))) (q (q (w 0x42bc81c314f1 0x1e2c4a1878d1222 0xb542b088cd0bde 0x138c08b88d70536) (w 0x232c24e8064822f 0x35208bc29b022e 0x8b400240d5825e 0x45c16a83108243)) (q (w 0x2c0ba88b0822f 0x4ee45b88b3115e 0x50e096812f1145 0xefa0a5c35b04d9) (w 0x59e24180c508a6 0xa2a08bc667022d 0xae684815d0056 0x4ea043c0870009))))) (q (q (q (q (w 0x17b401a88ad095e 0xc8c2ed832f08be 0x22c209dcb750002 0x2c08b88ad0a2a) (w 0x4b471c416b800a 0x2c84085828b02e7 0x4ec0b581a502eb 0x17b45ba829b05c2)) (q (w 0x4b41dd8e3a8277 0x5ac590828a82d7 0x18e4144805d0216 0x4e409d81b31b2e) (w 0x2dd414d82e10016 0x28245d8413b8bda 0x5ae4c38e610eae 0x5ac47781bb11b5))) (q (q (w 0x45c0ff805d0c72 0x4ec1d382e10016 0xd6c3298a8280bb 0x3c541416b895e) (w 0xd6c08b84af02d6 0x4b4402400f8276 0x4bc704416b8016 0x6146a8828a830b)) (q (w 0x5ac17081b3030b 0x17b45ba829b074e 0x17609d805d000a 0x3c02e82d711b5) (w 0x3e09d835b0016 0x17600585db11c9 0x364c0c2c1850009 0x45c72087b7159e)))) (q (q (q (w 0x17409d83a702d6 0x17b45ba829b001e 0x612007c1a505c2 0x45c1d3816b1df6) (w 0x138c00588f505c2 0x252414d85d90dda 0x1209dc00f0bda 0x176c01a88ed18da)) (q (w 0xc8c271813b1172 0x23d42d486ed08be 0x694007800b0bb2 0x4ee2ec826b001f) (w 0x2a620c7c9f91445 0x3b0445484370c0a 0x4ec2c68edd000a 0xd8c2ed88bf022e))) (q (q (w 0xc8c0c7800f0bda 0x176c45f813b05c2 0x63e2f6800f06c6 0x22fc2c68b251151) (w 0x22f42f683630bb6 0x3c0c786050c72 0xe9c01a418f8276 0x163476e8005031e)) (q (w 0xc8c1b185db117e 0x4ec00785ed022e 0xa243cd8004801f 0x3e2ee800e806b) (w 0x37ca09dc7db0515 0x63e00781a50216 0x16342e08e430ee9 0x337a0cdc5a9086e))))))))) (q (q (q (q (q (q (q (q (w 0x2c0a0d7c5930962 0x2c46740218042 0x7060cc88068377 0x10fa0e7c1990e2d) (w 0x176404541d187aa 0x7660d183348117 0x3aba046c08d02e1 0xd3406841718b66)) (q (w 0x75e1a581d681a3 0x17920f7c0ef062d 0x16bc1ac41fb84c6 0x5be2bf816e8433) (w 0x1dca00fc0eb003d 0xb8c00240eb8b6e 0x12111c603043b 0x15cc0024229854e))) (q (q (w 0x8d62b28004845b 0x12128c5710009 0xb7c00242538ad6 0x97e169800484af) (w 0x1210fc21f0009 0x2540024215842a 0x26604c8004812b 0x1204dc09b0009)) (q (w 0x20c00240918122 0x7de0fb80048107 0x12131c2d90009 0x8ac0024225844a) (w 0x1611380048457 0x15ea113c1ff0551 0x7fc04e426b83fe 0x7fe0ff82e4813b)))) (q (q (q (w 0xfa20b3c16709e5 0x4741de426d8afe 0xa1e04d83c284df 0x394a144cef70f2d) (w 0x3d410742a180d2 0x23ba07ac0010b0e 0x360a107c8f70016 0x3c43b42a789c6)) (q (w 0xdda154c00b0fe6 0x4b4050808d03a2 0x18fa046c1a30286 0xbd447f80a18b16) (w 0x1e243108a9d094a 0x238419189110406 0xf4a0e8c1cb06b6 0x2a32155c8f706b6))) (q (q (w 0xaaa150cb1b0542 0x2d5a155c2f705fa 0x1be415583c90862 0x7ac37e835b036e) (w 0xbdc17e869d0542 0x4d407788f701ce 0x23dc17b82a1021e 0x4d407780e706b6)) (q (w 0x832087c6fd0d3a 0x1bf434e806901d2 0x20ac36082be80d3 0x10c420282af1406) (w 0x38cc1d983af18be 0x19340db81cb06b6 0x7ae09a80e701de 0x261c1c9840d1015))))) (q (q (q (q (w 0xabc15f86bf0eba 0x9ac2ae420d8396 0xdfc1c188f30a56 0x1be410682a103c2) (w 0xd6c0e58069036e 0x3bc34e8777021e 0x447b813501ce 0x1afc3368abe841b)) (q (w 0x2d5c417875d0e46 0x1be41d5820d1056 0x1a40f58135036e 0x1bf4087835b0396) (w 0x7ae00088f70d3a 0x2b843ae8e27057d 0x20ac23487270e46 0xeb41f684271406))) (q (q (w 0x43c03481b703d6 0xd6c47b80010dfa 0x74409a80ef0396 0x134440888fe80d3) (w 0x43e252814b118e 0x5f404f8197017d 0x19ac70880e1021e 0x1a7435182f513d2)) (q (w 0xab414a8e330a7a 0x27e0e5843900ee 0x2fe3da876b07e9 0x1aac0e182050585) (w 0xbdc0f081f1000a 0x332453b827d051a 0x2b3c5708a570656 0x37bc15681990dca)))) (q (q (q (w 0x228447b809b04a2 0x364c4db8a56821f 0x34f2087c10f0526 0x13c4029414b85fe) (w 0x32c02680c680a7 0xa642c98dc4809b 0x192c39d86b5096a 0x24444c40c78d62)) (q (w 0x7ae17d8d6483a3 0x83625d84c31a9d 0x94649e811316d1 0x121a075c58d01d5) (w 0x44c26a85cb1336 0x2b3c49e842f0c56 0x1e2c4a18a090f2e 0x3752135c5a90be2))) (q (q (w 0x3bc6fb429585fa 0xde01b88768533 0x106c13c8ca70515 0xe6425c856303ba) (w 0x37e0b180de83bb 0x58e53b89b71029 0x9e61ce81f70ab5 0x1db43b28acf0a2d)) (q (w 0xbec242837f16b6 0x1641b281ef09aa 0x3b4156822f02e2 0x166293858d0c0a) (w 0x28244a184eb0f05 0xaae1b688da8543 0x11941bc42cd8016 0x31606289a308e6)))))) (q (q (q (q (q (w 0x352169c37908e5 0x314c1eb40d580aa 0x77216ac94313c6 0x48c77f42d78fb6) (w 0x328c01c83c285b3 0x4840f0854f06fe 0x70c00240398456 0x2bfc13e81e1045a)) (q (w 0x2b841968a771b26 0x1615686e5159e 0x55c0ad80871c51 0xb7604a815285b7) (w 0x8e01280231385 0xf3a012c2fb1e51 0x397c2c9887b02ee 0x73e0e7832c82ef))) (q (q (w 0x36e216fc1811071 0xa242fa42e195c2 0xb8e01d886e8513 0xa2a172cd9311e9) (w 0xc2604382f18122 0xb72186cf471165 0x3c7c1e742dd81c2 0x39c233801a8623)) (q (w 0xf6124803c8037 0x17d43cb8acf076d 0x1fc1d943179956 0x11c4236801d08ae) (w 0x407780231342 0x1e344be879715c2 0xc862fa8795155a 0x8fa0edc00103b5)))) (q (q (q (w 0xc5c281423f8926 0x19e03388f4862f 0x41a0edc19103b5 0x13406480a5015e) (w 0x112c2228106815f 0x26f450d432f815e 0x69452540238046 0xd062158cd2866b)) (q (w 0x2fa41a086d31e05 0x136400087970dca 0xd160cc87950e8e 0x15221a3c4591b39) (w 0x26c131834b834e 0xd0426c825a869b 0x1e5c33e81931e9e 0x35ca12dc7950e8e))) (q (q (w 0x7c12d43418452 0xa1c1b8813a803f 0x14e40fb839904a6 0xd3e08e852484b7) (w 0x401184371d41 0x1e54556879715c2 0xd662f987930e3e 0x170c2e0827d113d)) (q (w 0xdc60d18cb886cb 0x25ea158c2050561 0x6dc23186ab0e1a 0x191a158cd3d0562) (w 0x184c3558709068e 0x9a2158c2b105f6 0x1e4c0f1848f0502 0xab42fb8797159e))))) (q (q (q (q (w 0x191c2a386aa84d3 0x3992140c0010c22 0xa04158881f0396 0x2b3c3c583b104d2) (w 0x1e344be80011222 0x1e5c57081c5028e 0x802134c2ad0bee 0x29dc0f1893d05b2)) (q (w 0xa061568acf0762 0x1fc20e2c2ad0389 0xbec5fe42b1822e 0xac6158887485b3) (w 0x76a0d4c1a91639 0xdc20edc6e511ba 0x4241454347820a 0xbd479788ec8213))) (q (q (w 0x4141a385e708e6 0x178c4714347820e 0x34c0b0437385fe 0x586054818b0312) (w 0x91409680f701bd 0x281405880a30516 0xc6405780c90196 0x58406440af8452)) (q (w 0x2a6c1a2886d0452 0x2540d1868309c6 0x113c5fc8b0916de 0x1e5c34588b309f2) (w 0x1d1c26c878b1286 0x21b2058c5ef0f2a 0x12bc45c8f03015e 0x68c2718505094a)))) (q (q (q (w 0x2fe42128b09012a 0x2c41ed84030da6 0x2fa43cb86e51166 0x17bc3ca874709b2) (w 0x1d5445487e90006 0x2c61a980af8002 0x3b45f4801f1839 0x1e5c57088a91102)) (q (w 0x1e543a3878d12fa 0x17dc3c9871f061a 0x2be05780b1003f 0x32c1148f0310d9) (w 0x25405281a30da6 0x14242128b090856 0x1b943a384d909c6 0x1fa42f787970f2a))) (q (q (w 0x22a444088b3003e 0x7e05783e50eaa 0x2be4d08ed51019 0x2c632380cf1da1) (w 0x18aa064c8c300e9 0x7a06fc5850b02 0x93418341618332 0x1b5c00d880d1342)) (q (w 0x62e247862e8313 0x9540918299015d 0x24dc24785b1053e 0x30a43cb8acf17aa) (w 0x624415878b1286 0x13f42578c271852 0x1e2c4a180010a02 0x7c2fa8795155a))))))) (q (q (q (q (q (q (w 0x954700418982c2 0x93662580af16a2 0x30a40c582998862 0x2b3c00084e30a06) (w 0x2d9c3c589430f2e 0x3d1c2fa87950e8e 0x17d43c9871f0312 0xd0c126416182c2)) (q (w 0x13f42568c290316 0x250c3cb8acf1166 0x9320c4c5ef0f16 0x2b3c45984350856) (w 0x17bc3c589430f2e 0x138c614818b0a06 0x250c3a381990312 0x5842f7878b0f2a))) (q (q (w 0x2cea0b0c01f0002 0x44c16e4189852a 0x65c49b80af0f96 0x2b3c461818d16ee) (w 0x250c0c58c290f2e 0x21bc02a85ef0f16 0x24cc069835885bb 0x1e3430682f705de)) (q (w 0x29dc023878b1286 0x17bc3cb8acf0596 0x138c16e40d3855a 0x1c342978b5685bb) (w 0x1a6438982c30dee 0x7cc06b80cf0d2e 0x183462b85a906b2 0x250c3cb8ae10f1a)))) (q (q (q (w 0xab43ca8aad0f16 0x17bc3c9871f1ba2 0x1fac0cc82dc81af 0x7c0c98161003e) (w 0x169c716829e803f 0x1e2c4a184e317aa 0xa7e62b86d482c3 0x403ac0df00e9)) (q (w 0x17dc3c589430587 0x119c2138af085bb 0x2f5454d80af049a 0xc3466d84ad095e) (w 0x250c3cb8acf0002 0x1c7c3ca8aad0f16 0xb7400f85f70f26 0x2a6c14c8316860f))) (q (q (w 0x1e543a38cdb16ce 0x1e5c567878b1286 0x16045ea42998bee 0x418382dd0532) (w 0x7c2fb878b1286 0xc1e0a382808533 0x16b4126430d8f2e 0xc34126cbd51536)) (q (w 0x250c4598cdb095a 0x17dc3cb8acf0f16 0x95477f430d8002 0xd165678cdb0402) (w 0x250c18b84350499 0x336c3ca87470f16 0xc343088345159e 0x51c459878d12fa))))) (q (q (q (q (w 0xa6400085f70f2e 0x37c1a2424d803e 0xa663c589430f2e 0xc42157c2af09b9) (w 0xc3666889ef0856 0x1c0c1888c950dc1 0xc32188c4df09f6 0x77e1578ef503be)) (q (w 0x12b425382af0622 0xc4426f8ee68623 0x129c79582af03be 0xbdc18641df895a) (w 0xc3647b84e3008a 0x193c6c680471455 0x16bc2d6882b08ee 0x77c07380ef061a))) (q (q (w 0xab447b84ad094e 0x11e00085d90332 0xa920efc1230c8d 0x19f45708f4f17c2) (w 0x273a186c0ed055a 0xcec4584047808e 0x3ce17f80f28623 0xc5e0238c0311fd)) (q (w 0x12bc19dca2706c5 0x22e21a2c3170bba 0x2c1a288f51a3a 0x1fea1a9c047062e) (w 0x8b431e822300b6 0x229447d88f506a6 0xc8c2ee83451192 0xc5c005804709f2)))) (q (q (q (w 0x3ce0cc80f2808f 0x300c111c5e311fd 0xc5c36288c6862f 0x88e11188c6868b) (w 0x11d403443539806 0xd4c4d988b709f2 0x1a660188ff008e 0x24443eb877719fd)) (q (w 0x162c4e08a9d0346 0x26a417a863f0a56 0x66414984f90646 0x7760ee88ea86b3) (w 0x11c070846706b1 0x1fe43ed81dd06a6 0x300c47f8069068a 0x1b7452b4359894a))) (q (q (w 0x2846e943778526 0x66419382f506ee 0x1f6c0ee84f90646 0x1294034835911e6) (w 0x1fe460188ff008e 0x28da034c8f3068a 0x2e243db40a18346 0xbf417b8b4f17aa)) (q (w 0x129c02388a1008a 0x1a60348353095a 0x203c17e82f71d65 0x12b444a88ef008a) (w 0xa4c2ee8363094e 0x1a6034800b008e 0x11e0348ef9008d 0xcea034c2e10ec1)))))) (q (q (q (q (q (w 0x11c2ec86ed0bba 0x247c10b82d483bb 0xc9e1f88bde85c3 0x27a4598877f0c9d) (w 0x1b7408c8115093e 0x208c05b8c6909da 0x1bb417f81c10d36 0x17643f78569111a)) (q (w 0x58a0e0c04703ba 0x2c46d834583d2 0x63408982da86a7 0x1b74363832b0596) (w 0x176c46c82ad0616 0xbfc0e08353043a 0x77402385d90dda 0x16544a1826c8383))) (q (q (w 0x118c2eb430b8db6 0x58c1008f0b03ce 0xd146a18293055a 0x77400082ff0c0a) (w 0x58e02385d90dda 0x1a6c05b82af0615 0x22543f980ed0322 0xbfc0058605144e)) (q (w 0x42c71d828a816f 0x612157c09b1642 0x69c10e82af02d6 0x12cc0e08163016e) (w 0x7742ec86ed0956 0xfc42ef40b7808e 0x23dc788869b12ea 0x181417f87f91142)))) (q (q (q (w 0x61605b89cc82c7 0x61447f804702c5 0x3c445804163816e 0x58e05b87f902c6) (w 0x206c3eb81ab1a59 0x27bc08e827d052e 0x61626a84ef00a6 0x25d20e0c5cd1265)) (q (w 0x38415b41dd832a 0x50c26a81a71e12 0x238419180530932 0x2dc1498163008e) (w 0x8f4113804c8617 0x36c7838df3046e 0xc2c17a817b02fa 0x12940b181a70646))) (q (q (w 0x14c05284ef1d12 0x13605b804711c2 0x182c2ce85271b39 0x1dd403f836508ae) (w 0x32341708a170f5e 0x22dc47985a913c6 0xab4028855b05ee 0x85402b8f091e56)) (q (w 0x2cc070827d043e 0x56c0aa80cb0186 0x178c463804d012a 0x29431d80f90c1e) (w 0x23dc19182591d12 0x13c426a81a71142 0x12640a183e509de 0x11c47084a500a6))))) (q (q (q (q (w 0x2f7a026c0b702c6 0x250c316860b120e 0xcb44f786db0b5a 0x1343eb8195052e) (w 0x23dc26a805307ca 0x2dc02388e11142 0x7fc67e813c809b 0x942028c1a70646)) (q (w 0x1b6c48f813d03fe 0xc8c02887d713d6 0x23840b181a7009a 0x752028c047016e) (w 0x70c347808d0a56 0x27a41778a6b0d56 0x376412e86c7051a 0x44c17a830f127a))) (q (q (w 0x6408081d9140a 0x3a242d2815f027a 0x178c28e88f71966 0x69c28f83230c76) (w 0x13b419340578006 0x16a44f185c50922 0x328424c845080ff 0xbb403f88f3027a)) (q (w 0x1c7c49e8113090e 0x1b6c370891f1286 0x1f5c0ca8297065a 0xc8c31d860f00ae) (w 0x109428f88a111ee 0x144252804d0a3a 0x58c02388e1034e 0x12bc43f4047816e)))) (q (q (q (w 0x2e2026c86f10e6 0x177402640518b52 0xb34376407f808e 0x8bc457408d8fde) (w 0x2ab457588b91166 0x66c3f840b3817e 0x23d425788c0816f 0x2fe005831d0173)) (q (w 0x7f2061c9f50fd5 0xd0411281210106 0x246c56e82f50386 0x1eac4f140838452) (w 0x244c1c1838702de 0xe9c21b835b0166 0xab40f780ed0b52 0x36ec01c40b38a4e))) (q (q (w 0xe604c82290106 0x1f640b4843d19a1 0x2cc45c822d0072 0x23242ed88ed0a4e) (w 0x95c00580b90b52 0x66c11740998186 0x12bc46185db117e 0x26600580b90132)) (q (w 0x37423c85ab053d 0x1d843b687810f6e 0x149c0f7830d054a 0x12b464485db11da) (w 0x2e42d488c911f6 0x2ce27e82ad0016 0x34f4012830313a1 0x22fc2c680508197)))))))) (q (q (q (q (q (w 0x2cc30284af0bb6 0x2fc000809909f6 0x23400580b90186 0x11c2ec807f0bba) (w 0x236116860280ff 0x178c46386c50ff1 0x2ce03f809991c2 0x1fe205cc27311fd)) (q (w 0x2cc05c40bf84e6 0x1fe03f88e10ff2 0x249c33b83ef0461 0x17043c0877715c2) (w 0x386425a85ad0e6e 0x2d406340b38b1a 0xf94228867707de 0x222c4f489270e3e))) (q (q (w 0x23cc36386cb0166 0x154c1b68d850922 0x179c475858d01ca 0x13e4252851d084a) (w 0x23fc30288a111ee 0x11c43e81ad0076 0x38c00a88b708be 0x11c43e803b11fe)) (q (w 0x2d63478e7c8167 0x27a43db8e730195 0x361427686c7159e 0x12cc05cc6050aa6) (w 0x2e2061c0ed0956 0x12ac07688a111ee 0x23fc05988c70966 0x1fe4023887d0076)))) (q (q (q (w 0xdb43fc40b380fe 0x11c43e803b11fe 0x1fe205cc8f300fe 0x2532063c0b30a82) (w 0x31c46340cb8b5e 0x22dc5fd804e818f 0x129405c85e7018e 0x1fc023887d035a)) (q (w 0x231c07581f8809f 0x21f401d88ff00d6 0x82c3eb406b808e 0x1ac45b8cb30a3a) (w 0x23fc2c681ad094a 0x72c023887d0076 0xec2a988fe80d7 0x1ac26a804710fa))) (q (q (w 0x1fc3fc804f11d6 0x105c678404f8166 0x1ae00584850a36 0x2ce1b18a23117d) (w 0x1f4c251835b0e09 0x30a02ec00b00ba 0x174511889111ce 0x17612b85db01da)) (q (w 0x2e63f98af90fe1 0x22bc45888b300b1 0x2cc00080b900ba 0x13c40838209035a) (w 0x23400381b500d6 0x95c2ec85dd0bb6 0x1fc027800b0c72 0x13e43a44059894a))))) (q (q (q (q (w 0xdd403f804f00bb 0x13c02380590fc6 0x1ae1b6836280b3 0x154c3f98b991705) (w 0x96429284d5084a 0x176400381ad1a92 0x1294027800b0c72 0x1f8a02cc07f00b2)) (q (w 0x13c0238059072e 0x7dc6f9404f80fe 0x8a40a1822b02a6 0x1660d28a05012a) (w 0xe0c20a80a91639 0x1c7c04a876f0806 0x1ecc3da827d0fae 0x339c5ea8c23032e))) (q (q (w 0x138c2d484370002 0x8aa03fc8f311c2 0x78413e87d7012a 0x339c06c8c23032e) (w 0x15d421b85a909c6 0x129c03f40a991e6 0x254415788b7095a 0x13c4e7852b034a)) (q (w 0x2384023887d11fe 0x37cc0f0864280ff 0x2b3c2d3821b0ab2 0x29c40cb874b19c6) (w 0x1fc11a80590fae 0x22dc21b82ad0632 0x23fc0d28951055e 0x1294027804710fa)))) (q (q (q (w 0x2a4475405991c2 0x101c6f9407f916e 0x24604881428153 0x1fc054815702ba) (w 0x25440d282af00b2 0x2384023887d009e 0x1fe2718efa80b3 0x13d2059c5e111fd)) (q (w 0x50c09e84a1083a 0x1f5c0708a0502f2 0xc64252809f026a 0x11c43e804f034a) (w 0x122a04fc8e111d6 0x2e61cc818f029a 0x24c0be803302cd 0x101c0a18df3140a))) (q (q (w 0x22dc1cc84850916 0x23ac77588f3013e 0x88c18c81a50166 0x21f402784a500b2) (w 0xc22019c8ff008e 0x25440ae8157025a 0x1a202cc04f008e 0x1a676e882f0c2a)) (q (w 0x27e71181431315 0x1ff417a82c51505 0x16403488f3013e 0x11cc2f3835511d6) (w 0x12bc4638105034a 0x13c25288e10066 0x19c04710fa 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,67),(1,163),(2,71949516089542883957856008794810875929),(3,138555177050236),(4,1603336997245001773),(5,2040039),(7,16711688345),(8,8302003219252859027591),(9,14021056788617746817097),(10,123709488275657),(11,37782695453665091498975257),(13,8296317644669966025715525330837525),(15,64987585124560023427915816),(16,3099219650765100589062),(17,99143280947737883534860293),(18,1387177408666705940),(19,905311496300576901),(20,6913040425),(21,6789145001034830217362),(22,126037305659649701041479732),(23,881482224122471178929464582208),(24,1139536065151549513),(25,9150593985082022404149),(26,616562146253613621367038976024),(27,959372280591810585),(28,1422327989185119432259698899732137896778135431887959949337),(29,16980385985),(30,202315508719661),(31,139101106798656),(32,549495786166796358),(33,74961592138833777457561672),(34,53330676514869),(35,968339896823980085),(36,227057338851375),(38,9298167936027263213632),(39,968357490822193205),(40,67077457895504),(41,9150598493086072537208),(42,106115288473640),(43,337597497026192097127957592643924142759976),(44,64985666428988626987032616),(45,262474421747406887536088752153),(46,16711950460),(49,8188125225),(50,8301998720050741059670),(51,126458937704550),(53,7821982503182606442521),(54,10330559509787341668357),(55,616562149463792962499334545433),(56,446468079496842751911339335604305127424006),(57,1711436586065436741),(58,14095010395900579692609),(61,6287799536849263634700497624121348),(62,37782916814576383022219300),(63,56631358824489),(64,454916894987132969),(65,51179983926258063825461147698253332505),(66,12101960384210354642952),(67,84121834545192),(69,136904298168360),(70,1153058407294894120),(71,27716804646),(72,74961333605192469249458216),(74,84122371432488),(75,1751936540608749572),(76,9335169517160124842037),(77,110511187370024),(78,7379346223155702169641),(80,905307647808536721),(83,1720513610348478548),(84,9150625510281629048952),(85,33249039131141550169653268),(86,11806461201007570853913),(87,307045703659815656599488675860),(88,4427117198303225540319353668487415919865282564),(90,983017482170433914566336520196),(91,68914380091238855442243608),(92,69823399088026168188903544),(93,127558852657350),(95,9150269676430828511285),(96,1040454122354507801),(98,554664543073534705616236478601),(100,113949080463154939429404737),(101,309518561423967999809823391788),(102,138546787024920),(104,262472003489934794403223273493),(105,36573585040491343073681448),(106,7933059324528877953064),(107,1349327128360291764783583713874554412823928838),(111,3129451),(113,122603935539225),(116,12101392912512276561927),(117,15385543892920651128873),(121,4612122913775093719064),(122,732885892617834608942255325192),(126,684629065969598488),(127,2535576055185145579697754259636228),(129,15034138720),(131,14631420108),(132,959350843269857414),(133,7933005276386017091719),(134,1139534415212847257),(135,41210713038829769925550734648545910837),(136,175926222725137),(139,12953264180),(142,123709689569481),(144,8560118009300698333224),(146,15385543905566645854268),(148,563005484933226569),(152,126034243351505880654192681),(153,2693440830086247030806),(154,3726625148993387438100),(155,309517048606306346713332465668),(157,8523364146484884848772),(158,122060220342404),(159,1711436585998581851),(160,14094789721716653891592),(161,9150553418602596302968),(163,544982287713116165),(165,1387177409069359124),(167,841831266642862133021270769670),(168,68726389776444),(176,207273512984673),(178,8302025743298712567953),(181,1121514518138265747),(182,1657385140911349777),(184,67077122334767),(185,968375085693083795),(186,968384433152589977),(187,3434484919870058033868481706730741713162354694),(194,41210631963679458386078905987406037024),(195,170428396429334),(196,53171270019374037192064563245371154438),(197,1720441584417677359),(208,4612149942521629999184),(212,554659404659127437535963365512),(215,563006584780357709),(219,15089819494550180372486),(220,6912647206),(221,136903559790678),(222,8120606758),(223,14095024016102747807804),(224,25636429907),(226,1387177408263987241),(230,115154243088435036375621705),(231,1441275035725078576),(232,68009936535594184767217704),(233,10773132750418941878276),(234,10773348923201055662084),(235,252565763055637102942576877574),(237,15975889240675899154457),(238,549490835948273681),(239,1787965337493356548),(245,34714098371530974360876913147404801973210165952518),(246,767554863252613547712934256647),(247,3726683702385613094917),(249,10847144907794660253702),(250,68726389776476),(253,1720571877149515823),(255,1116998273119723561),(256,1950094376806293545),(257,15385039471619370197028),(258,14647097636781151133702),(259,567611759361745007864439024749683822510126),(262,8302030245798761136152),(263,8053940326),(265,68727597342765),(267,20804984885),(268,4612185977915450081338),(270,136901614051368),(271,128105521225768),(272,108210888596571662492221512),(276,106114751537192),(278,136904835670056),(281,68723839246356),(282,128108608659496),(284,10773132750418941878293),(285,107599010086621373790593045),(287,1860040528415645746),(288,1153045206041075745),(289,8486466112951899562009),(290,102266259734690),(291,1387141674136117293),(293,202317522141229),(294,64987585124560023428177973),(295,117662039375958),(297,128108608430120),(298,20804182023),(299,136902151184424),(300,1153045214430683281),(301,8523427204579470811176),(303,106115287646248),(304,1603336999258267693),(305,101715093651496),(306,170427658133519),(308,37783396452460640720035881),(309,118205621002293),(310,7748189990481018740836585617965100),(311,8560302679977648242884),(312,8121073689),(313,68725986730009),(314,8523364150336397279385),(316,8781695141206379520040),(317,1873556823916224580),(319,13208364209366475989071),(320,130870130980300547678347268),(321,136902151184436),(323,8560194582591139160104),(324,66524480446500),(325,9798992004),(327,11437458731452430729220),(328,562985691508899862),(330,175926222954541),(332,113943693761659644965699588),(333,14362280022),(334,1013427027905249413),(336,15237978945881096601650),(337,7382654998),(339,53332488495129),(340,136896043286552),(341,8486511148948844355609),(343,7933005276386017091624),(344,1026875694917255192),(346,15385147562958229413948),(347,614076293828537355353701097525),(353,1720582323718332481),(355,846777896022474804),(360,68914380091248749100630040),(361,8117526771316441645188),(362,227063580770407),(363,1040457422434017433),(364,1711436584052023349),(365,67706635020898421984460840),(366,8120967233),(367,544987786076717079),(368,227063580385333),(369,1139534415010627648),(370,11438116359258178494505),(371,170161290184051369954878238237849739968556),(372,118205889585205),(373,77380403053824954267336824),(375,229252201406490),(376,689131016531525672),(386,32038895677780574549164076),(387,1072092647938275246478174101545),(388,84122438541352),(392,8486403047163014062105),(393,10268876852),(394,1013411081496887317),(395,9150544393257775276085),(397,16711860348),(398,6912647209),(399,693321382779867144933582512148),(400,37481164997547636772216837),(407,68010120926460533521055879),(409,66524815949849),(410,869295893421031557),(411,517249969381982002508503476739809894318124),(412,487302628465916385529830490323858858819628),(413,7821982503182606540853),(414,563006582632652825),(415,136904230862944),(416,7121298999747529547816),(417,25636380751),(418,563006582632652841),(419,567632863168662500950301876354677299650601),(420,563005485268770889),(421,1013411081496887348),(422,1013420427345035304),(423,9445746396616359223456),(424,84627943648308485461057558),(431,3969679664935280474793129573946818689151483950),(432,25637543995),(434,111227079015748392039858284),(435,3791296842547965798876687812898302277837701124),(436,170427658018843),(437,1261048029516038151),(438,68726389383193),(440,8117490733720175542417),(441,8265100664523429748789),(445,1026937276696404100),(446,210014841978902),(448,1567320846489067599),(455,574474001627504458328219648134),(457,12027736550504854511622),(459,9187491964180926734361),(463,1032474032692810695355735900166),(466,7268863942937317376052),(472,170427658084359),(474,126035128835753815359070244),(486,99135348685643407501205512),(487,15053020595190753755202),(488,69288544843963013175657633678134460460),(492,4612140932570844307476),(494,833201118925619224),(495,114861530230045052840542253),(496,1711436585125814331),(497,500913258204175573393513694477280084017156),(501,7933005263191407755399),(503,1711436585125765173),(505,267427088820346116532016267329),(509,959350843269759108),(510,8486457093106046279701),(511,8389451817),(515,127008022667399),(516,53331213426729),(519,463924094107779137),(521,7933005284632488460420),(526,14430101654),(527,1612349146650976263),(529,495449291633688656),(534,27039163081117694652061855594541856641097146712070),(547,56631359144016),(548,8539156908491013134474557767491606),(550,1837526928459399234),(557,14295408774),(558,1044962121573015605),(571,15089914069593136472110),(572,13578406980197492211757),(582,544993835538202689),(583,66527902998575),(587,127008022642823),(588,123708816695429),(589,124826092304153396034289690),(590,1744948),(593,15385147562958229413908),(624,25300942870),(635,14021128846212858519629),(639,4612100396326712680468),(643,3579091739247529689110),(647,574473997605470168984785838086),(652,15681344921750932439087),(656,128462463042703024688775182),(660,67707741649876616271642689),(664,114860054490519153861533704),(666,1040449724912705671),(673,27716730963),(674,15681453008141989330991),(678,1531274456545263635),(680,119859250946199),(681,68725785403417),(682,2072628),(688,1876020),(691,8322482228),(694,1117019159478575145),(695,16644751480),(702,1819512526996881452),(708,13023815693936053395461),(715,8032745358954830512807285652668457),(717,614079015092254635833548767285),(725,196819494387759),(730,63477898173746689206588640033191084076),(764,8120967193),(766,7416311777694326096018),(767,8301958181604566212729),(782,1711436585126035516),(783,309517654471344368206515503124),(803,1787965337157812228),(804,4612100396326377136148),(805,1751958533056086060),(807,1842008532686258180),(810,517249969381982002508687944186045084901422),(811,2150170654704944627616125928456236),(812,262463237744544753136515039236),(819,87),(820,3481873),(823,3252501),(830,3547417),(831,3189150858733708117910822758813858586238697476),(837,3547423),(839,3252517),(842,3252519),(844,3350823),(850,3547433),(852,124826092151012864009969687),(853,1783483730447679532),(855,1819512527466643500),(856,1842030525603495980),(861,8120942630),(865,14056905428455328612372),(871,29319845686869884097708052),(873,14942340130748496445506),(874,37480611406061045989883948),(882,3547457),(886,138555176222816),(891,3318087),(896,3481929),(899,1603350193733673028),(901,14610298737421724516418),(902,224307217989731),(903,1878069770868924493),(904,8121016417),(905,1878068121400131634),(911,3481969),(931,3514721),(932,16711123040),(936,68726255501404),(940,15385071001765033975876),(941,3449189),(942,3481957),(943,616562148762744662543483854949),(947,3449191),(951,7464233776522707283905759834374210),(957,4058720595962860273696),(962,25636356143),(972,1117012568181407864),(973,563005482785480745),(976,20804460594),(993,99139001406682379873419305),(1002,6287809440369762416709180925820934),(1005,1040449724912705683),(1019,8120885301),(1022,8117526769116613181588),(1025,4259959623264092221231461029753563924587298860),(1030,66524480446484),(1034,1441220604597805097),(1035,68727597793372),(1040,1013431975708008608),(1049,127008023060503),(1052,66524816048160),(1060,1783483730447704105),(1064,1391681011112771620),(1070,2039860),(1071,136899399024664),(1072,37782658519636851053568053),(1073,119688268305299409180672066),(1093,127008694264015),(1097,851249055828189225),(1099,20804157465),(1102,16040706191),(1105,1116972980930379896),(1148,123709756727446),(1152,2150158270771006118241827769663529),(1153,207266330976309),(1155,25636610142),(1158,12544240880419607224340),(1159,25636356179),(1160,3416421),(1162,59152694578462176571797440854535544873),(1167,3383607),(1170,25636610145),(1171,3416445),(1177,25636585575),(1178,8117549265121833009292),(1179,210027525423126),(1180,63476924608178565469458703892888043526),(1181,1697916440059617321),(1182,20804182038),(1183,20804460597),(1185,3383679),(1188,712789),(1189,1013428127551529110),(1192,833250051756654632),(1200,14647043593583743614985),(1202,123709353918617),(1203,3121473),(1207,549495785898246169),(1214,3416405),(1215,29319919527918515348176916),(1217,53332488495121),(1218,56494705102122083274512523221138948116),(1221,127008023060630),(1222,833231906056503320),(1227,208915598712924),(1228,29319845709414273399390228),(1234,1711436586065338413),(1235,25636610158),(1238,3137857),(1240,66524815949856),(1241,16979525732),(1242,549499632041197600),(1249,169328347742228),(1254,139104864895060),(1256,262470492037476332793191841836),(1257,136902620020788),(1264,563003286044246048),(1265,25636429918),(1266,1044947826982305928),(1268,3416373),(1269,175926222856209),(1272,563006585048891472),(1273,3514709),(1277,7895931627206777421888),(1278,88520954478656),(1279,118210788794515),(1281,32039670540121858879045636),(1282,990895282383364229),(1284,3383655),(1285,24093106279),(1288,1711436586065240109),(1291,60479448416304),(1299,68726389481525),(1300,1040445326731427912),(1302,563017031751532604),(1303,1391681012522254396),(1308,208915598639164),(1312,9298185943824139460677),(1321,83021517217877),(1322,4501469476429635403846),(1323,175928370536496),(1324,3449161),(1330,208915598712892),(1332,37783433305410893599178784),(1333,169328817643556),(1339,20804182054),(1340,14094915809313087307812),(1341,10134429749),(1347,68725987049552),(1351,292760366608547862),(1352,25637412989),(1357,25636380731),(1360,1711436586065633372),(1361,8412616123095850721344),(1363,1585320401322975264),(1365,175926223011881),(1366,3514697),(1372,14020088513050138288205),(1375,12544240884268099321929),(1380,12101392913613734617113),(1382,15385147574503101579341),(1383,3547447),(1385,1135026966690889852),(1392,3547445),(1403,68727597793340),(1411,1711436585126027349),(1415,20804059161),(1425,117661972824128),(1427,4612140932572992127049),(1428,84629419603996168148910088),(1431,1441220604597805088),(1434,124523971655819917963730985),(1437,262474118076930293647676858374),(1439,3121509),(1445,67077121941551),(1448,25636380763),(1461,117107921231941),(1463,15053020599039849799746),(1464,68727597662268),(1467,8389599326),(1469,126458065182804),(1472,1657385141381111849),(1474,4612235516961729675312),(1477,1013430327111630998),(1490,1135032455792238659),(1493,210027525423129),(1495,563006585048571945),(1498,1531274456948449300),(1503,53332421550112),(1505,20803952659),(1507,544961945942654984),(1510,3579091739247865233428),(1511,32946955232168386186657838),(1514,25636487265),(1522,99135643833552435346219033),(1526,24696938576),(1528,8389599335),(1529,27716730902),(1530,23690199062),(1533,8302025743298712903840),(1536,13134568224769045602309),(1537,68725986828341),(1538,127008492937417),(1543,170428396429350),(1547,6896281739058667973788143892611076),(1548,13208332681420103868489),(1550,544953148775759880),(1554,1603336998922854436),(1555,25636462686),(1556,25636356155),(1560,1071984270166909129),(1568,1441220604597854240),(1573,8389599329),(1575,14966300793),(1578,8120705041),(1579,25636487227),(1591,21542715414),(1598,8560329699926614810760),(1603,14942340134597927993410),(1605,1612459097813557295),(1613,11363649245956354228265),(1616,1040453574143320214),(1617,70126110207819738898301060),(1623,170439202234421),(1639,1612345298024800335),(1640,495449291633590304),(1644,14020088513050138124341),(1645,170427859460137),(1647,563009333962178640),(1648,60479716868155),(1659,37782658546663396620116021),(1665,25636429921),(1674,210015110357086),(1679,8389599342),(1681,71946493676246669232047892989447651334),(1682,29058572310),(1687,8120606745),(1690,66527366127657),(1691,8255381526),(1692,8120606742),(1694,169328817643540),(1714,34714098371530974360876913147404806476809793323014),(1717,1585320401457192977),(1719,20804984882),(1723,8117414157133347471493),(1724,175926222856217),(1725,9445746393866841620625),(1730,20804182041),(1737,170431214952489),(1743,175926222913561),(1744,29058572313),(1745,14899929223),(1751,1720443784515035223),(1755,68726389776454),(1759,1153045214430617760),(1761,8301904129062719357064),(1764,991319),(1768,202315508604967),(1772,292766964685078550),(1773,8191322730618124664967),(1775,1040455223679312073),(1779,1603350193599184932),(1781,1585320401457225760),(1785,1116976830227726456),(1790,14610744602581732540482),(1794,1657385142522028080),(1801,1387164214124421140),(1803,9445746396615688069273),(1804,262472305979671137239970709570),(1806,207266130001999),(1819,66524815941664),(1824,25636610151),(1826,68726389776432),(1837,175930249584685),(1838,13134536697925339521029),(1839,37782953658532082238308398),(1844,15089819494548301324294),(1845,37480611550193828399530053),(1846,56631359103049),(1847,1477232909882040388),(1849,25636585519),(1850,12101482989454908489736),(1858,1824030971037630470),(1859,1117016417478754424),(1862,1603336997244870692),(1864,1720577375983206447),(1882,2535563671855448907461402672087084),(1884,563003285574426644),(1885,1585320401322582033),(1887,46733606690841),(1893,32522202726094008448461711847363246010570252075074),(1894,175926222782481),(1895,175928370536465),(1905,557140121178904981742852243600),(1910,127558852395174),(1913,960734561463297069618152284164),(1920,1153045214430175327),(1926,8302034753246343667857),(1932,122105418914195276265070624),(1956,209461327659033),(1958,68727597809758),(1968,13134568225872584286281),(1973,60480052174889),(1974,14430027871)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2689477 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a606a81d107f5 0x37cc0a1808702b5 0x6cc4a880590202 0x11c43e804f0066) (w 0x326c0e5885080b3 0xd542f382f511d6 0x41400a89650ffa 0x43447f81b3094a)) (q (w 0x21f401982ad00b2 0x162043c04f008e 0x37cc203809f8ada 0x101c04e40b3809e) (w 0x35dc09e805306e2 0x27c16b8059094a 0x11c43e81b302aa 0x30e02780330166))) (q (q (w 0xfe404e800d1269 0x9646df84510932 0x23e406183311c2e 0x1640d9815502ae) (w 0x27c16b84a50166 0x13c023887d0066 0x9400d83ce801b 0x269c21280cb09da)) (q (w 0x1edc28e81c5120e 0x2b3c02989e90e02 0xb2c24c86c70d96 0x22dc00681130286) (w 0x6cc47b800105ae 0x12cc25582ad00b2 0x43447f8087118e 0x13c019809f094a)))) (q (q (q (w 0x269a006c04710fa 0x250c17d83030196 0x344758b350f36 0x16404388c70c0a) (w 0x23dc019810d11fe 0x13c000804710fa 0x17742ec804c801b 0x13c006800f008e)) (q (w 0x4e403f82a88037 0xab415087568067 0x18140d382af005e 0x21d443780070a4e) (w 0x8742ed85dd0bb2 0xc7400781390552 0x4e400682a90036 0x1482003c047009e))) (q (q (w 0xce2006c2651ba2 0x305c779401b8b56 0x47c04b8ae112fa 0x1d2c3a0858909be) (w 0x3b42858cd10d9e 0x140c2a1873e805f 0x28bc69e404792fe 0xbec18186aa809b)) (q (w 0x23fc05f88e0809f 0x36843d440598132 0x1c2f388eb132e 0x16401d88ff0ff2) (w 0x13c1ae80b4810f 0x27a44be804908e2 0x3b402686750ce6 0xe7c363404d8c0a))))) (q (q (q (q (w 0xdac2a98d8509da 0x4a407688f7009a 0x16443e803b11fe 0x1c45b87f9118e) (w 0x23aa026c87d010e 0x23fc00385e707b2 0x23aa027c0590076 0x131c2f387fd1126)) (q (w 0x23fc02780e1035a 0x9b2027c0590076 0x11ac009861708ae 0x19cc4be89271286) (w 0x192418182fb0cea 0x228445b860501da 0x126c10c4087800e 0x1e9c317890f0c2e))) (q (q (w 0x181438e89f31286 0x191c4248a16812f 0x53c1ae85ad0852 0x45408c809708e2) (w 0xc7c1a8818102fe 0xbec45088f7010e 0x1fe407688b70c92 0x23fc02788c7000e)) (q (w 0x21f402680590076 0x252c47c8106809b 0x21e0018244809f 0x23ca001c0030825) (w 0x23fc3fc836d180a 0x1fe407180590076 0x13402c803b11fe 0x3afc3fc404d90fa)))) (q (q (q (w 0x7042354059809a 0x19d4339897d1286 0x16602c89cc812f 0x1fe40038f491471) (w 0x16447f804d05fe 0x16607d8308809b 0x1c04cc4e30845 0x16a447088b7086e)) (q (w 0x3dc184409f91e6 0xcd2059c15b02ae 0x2cc09681430612 0x4e44c6804d034a) (w 0x1fc05ac87d009a 0x43c11088ea817f 0x1ec421586f70ece 0x114681840f1e32))) (q (q (w 0x178c463819909c6 0x1c23a8a2711fe 0x2fc1d3804d11ee 0x27e04f88f311c2) (w 0xdea05fc12703bd 0xd942c584010bc2 0x14c2888499014a 0x1f5c04a805704b2)) (q (w 0x1dd426685e302da 0x16a451382e111fe 0x13404f81a7016a 0x23cc18e88b711e6) (w 0x23cc18e80b480af 0x65419787d68187 0x2e2c4f28185043e 0x37cc00180110086)))))) (q (q (q (q (q (w 0xe9c013859b01ee 0x69c157809b0646 0x30c026809f00ae 0x3b32008c8f30b52) (w 0x1b6c78687d7032a 0xb2c24c891f00a6 0x133400881130286 0x69c19182eb0c76)) (q (w 0x13404f8057055a 0x141a008c56d0186 0x44c0cc804389c6 0x1a2c33f8a5680af) (w 0x3bc07381270dca 0x2fd417e82f70e96 0x1145df8505179a 0x66447b88a109c6))) (q (q (w 0x27e0038317118e 0x2742061c8e1016a 0x25f449382d90026 0x2a6c5a88596818f) (w 0x49c4a1871f040a 0x2fd4023873f0e8a 0x26427185ad0a06 0x11e21b88f71142)) (q (w 0x1c2f18a8711fd 0x26645b88e1086e 0x1c04c8047118d 0x11e06188e1116e) (w 0x27204cc14302a9 0x5543cc80a5092e 0x5f400888f91aee 0x11c743804d034e)))) (q (q (q (w 0x28140298ee2814b 0x2a405281430932 0x69c493861b05ea 0x23fc302888b1d0e) (w 0x13405a887d021a 0x14e02380070022 0x23e409e84990f31 0xb2c483811309aa)) (q (w 0x222c02986c70f5e 0x21f408688ff055a 0x14e02680470022 0x2b8409380210295) (w 0x1f436387a90596 0x163409282ad0c3a 0x23fc17f85e711d6 0x1c46385e3020a))) (q (q (w 0x77203ec04d0272 0xadc24487d709aa 0x29602681a70646 0x44c15185bb1bb1) (w 0x11c42e682bd014a 0x80c3ac8abf0152 0x11c008800712fa 0x29645b835b009a)) (q (w 0x13543c28c291675 0xb2c08981270912 0x1b1c3d7829514ee 0x23dc4d980a50dba) (w 0x44156807d0a7e 0x49c16540a580a6 0x28e43d48acf1a46 0x228400382ff055a))))) (q (q (q (q (w 0xd6c4308b268153 0x23fc27f80e70152 0x1f445b8007014a 0x281404c40a580a6) (w 0x84417a87d700c2 0x1b7434e8aab13d6 0x72c09a813101c2 0x69c00384cd1366)) (q (w 0x22dc023807d009a 0x11e02980a50526 0xbfc51c89671029 0x29402388ff00fb) (w 0x328a023c00700a6 0x178c09381231d0a 0x66447f80431e32 0x1c2718c03008a))) (q (q (w 0xf1421288f71142 0x10e02380110732 0x10c4708ddf0239 0x26c12d80b5078a) (w 0x11c1cc804d04a6 0x1edc53c40438022 0xb2c3638acf1222 0x23ac2fe81cb0226)) (q (w 0x228416b80b909c6 0x10c47080110fb6 0x13402381a5055a 0x11404f887c808b) (w 0x2cfc6f3404591c2 0x18144758aa10396 0x1c08688ff05ae 0x47413a83550086)))) (q (q (q (w 0x13400880451bbe 0x7fc0854053808e 0x2fec3cc84991146 0x10c3ed863b099a) (w 0x1146ef81a705d6 0x14c023804d0022 0x138c0c980aa8023 0x10dc302896e8087)) (q (w 0x1fac46088a91192 0x92c063876e808b 0x250c38f81fb17da 0x135c1ad83571412) (w 0x1d0439f874509be 0x2a9c05589990ef6 0x10a023c5a9086e 0x11ac30b84570432))) (q (q (w 0x1d0417d897d124e 0x3b421b8aa714d2 0x2c47a81930c0a 0x13618e88da8087) (w 0x112029c11305a9 0x11600585d90bba 0x176400588950085 0x10e0038011008a)) (q (w 0x2e940c980ed008d 0x1c0228043086e 0x10e00885db0bb2 0x10c3f980b70ff5) (w 0x4400585d90bb6 0x1162ed80108087 0x1fca023c5d90021 0x2c188409980fe))))))) (q (q (q (q (q (q (w 0x10e02187e90022 0x16344cb81cd19bd 0x21d443b809f8b52 0x2a62ee8010814b) (w 0xdb447281291181 0x2ae376800b0bb6 0x2ac3f9809f10bd 0x11c376800b000e)) (q (w 0x2a605480110086 0x17742ed806f115d 0x4405488ad0fd2 0x15c05940438086) (w 0xaa44c187d30346 0x10dc10e81390016 0x10c0038437088e 0xe0c02040578022))) (q (q (w 0x2afc50185cd1cde 0x1bec38e81f10b1e 0xb840dc81ef07e6 0x22f41ad8527055a) (w 0x236404f88e30bc6 0x15c46e88db10e6 0x4007800b000e 0x10600880430bb6)) (q (w 0x163467b83150c3d 0xbfc46088e506b6 0x3c00580a5144e 0x1bb40b583090bb6) (w 0x177410e85d909f2 0x10c00880070082 0x7d42ec88b88083 0x2c45885db115e)))) (q (q (q (w 0x10600880070082 0x2c02684090065 0x16a47b588768067 0x136007800b10ee) (w 0x15e005807d00cd 0x10c020804d063a 0x10401980070022 0x22c2019c0110086)) (q (w 0x104019800b063a 0x10f401740338022 0x1f4a017c001033a 0x2b843a380831d76) (w 0x23044cb87a90f4e 0x95c2ed85dd11ca 0x2c154887711ea 0xe43ec4041845a))) (q (q (w 0x23b44648527005e 0x16a412b85db0bba 0x2c3fd887f11f6 0x1e72017c041045a) (w 0x181429389970542 0xe413987f08073 0xbc02085db055a 0xe419f402f8bb2)) (q (w 0x176401788db11c6 0x232017c00b055a 0xe5c020c2570c72 0xbe01780410fc6) (w 0x18406f80050f6d 0x3b404b814900b6 0x2392002c001033e 0x5e3f988f5002e))))) (q (q (q (q (w 0x289c3fd80051191 0x238a002c00b002e 0x143f788db067a 0x2c02385dd0bb6) (w 0x1c0088033005e 0x8cc1fe87f2800b 0x542ec86ed144e 0x1c017800509f2)) (q (w 0x1601980110016 0x1764005807f11e9 0x443a480050022 0x6ba017c273002f) (w 0x10626b8c8716de 0x44005802f0131 0x54155402f800a 0xf6447240438016))) (q (q (w 0x2c46080ed0bb6 0x217a021c04306da 0xbc02187f3175e 0x440058007002e) (w 0x1d7a002c033000a 0xae43614017835a 0x265c01a858d0576 0xbe15488750072)) (q (w 0x250c31684d5195d 0x28e43d4879d159e 0x22c01782ff0c0a 0x3c09c83a70c7a) (w 0x8742ec808d0bb6 0x20201ac04d005f 0x15c46d803989c6 0x23940058035005e)))) (q (q (q (w 0x114017831d0016 0x1c0088033000a 0x2952003c56f000b 0x6a2008c38909d2) (w 0x21c2a8827707b6 0xd04051815305e6 0xbe0d280950452 0x269a019c0fb0211)) (q (w 0x21f201ac329135a 0x21e2021c8ff0076 0x21ba022c7f5001e 0x1a023c7eb001e) (w 0x236a026c0050636 0x1341b6800b04e6 0x39b41544057800e 0x1fa4007886c80b7))) (q (q (w 0xa6c0038c0300b6 0x1402b8103009a 0x16e2ee8006801f 0x13400580050485) (w 0xd9a037c667000e 0xe344be8927132e 0x68452a87af086a 0x446d780e701de)) (q (w 0x18142d48eb909b6 0x11415484af08aa 0x1414d805b008e 0x1c02683a70002) (w 0x3c00280570206 0x2524079804c801f 0x15c00281030536 0x1ac026400f801e)))))) (q (q (q (q (q (w 0x16c003804700b6 0x116002829a8023 0x2302008c0111292 0xcea023c00b144e) (w 0x15e026801100b6 0x69c10e8a530165 0x15c513800b0fe6 0x3c008804500de)) (q (w 0x3fa007c007009a 0x39c07780350256 0x23bc03e82331bb2 0xd1414982ff0016) (w 0x3c037829b008e 0x13400380050022 0x1e697800580b6 0x3e3f8823502c1))) (q (q (w 0x17cc00387f30fde 0x178c3fd4011800a 0x44022ca65006b 0x17cc3c68927000e) (w 0x3c3f94011800a 0x3e00287ef0be6 0x2b3c156848f0019 0x1c7c3c589430f2e)) (q (w 0x3600285f30f26 0x12c42548e1d0da5 0xbec4cb858d0d5e 0x11e3c689270c0a) (w 0x303c1a1825501ad 0x11c6e486d5030e 0x10dc01e800f001a 0x4400387f50fde)))) (q (q (q (w 0x250c3cb8acf0002 0x17cc3c9871f0f16 0x9343f6400f800a 0x1c3f787eb1b92) (w 0x3e1d38005001e 0x622008c2551675 0x34c53b800d04aa 0x1c3fa87ef086e)) (q (w 0x1e5c56786e5001e 0x3812007c0050be6 0x1e5c567848f1916 0x1e4c38f878b1412) (w 0x752023c0050be6 0x3452022ca6b008a 0x1b5402240418082 0x2ab4011878d124e))) (q (q (w 0x1a3c3cb8ae10f2a 0x1c7c21b824b0d56 0x1e2c4a18c570f26 0x1163fa80050be6) (w 0x2d441a18bcf0161 0x1a3c02080450596 0x7c35586af0d62 0x92c2e0841f18ae)) (q (w 0x8c2d480470fda 0x1fd43f78e6d086e 0x2ab438f800f000e 0x2b3c5708a091286) (w 0x1e5c3c587950f26 0xe9c15685f30002 0x2fc2cb400f800a 0x2a6c49b8b510686))))) (q (q (q (q (w 0x2b3c000802309c6 0x1e2c4a1879715c2 0x1e4c38f8795155a 0x1fbc00287f50bea) (w 0x21c2007c007001e 0xb8c46440238076 0x8e01188d68083 0x1fea022cb290291)) (q (w 0x7ac59d40478076 0x6f412a84ed0246 0xab402489070596 0x2b8449389431422) (w 0x1e5c3c6878b159e 0x1400086050bde 0x1c00780470fea 0x38dc0c0818a809b))) (q (q (w 0x142f7878b1286 0xbbc1b4832a80af 0x95402b8b3b05ee 0xab416482cb052a) (w 0x1e5c56786e50f1a 0x1fd402bc0050bde 0x136003804d0fc6 0x1c002826b0fd9)) (q (w 0x3724002404d809a 0x368a026c04d00b7 0x6b43fe845b1522 0x222c1068d3d05ea) (w 0x1e2c4a1879715c2 0x8ec168406b808e 0x11cc1aa85e70fe2 0x834023806b01c2)))) (q (q (q (w 0x17c43c689111116 0x240c01a406b800a 0x17c43f9806b0fc6 0xc1c3f54035800a) (w 0x1fd41d38001006a 0x1f8c00285f50f2e 0x1c026800f008e 0xd413487ea80d7)) (q (w 0x1ac3fa83a7001e 0x1c002804d0fda 0x32c5da89d0806b 0x1ac42268f4d0b5a) (w 0xd2012c005004a 0x79435840358cce 0x278c2268295011e 0x16a45c08c570866))) (q (q (w 0x1e5c37287f50002 0x1e4c38f878b1286 0x1401a804d0bea 0x1c00780470fc6) (w 0x145f88034801f 0x1604138400f801e 0x11e2778106806b 0x136002824d1181)) (q (w 0x1d2033c06711b5 0x142f7878b1286 0xb7c316406b8002 0x250c3cb8acf127a) (w 0x1be00285f10f16 0x1d617e82470651 0x1ba03ecc4b0009 0x12037c2ff0c0a)))))))) (q (q (q (q (q (q (q (w 0x1ec0de407f8426 0x142fb8797159e 0xafc296871280f7 0x2063cb8ae10f1a) (w 0x22f2041c0231195 0x30424240878082 0x4453b408b8732 0x23608e8c7c8023)) (q (w 0x234204bc0010919 0xec45640999b92 0x172c13f40a390da 0x37c31585b50c5e) (w 0x21dc0458870814b 0x19603288708117 0x2a60028a7b1315 0x1c3f6800f0fd2))) (q (q (w 0x3c13587f2801f 0x16c00380050fda 0x143c1b08558800f 0x1d453b825503c2) (w 0x28a422083c4801f 0x9e444e805e8157 0x166c07b828b073a 0x24f40f08113004e)) (q (w 0x26c00285ed14ee 0xcd4145405f800e 0x2cc096812f0612 0x26c129808c8163) (w 0x17c44818066811b 0x85c16d4067800a 0x1e5c56781a5000e 0x370c04d87fc816b)))) (q (q (q (w 0x21c40328055020a 0x33640d384a505ea 0x18142c68aa114ca 0x17a05bc007000a) (w 0x26c12981a70156 0x235c01d80311156 0x1e345678927016e 0x1c08185f10f2e)) (q (w 0xc646788cd000a 0x15a02fcddf0119 0x17c43c5894301be 0x154058408d800a) (w 0x2c617480048157 0x62c00684330899 0x24f4091807b0c9e 0x178c020832104aa))) (q (q (w 0x17c000886d10fe 0x1e2c4a18797159e 0x3600380050be2 0x1a44ff80850081) (w 0x56c0ab80610612 0x22e4476893d0226 0x3408681b300aa 0x250c55680b101be)) (q (w 0x1e5c3c58795159e 0x17c04680050be2 0xa2a006c031000e 0x2dec096812f03a2) (w 0xc0c2d783d10166 0x347c3c68e1d05f6 0x1400085f115ee 0x181402a81b311de))))) (q (q (q (q (w 0x1c08688f50b1a 0x23400688e510ee 0x15405a400d8062 0x17bc0468873000e) (w 0x192006c005001a 0x15a018c0050bce 0xc6006803111a2 0x2b844a180df001d)) (q (w 0x1e5c3c586e5159e 0x3e11a80050be2 0x6cc02bc0ab000d 0x2c42f0887e80bf) (w 0x17c0068031001e 0x21da007c0070062 0xc4007806700be 0x9540db400f800e))) (q (q (w 0x1244838025089a 0x4302807f0026 0x1e5c5708acf11ba 0x250c3c6892712fa) (w 0x9600285ef0f16 0x48c776825d00f5 0xc8453b893d03c2 0x2b3c2f388bd004a)) (q (w 0x8d412d8797115a 0x40c46e88db0bde 0x4002800d001e 0x3e333800d800e) (w 0x1c0ab805902b5 0xa1c1b7813a804b 0xc612983990a6a 0x4e415f80210581)))) (q (q (q (w 0x99c5ea4021800e 0x37c01082f70022 0x250c03a82c904aa 0x1e2c3728acf15c2) (w 0x3c2f98d390f2e 0x14156845f0a7e 0x14fc625800e8023 0x69402b4049800a)) (q (w 0x17e2f1887e80b3 0x1f32008c0490022 0x5e42718d6b005e 0x235c268831902fa) (w 0x14fc00784f91156 0x1d1c02a80490cce 0x41400285f30f2a 0x15c0088007034a))) (q (q (w 0x460088007034a 0x1c0088031049d 0x2c8a008c0490cce 0x3c0008099091a) (w 0xbe00280110a7e 0xbc00f825308b9 0x14008853f001e 0x69410b80b2801f)) (q (w 0x2b3c003800f00aa 0x3e00285f30f2e 0x1664040841101a1 0x2bdc4068b771a3e) (w 0xab42f388cd0be2 0x1430288d108be 0x92008c05b05fe 0x2b3c03e89fb1ade)))))) (q (q (q (q (q (w 0x21c402a85f10f2e 0x14003805b0022 0x4602d824f055a 0xb9c59786a91279) (w 0x12cc2d886e5159e 0x28b468f87970f16 0xab400085f30426 0xbfc00286051696)) (q (w 0x22ec00788cf11a2 0x40a012c6670022 0x199c01280651896 0x25a012c0050022) (w 0xbe002866711a2 0x306435582051309 0x2942e585cd0c16 0x16a449989e318ae))) (q (q (w 0x944688001005e 0x1d4504878d12fa 0x1e2c4a185450dca 0x9543c988cf055a) (w 0x1e5c570800f159e 0x199c45d80050be6 0x1c4446740118022 0x440128083001e)) (q (w 0x17a008c0050cce 0x1e2c4a182c300fa 0x12012c0050be2 0x11d4012800d04d6) (w 0x37c04b40258022 0xf3c0c68dea805f 0x44c07081b70b36 0x9545a885b1015e)))) (q (q (q (w 0x138c5ea8a9b0596 0x250c00380010bda 0x21e400f87950e8e 0xab428c802510de) (w 0x1ac3c58a0910ee 0x17c43c98797159e 0x312c002800f0022 0xb84006400f800a)) (q (w 0x17c43c58475001e 0x1a006c0050022 0x36006801100b2 0x3dc08080030915) (w 0x17b40ff800702b2 0x1e5a001c00d000a 0xc007c1131a4a 0x12001c0050be2))) (q (q (w 0x364c43b4011805e 0x1f6c0068011003f 0x250c3cb8acf000e 0xa2c00285f10f16) (w 0x1c00180930112 0x85c4c588da8007 0x1e5c56780031b26 0xe002800d0be2)) (q (w 0x1e5c567806b003d 0x46002800d0be2 0x6342828b6b075d 0x55c26a837f00c2) (w 0xcc244848b02b2 0x21b410b8007080e 0x2b3c2f681ff00d6 0x1e543a38aad0f2e))))) (q (q (q (q (w 0x44002800d0be2 0x32443740118006 0x17c40008011049a 0x39aa001c003000a) (w 0x1c342368381047e 0xa6470984590a9a 0x22f439d8147040a 0xbdc1b984770d56)) (q (w 0x364c03781e70402 0xab403a8a7719b6 0x1e2c000887311ba 0x1e5c5708acf0dca) (w 0x342f8878d12fa 0xb4a001c003000a 0x3c0ab4011820a 0x342f681ff0be2))) (q (q (w 0x1c00181a7000a 0x1e5c0008280801f 0x724002800d0be2 0x56c03082930422) (w 0x4bc0d385ed03fe 0x250c14580df0d4a 0x342f887970f16 0x1c07b8101000a)) (q (w 0x24e2007c003001e 0x38424489c309aa 0xb2c089812302ae 0x17b40ff82ad0762) (w 0x2b3c43c80070002 0x1e2c4a1879715c2 0x14006800f0be2 0x1c00184f913fa)))) (q (q (q (w 0x364c46d4003801e 0x3841f5400f801a 0x336c49280af034a 0x3c00183231536) (w 0x13546138797159e 0x1c1cd812f090e 0x342f8878b1286 0x34d4006401f800a)) (q (w 0x1845e34025800a 0x3dc36a81550492 0x9c3ea828b14d6 0x9540898123034a) (w 0x2a6c4928cdb126e 0x7c01288ef09c6 0xc1918001001e 0x1e5c5708acf000e))) (q (q (w 0x342f8878b1286 0x20cc49b401f800a 0x2b3c3c5894309c6 0x9e00285f10f2e) (w 0x72c65084d514f1 0xb5c01388d9042e 0x24443cb8acf0002 0x17c43c589430f1a)) (q (w 0x7c0038005001a 0x9e26a8c04803f 0x13540898821009d 0x1e2c4a18907127a) (w 0x1e5c56782e50366 0x43400680050be2 0x2a40018007003e 0x346c9804c803f))))))) (q (q (q (q (q (q (w 0x43400785e3003e 0x2b3c001800705ca 0x1400685f10f2e 0x6400888c0801f) (w 0x4dc2528eb507ca 0x359440b83ef0caa 0x13b4273812302ee 0x241c1d88a77127a)) (q (w 0x1c000802511de 0x250c3c68927003e 0x2b3c66d82ad0f16 0x17c43cb8ae1038a) (w 0x3c3028005001a 0x12240628154801f 0x6942038033083a 0x1c007801f0006))) (q (q (w 0x130c1a3809c8023 0x4340838155053a 0x122400884ef0366 0x17c43c6801f083a) (w 0x3c2038033001a 0x85c0018005000e 0x142f88797159e 0x1462784888023)) (q (w 0x1e5c56782170022 0x82008c0050be2 0x2bc49e8123085a 0x4e41d889251536) (w 0x250c57086a5000e 0x2b3c66d82ad0f16 0x1400685f10f2e 0xc191824d1186)))) (q (q (q (w 0x1e0088005003e 0x2b4c30585ad1bf9 0x1354278862d0c5e 0x2fc47c84890002) (w 0x4471893d0226 0x1e2c4a18797159e 0x1c04381470be2 0x3400183230022)) (q (w 0x16b42cb4019800a 0x30a4316862f0c16 0x1c2010c00d0002 0x8427684e70726) (w 0x48c05f864f0df2 0x6405183b1127a 0x1e5c567801f0002 0x1e54556878b1286))) (q (q (w 0x14fc2f887930e3e 0x51c23a82ad001e 0xc8c0088007010e 0x37c002800d0006) (w 0x142f8878b1286 0x250c0a040038162 0x1e3ca8aad0f16 0x3e006829314ad)) (q (w 0x1e5c56787a1049d 0xab400280030be2 0x179c07588cc8023 0x17c43c68003001a) (w 0x4400287f7000a 0x2dbc01e82888023 0x33c0db87d50cb2 0x6f449e8b51015e))))) (q (q (q (q (w 0x41d8800f1536 0x1c7c3c589430dca 0x234408182ad0f26 0x4466d88bb028e) (w 0xc2f88797159e 0x40c6258005001a 0x146e480050006 0x270c0e48280801f)) (q (w 0x80417b86ab040a 0x22ec03a8a7703ce 0x1b9400088d100ca 0x440078cdb15c2) (w 0xc2f88797159e 0x2b3c49f8005001a 0xe00285f10f2e 0xc2b04005893a))) (q (q (w 0x1e2c02984e0801b 0x78c2be400f8b52 0x2b2008c2cf0596 0x1e5c372800101be) (w 0x662f9878b1286 0xacc27385811201 0x9c40228bc301ea 0x2b3c0008897120e)) (q (w 0x1a943028e730cfa 0x17d43c589430f2e 0x1e00385310006 0x7e70c80731ce9) (w 0x332010c00310b9 0x23a012c0031896 0xc141402f83d2 0xce00182c68063)))) (q (q (q (w 0x74a01ec00301e1 0xc2aa40498006 0x13e00183dc809b 0x3f2029c0030acd) (w 0xc18240558006 0x16600189d280af 0xe9202dc0030199 0xc189405f8006)) (q (w 0xb6001802c80c3 0x45a033c00303d9 0xc13140698006 0x1be001825e80d7) (w 0xd2a038c0030699 0xc11c40738006 0xe00182b080eb 0x28141b880470279))) (q (q (w 0x61a023c16500c2 0xf8a03dcc290302 0x2f0c0f384110566 0x225c13884e700da) (w 0x2b3c08d8b0f1756 0x1e2c4a187970cfa 0x1f62f787930e3e 0x1fe75a8e5f07bd)) (q (w 0x23fa02cc059116d 0xec01f40818dda 0x604317403f8102 0x2063c5894309c2) (w 0xcda041c0a31171 0x16b427389a50432 0x26d40f18bf3124e 0x2a3c36d86dd0522)))))) (q (q (q (q (q (w 0x181408d8d790322 0x8447940858526 0x10942528b848113 0x139c291851f0432) (w 0x18144d3890709aa 0x35ec7438258811b 0x60c148408f834e 0x19a4483808d017a)) (q (w 0x65436d86e11286 0x1f5c03b843b13d6 0x2143fc81a7011e 0x18ec3028063041e) (w 0x1de149860f0646 0x17540f38acd06cd 0x2c3c5e184ed00da 0x18145bb811b112e))) (q (q (w 0x1e4003408592fa 0x23e01088c6800f 0x1a4049c02110f9 0x25c01087f8812f) (w 0x18e0318088812f 0x55a04cc1bb11a9 0x1840d380730122 0x6c4023409180d6)) (q (w 0x21bc03487ea808f 0x28e2fc887c813b 0x1e1414681271675 0x24dc54d8d030d76) (w 0x1b94271803914ae 0x1e2c4a18797159e 0x3445f88c30be2 0x22f2052c005118e)))) (q (q (q (w 0x29605280a9800a 0x294055c00510dd 0x16e026805a814b 0x94c13e838f0241) (w 0x63446d89b10a6a 0x2540358175001e 0x16a007cc550f9e 0x1e3400788ad005a)) (q (w 0x343f7806b11b2 0x9c5f9400f8be6 0x9e03080a10226 0x242c6870f1005) (w 0x9c456835b00b6 0x73c03d80810b5a 0x1e344938911159e 0x23643c9871f1286))) (q (q (w 0x1e5c3728aab0fde 0x17cc3c5802f11b6 0x3c00682931362 0x1e2c4a180df05ba) (w 0x2605280010be6 0x17cc3cb82dd03b5 0x31bc76740098012 0x68c0ac87d70226)) (q (w 0x1ac04d817500c2 0x1fe447584e30072 0x14a007c00d11c2 0x29400788b70692) (w 0x3400488e111d6 0x12bc02688fe801f 0x2400788e1054e 0x944394009814a))))) (q (q (q (q (w 0x28c004887d009a 0x14a2004c00910e6 0x21c444488d511a2 0x13401240098012) (w 0x96054800f8bf2 0x81a013c2531861 0xacc2e9878d0e1e 0x2eac27384ed112e)) (q (w 0x250c08d837d04ce 0x1e5c5678b0f0f16 0x134471402f8be6 0x237444688d9005e) (w 0x9400680690fde 0x2452007c00f0012 0x16b427385d30566 0x1b41478d371ce6))) (q (q (w 0x46c1388bab112e 0x24443cb867d159e 0x17c43c589430f1a 0x12bc00288c6804b) (w 0x1fe40c984e313c2 0x3c47f88e100d2 0x199c010804d0012 0x3e26a8baa8013)) (q (w 0x1cc6ed817305e1 0xe60358061034e 0x1faa026c0910011 0x166440b84b3000a) (w 0x9c42c0802e80d7 0x3b2c55f402f8002 0x174c2ea84ed09ce 0x2427c88971756)))) (q (q (q (w 0x25f43cb8acf0002 0x1e2c4a1878d1222 0xdc437406d8be2 0x24342ea8896806f) (w 0x19d4339897d123e 0x2ae2039c11b028a 0x1a443c407b8b32 0x1c045f240818fea)) (q (w 0x21f403487f88123 0x26e0e38e8c812b 0xa4c196818d0119 0x6fc17c8071011b) (w 0x1e2c37289271286 0x242f887970f1a 0x1c40d382ea80e3 0xc8c307863b0012))) (q (q (w 0x2dc4120883880e3 0x3c02050c00916ee 0x163440b8b77094a 0x1c4051c8cd0536) (w 0x16c307863b0002 0x1c600680090646 0x16bc17c830107a1 0x347c57b878d1c3a)) (q (w 0x542c687eb0be2 0x1fb43f887f50ff2 0x1814000800900e2 0x22038c00d00b6) (w 0x1b944a1808d0072 0x1e5c3c582f909aa 0x42f880a116ee 0x1dc46340398012))))))))) (q (q (q (q (q (q (w 0xe402c804d000a 0x183c31d80010012 0x18ec00480a30646 0x1c4191805b0c1e) (w 0xc0432b4039801a 0x2ddc2d785ad05f2 0x205c68f8af700d6 0x1fc43fa87f90b1a)) (q (w 0x34000805b0072 0x6600c80398042 0x14a026c4490f61 0x6ac17540538032) (w 0xc8c307863b0012 0xa1402689a680b3 0x46c6208d9f0196 0x22dc0948e5b0322))) (q (q (w 0x23dc08887d700b2 0x3400288c711d6 0x265c1f080ca809b 0x250c49389a7134a) (w 0x163430286db0dba 0x23dc00288c7009a 0x4029801911d6 0x22a200cc00d0072)) (q (w 0x8400c404d800a 0x1d41928c1c8033 0x1a342e48049003a 0x1c7c32584f7184a) (w 0xc044e88911124e 0x16b43c6879305f2 0x17c457b84910b5e 0x23545bb8d1f102e)))) (q (q (q (w 0x163446888890072 0x3400c88cd00a6 0x6c1d48706803b 0x1ebc17c84051222) (w 0x39040a88051051a 0x149c6db8a0b1c8a 0x7400588cf0b52 0x233402986050b1a)) (q (w 0x76006801911a2 0xa4c01483330131 0x644668039003a 0xec43a4019801a) (w 0x16a00ec00d11da 0x20a014c5a904e2 0x16c045803700da 0x13e406f8019003a))) (q (q (w 0x9c52040398012 0x2f3c29980050082 0x16b42e982b309ce 0x225c5d585a70b5e) (w 0x2b3c000805b04e2 0x250c3c689110f2e 0x23d400e85f10f16 0xe400680090076)) (q (w 0x1e2c4a180290046 0x10c00480190be2 0x2402e80090032 0x13e400280868047) (w 0x37c000805b004a 0x8c2f8878b1286 0xfc0048019003a 0x76004801909f2))))) (q (q (q (q (w 0xac019402397e2 0x1f8c0d3806102e6 0x2ac0178009009e 0x21d42c68af705ea) (w 0x96006801d0032 0x343f8800f1809 0x11402583cc801f 0x1a644b0881703e6)) (q (w 0x2f0c159870b1cbe 0x39cc27384ed089a 0x181444b8b0f1756 0x250c3cb867d159e) (w 0x4c3ca8aad0f16 0x17cc3c6892712fa 0x1fc400288bf11ce 0x22bc006801d00d2))) (q (q (w 0x1e2c5678943001e 0x447285f30f2e 0x3401280690046 0x9e402a805e801f) (w 0x94c6ef839904de 0x4c01687e88027 0x169c00281ad0fd6 0x1a400487f31a3e)) (q (w 0x163457b82f500de 0x2302009c5f10f1a 0x9e0048015005e 0xe6460284f10175) (w 0x9c014c00904a6 0x61c2e9835e804f 0x29c08d889709ce 0x183c02680050002)))) (q (q (q (w 0x24443cb8acf1c3a 0x1e4c38f8e910f1a 0x9c3c589430c0a 0x17c4009858d15ee) (w 0x740118025001e 0x9c00288c2804f 0x940078013005e 0x22fa007c01d0046)) (q (w 0x2b3c1d38015010a 0x17d43c687970cfa 0x6400188e7003a 0x1a009c00d0012) (w 0x22bc3ca8aad0c0a 0x742fa878d124e 0x1f400680190006 0x239c0018013115e))) (q (q (w 0x3400780010032 0x377c0d3834e8007 0x2443b863b0fc6 0x377c2ff8106800f) (w 0x1a40d687f317f6 0x743078009000e 0x1f0a003c0190bda 0x1f8c4368aa3008e)) (q (w 0x340048005013a 0xf406780108027 0x128c1da8c01038e 0x1c00980690fd2) (w 0x2c1c43186d30cde 0x204002809d00f6 0x1e5c56780010032 0x24ec3ca8aad1222)))))) (q (q (q (q (q (w 0xbd4302858d1c3a 0xc4cb84a514ca 0x3c2fa878d124e 0xbc01b4007803a) (w 0x17d42c6893b0032 0x13540534011803a 0x377c0d6811d0a3a 0x4e00480151182)) (q (w 0x7a011c02f0039 0x4c0268079027e 0x183c00484f90046 0x1e54556878b1286) (w 0x18142c68e1d1276 0x1e344938997094a 0xc00080070022 0xd400e800f0bea))) (q (q (w 0x6404b4003800e 0x3401088ea800f 0x4600c8092801f 0x4e23c8c570035) (w 0x29942308ce100ad 0x249c38f870708f2 0x39043d787b31222 0x5c429385a911ee)) (q (w 0x140478605001e 0x333c009401b8042 0x28244a1875b0e3e 0x27c43ce87a30f4a) (w 0x23dc1d3801b132e 0x3c29385a90042 0x315c03f40138032 0x9ec3bb87af0f4a)))) (q (q (q (w 0xd6c01684ab0eba 0x4c45b809f1ec2 0x16a40b88005011e 0x1bc007858d0c0a) (w 0x3a2009c02111ee 0x2c3c5e181f312c2 0x9ec3858e910d2a 0x1b1c37e87770f5e)) (q (w 0x4a401684ab0966 0x22dc002808f06b6 0x23dc00980890052 0x1c008802100de) (w 0x3c2c680010c0a 0x18a003c01d0006 0x2e302887d0016 0xacc1308e5d0cb1))) (q (q (w 0x225c5e18a650ba6 0x2b3c4888927161e 0x135448387b70f5e 0x23dc25281ad0a3a) (w 0x46004811d0042 0x441cc8f6d0ea1 0x22400a8ddf011e 0x2c010809507fe)) (q (w 0x2e0048001001e 0x4cc36585bd0121 0x269c73481e7161e 0x1e408d8073089a) (w 0x23c48381290966 0x22dc00088f7000a 0x8400780950016 0x6400e8003000e))))) (q (q (w 0x10a403381d68003 0x296404d8be51592 0x2b3c48882b50946 0x43db87af0f62) (w 0x22dc002808f06b6 0x25447b83ff0016 0xc00780070042 0x192000c01d0032)) (q (w 0x400c8009000a 0x233400b801c8007 0xc46a80310132 0x4004801910e2) (w 0x667001a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h27 h28 h44 h52 h56 h58 h59 h63 h64 h78 h91 h108 h120 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2689477 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3983,(R u1 Z11 1),(R u1 Z11 1)⟩,Z990,Z1957,Z3096⟩,⟨⟨Z172,Z4079,Z172,Z172⟩,(R u56 Z1189 56),(R Z2196 u59 59),Z3447⟩,⟨(R u78 Z496 78),Z1515,Z2450,Z3656⟩,⟨(R u15 Z731 15),Z1770,(R u37 (R u21 Z2716 21) 37),Z3832⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4002,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1034,(R u101 Z1998 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u78 Z284 78),Z4097,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1219,(R u101 Z2317 101),Z3512⟩,⟨(R u27 Z522 27),(R (R (R Z1605 u79 79) u91 91) u127 127),Z2485,Z3710⟩,⟨Z797,Z1809,Z2797,Z3875⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4025,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1069 85),Z2042,Z3317⟩,⟨⟨Z400,Z4117,Z400,Z400⟩,(R (R Z1311 u28 28) u58 58),(R u78 Z2365 78),Z3569⟩,⟨(R Z587 u44 44),Z1656,Z2607,Z3759⟩,⟨(R u85 (R u65 Z868 65) 85),Z1867,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3901⟩⟩,⟨⟨⟨Z141,Z4044,Z141,Z141⟩,(R u21 Z1132 21),Z2122,Z3357⟩,⟨⟨Z459,Z4138,Z459,Z459⟩,Z1439,(R u15 Z2391 15),Z3617⟩,⟨(R (R Z643 u5 5) u14 14),Z1729,Z2675,Z3783⟩,⟨Z936,(R u101 Z1901 101),(R u122 (R u121 Z2977 121) 122),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3989,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1010 u28 28),(R u37 Z1961 37),(R u57 Z3112 57)⟩,⟨⟨Z176,Z4083,Z176,Z176⟩,Z1193,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3465⟩,⟨Z500,(R Z1525 u14 14),(R (R Z2460 u44 44) u64 64),Z3663⟩,⟨(R (R u15 Z748 15) u31 31),Z1782,(R u101 (R u85 Z2742 85) 101),Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4008,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1039,(R u56 Z2017 56),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z300,Z4103,Z300,Z300⟩,(R Z1230 u120 120),Z2332,Z3519⟩,⟨(R u27 (R u15 Z531 15) 27),(R (R (R Z1628 u28 28) u31 31) u64 64),Z2511,Z3716⟩,⟨(R u78 Z817 78),Z1819,(R u63 (R u56 Z2811 56) 63),Z3879⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4029,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1078 21),Z2050,Z3322⟩,⟨⟨Z404,Z4122,Z404,Z404⟩,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2369,Z3575⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),(R (R Z2616 u52 52) u59 59),Z3763⟩,⟨Z897,(R u37 Z1873 37),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3906⟩⟩,⟨⟨⟨Z151,Z4065,Z151,Z151⟩,(R Z1154 u31 31),(R (R Z2138 u44 44) u58 58),Z3395⟩,⟨⟨Z473,Z4143,Z473,Z473⟩,(R Z1445 u91 91),(R u63 Z2399 63),Z3632⟩,⟨(R (R Z670 u69 69) u79 79),Z1749,Z2682,Z3789⟩,⟨(R u27 Z945 27),(R u37 Z1907 37),(R u122 (R u121 Z2981 121) 122),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3994,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1015 u28 28) u52 52),(R u37 Z1972 37),Z3166⟩,⟨⟨Z181,Z4087,Z181,Z181⟩,Z1199,(R u37 Z2278 37),Z3495⟩,⟨Z509,(R u78 Z1538 78),Z2469,Z3670⟩,⟨(R u15 Z783 15),Z1788,(R u56 Z2766 56),Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4014,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2022,(R u63 (R (R Z3237 u31 31) u59 59) 63)⟩,⟨⟨Z336,Z4107,Z336,Z336⟩,(R u57 Z1245 57),Z2343,Z3525⟩,⟨(R (R Z559 u79 79) u91 91),Z1645,Z2560,Z3724⟩,⟨Z821,(R (R Z1843 u44 44) u52 52),(R u63 Z2823 63),Z3883⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4036,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1085 21),(R Z2060 u120 120),Z3328⟩,⟨⟨(R u1 Z415 1),Z4127,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R u27 Z1367 27) u31 31) u59 59),(R u78 Z2374 78),Z3589⟩,⟨Z597,(R u101 (R u65 Z1692 65) 101),Z2626,Z3769⟩,⟨Z903,(R u101 Z1889 101),(R u57 Z2926 57),Z3910⟩⟩,⟨⟨⟨Z157,Z4069,Z157,Z157⟩,(R u85 Z1159 85),(R (R Z2143 u44 44) u58 58),Z3417⟩,⟨⟨(R Z480 u14 14),Z4149,(R Z480 u14 14),(R Z480 u14 14)⟩,(R u85 Z1481 85),Z2413,Z3642⟩,⟨(R u78 Z702 78),Z1754,Z2689,Z3817⟩,⟨(R u27 Z956 27),(R u37 Z1913 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3932⟩⟩⟩,⟨⟨⟨⟨Z35,Z3998,Z35,Z35⟩,Z1026,(R u101 Z1986 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z186,Z4091,Z186,Z186⟩,Z1203,(R u37 Z2291 37),Z3506⟩,⟨(R u15 Z517 15),(R u78 Z1542 78),Z2481,Z3690⟩,⟨(R u15 Z787 15),Z1799,Z2770,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4021,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1064 85),Z2029,Z3309⟩,⟨⟨Z363,Z4112,Z363,Z363⟩,Z1293,(R Z2354 u14 14),Z3563⟩,⟨Z565,Z1650,(R Z2566 u58 58),Z3747⟩,⟨(R u21 (R u1 Z842 1) 21),Z1851,(R u56 Z2862 56),Z3895⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4040,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1111 85),(R u57 Z2074 57),Z3337⟩,⟨⟨(R u65 Z434 65),Z4133,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1434,(R u15 Z2386 15),Z3613⟩,⟨(R Z615 u108 108),Z1724,(R (R Z2642 u113 113) u123 123),Z3776⟩,⟨Z924,(R u101 Z1894 101),(R u122 (R u121 Z2973 121) 122),Z3916⟩⟩,⟨⟨⟨Z161,Z4073,Z161,Z161⟩,(R u85 Z1170 85),(R (R Z2191 u44 44) u59 59),Z3436⟩,⟨⟨Z488,Z4157,Z488,Z488⟩,Z1504,Z2435,Z3651⟩,⟨(R u78 Z720 78),Z1761,(R Z2696 u120 120),Z3828⟩,⟨Z981,(R u101 Z1935 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3984,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z992,Z1958,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z173,Z4080,Z173,Z173⟩,Z1190,Z2214,Z3449⟩,⟨(R u78 Z497 78),Z1518,(R (R Z2456 u44 44) u64 64),Z3658⟩,⟨(R u15 Z742 15),Z1771,(R u37 (R u21 Z2719 21) 37),Z3833⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4003,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1036,(R u101 Z1999 101),(R u122 Z3203 122)⟩,⟨⟨(R u78 Z287 78),Z4098,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1220,(R (R Z2325 u105 105) u125 125),Z3514⟩,⟨(R u27 (R u15 Z524 15) 27),Z1606,(R Z2486 u108 108),Z3712⟩,⟨(R u78 Z814 78),Z1811,(R Z2802 u120 120),Z3876⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4026,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1073 85),Z2044,Z3318⟩,⟨⟨Z401,Z4118,Z401,Z401⟩,(R (R Z1312 u28 28) u58 58),Z2366,Z3570⟩,⟨(R (R Z588 u28 28) u44 44),Z1657,Z2610,Z3760⟩,⟨Z883,(R Z1868 u108 108),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3903⟩⟩,⟨⟨⟨Z148,Z4045,Z148,Z148⟩,(R u21 Z1133 21),Z2124,Z3359⟩,⟨⟨Z462,Z4139,Z462,Z462⟩,Z1440,(R u63 (R u15 Z2392 15) 63),Z3618⟩,⟨(R u78 Z650 78),Z1732,Z2676,Z3784⟩,⟨(R u27 Z941 27),(R u101 (R Z1904 u69 69) 101),(R u122 (R u121 Z2978 121) 122),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3991,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1011 u28 28) u52 52),(R u37 Z1969 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z177,Z4084,Z177,Z177⟩,(R u56 Z1195 56),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3467⟩,⟨Z501,(R u78 Z1529 78),(R (R Z2461 u44 44) u64 64),Z3665⟩,⟨(R (R u15 Z749 15) u31 31),Z1784,Z2753,Z3858⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4011,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1040,(R u56 Z2019 56),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨⟨(R u15 Z305 15),Z4104,(R u15 Z305 15),(R u15 Z305 15)⟩,(R Z1231 u120 120),Z2335,Z3521⟩,⟨(R u27 Z532 27),(R (R (R Z1629 u28 28) u31 31) u64 64),Z2541,Z3718⟩,⟨(R u78 Z818 78),Z1825,(R u56 Z2813 56),Z3880⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4031,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1080 21),Z2052,Z3323⟩,⟨⟨Z405,Z4124,Z405,Z405⟩,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R u78 Z2370 78),Z3577⟩,⟨Z593,(R u37 (R u1 Z1672 1) 37),(R (R Z2618 u52 52) u59 59),Z3764⟩,⟨Z898,(R u37 Z1878 37),(R u57 Z2923 57),Z3907⟩⟩,⟨⟨⟨Z154,Z4066,Z154,Z154⟩,(R u85 Z1156 85),(R (R Z2140 u44 44) u58 58),Z3397⟩,⟨⟨Z474,Z4145,Z474,Z474⟩,(R u21 Z1452 21),(R u63 (R u15 Z2401 15) 63),Z3635⟩,⟨(R u78 Z698 78),Z1750,Z2683,Z3791⟩,⟨Z946,(R u37 Z1908 37),(R u122 (R u121 Z2982 121) 122),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3995,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1016,(R u37 Z1974 37),Z3168⟩,⟨⟨Z182,Z4088,Z182,Z182⟩,(R u56 Z1200 56),(R u37 Z2281 37),Z3500⟩,⟨Z512,Z1539,Z2471,Z3680⟩,⟨(R u15 Z784 15),Z1791,(R u56 Z2767 56),Z3862⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4017,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1060 85),(R u56 Z2023 56),Z3302⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4108,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u57 (R u27 Z1248 27) 57),Z2346,Z3540⟩,⟨(R (R Z561 u79 79) u91 91),Z1646,(R (R Z2562 u52 52) u58 58),Z3733⟩,⟨Z822,(R (R Z1844 u44 44) u52 52),(R u63 Z2824 63),Z3884⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4037,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1103 85),(R Z2061 u120 120),Z3331⟩,⟨⟨(R u1 Z417 1),Z4128,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1431,(R u78 Z2375 78),Z3591⟩,⟨Z612,(R u101 (R u65 Z1698 65) 101),Z2630,Z3773⟩,⟨Z904,(R u101 Z1890 101),(R u57 Z2927 57),Z3911⟩⟩,⟨⟨⟨Z158,Z4070,Z158,Z158⟩,(R u85 Z1166 85),(R (R Z2165 u105 105) u108 108),Z3432⟩,⟨⟨(R Z481 u14 14),Z4151,(R Z481 u14 14),(R Z481 u14 14)⟩,(R u85 Z1487 85),(R (R Z2431 u79 79) u127 127),Z3644⟩,⟨(R u78 Z715 78),Z1756,Z2693,Z3823⟩,⟨Z959,(R u101 Z1932 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3999,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1028,(R u101 Z1987 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z187,Z4092,Z187,Z187⟩,Z1213,Z2299,Z3508⟩,⟨(R u27 (R u15 Z518 15) 27),(R u78 Z1545 78),(R Z2482 u108 108),Z3703⟩,⟨Z794,Z1800,Z2771,Z3868⟩⟩,⟨⟨⟨Z87,Z4022,Z87,Z87⟩,(R u85 Z1065 85),(R u56 Z2030 56),(R (R Z3312 u120 120) u127 127)⟩,⟨⟨Z370,Z4114,Z370,Z370⟩,Z1294,Z2356,Z3564⟩,⟨Z566,Z1652,(R (R Z2567 u52 52) u58 58),Z3749⟩,⟨(R u21 (R u1 Z847 1) 21),Z1854,(R u56 Z2863 56),Z3898⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4041,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1112 85),(R u57 Z2080 57),Z3339⟩,⟨⟨(R u65 Z437 65),Z4134,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1436,(R u63 Z2388 63),Z3614⟩,⟨(R Z616 u108 108),Z1726,(R Z2643 u113 113),Z3778⟩,⟨Z930,(R u101 Z1895 101),(R u122 (R u121 Z2974 121) 122),Z3920⟩⟩,⟨⟨⟨Z162,Z4074,Z162,Z162⟩,(R u85 Z1171 85),(R (R Z2193 u44 44) u59 59),Z3437⟩,⟨⟨Z489,Z4158,Z489,Z489⟩,Z1507,Z2437,Z3652⟩,⟨(R u78 Z721 78),Z1762,(R Z2699 u120 120),Z3829⟩,⟨(R Z983 u91 91),(R u101 Z1936 101),(R u122 Z3089 122),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3987,(R u65 Z19 65),(R u65 Z19 65)⟩,Z995,(R u37 Z1959 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z174,Z4081,Z174,Z174⟩,(R u56 Z1191 56),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3460⟩,⟨(R u78 Z498 78),(R Z1521 u14 14),(R (R Z2458 u44 44) u64 64),Z3660⟩,⟨(R (R u15 Z745 15) u31 31),Z1773,(R u37 (R u21 Z2720 21) 37),Z3835⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4004,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1037,Z2011,(R Z3208 u125 125)⟩,⟨⟨(R u78 Z288 78),Z4099,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1222,Z2329,Z3515⟩,⟨(R u27 Z528 27),Z1620,(R Z2487 u108 108),Z3713⟩,⟨(R u78 Z815 78),Z1814,(R Z2803 u120 120),Z3877⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4027,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2046,Z3319⟩,⟨⟨Z402,Z4119,Z402,Z402⟩,(R (R Z1314 u28 28) u58 58),Z2367,Z3572⟩,⟨(R (R Z589 u28 28) u44 44),Z1658,Z2613,Z3761⟩,⟨Z894,(R Z1869 u108 108),(R (R u56 Z2883 56) u64 64),Z3904⟩⟩,⟨⟨⟨Z149,Z4047,Z149,Z149⟩,(R u21 Z1141 21),Z2126,Z3384⟩,⟨⟨Z463,Z4141,Z463,Z463⟩,(R Z1442 u91 91),(R u63 Z2394 63),Z3619⟩,⟨(R u78 Z651 78),Z1734,Z2677,Z3786⟩,⟨Z943,Z1905,(R u122 (R u121 Z2979 121) 122),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3992,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1013 u28 28) u52 52),(R u37 Z1970 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z178,Z4085,Z178,Z178⟩,(R u56 Z1197 56),(R (R Z2222 u105 105) u123 123),Z3488⟩,⟨(R u78 Z502 78),Z1530,Z2463,Z3666⟩,⟨Z777,Z1785,(R u56 Z2764 56),Z3859⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4012,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1041,Z2020,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨⟨(R Z323 u5 5),Z4105,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u57 (R u27 Z1239 27) 57),Z2340,Z3522⟩,⟨Z542,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2548,Z3719⟩,⟨(R u78 Z819 78),(R (R Z1839 u44 44) u52 52),(R u63 (R u56 Z2814 56) 63),Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4032,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1081 21),Z2055,Z3325⟩,⟨⟨Z406,Z4125,Z406,Z406⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u78 Z2371 78),Z3578⟩,⟨Z594,(R u37 (R u1 Z1677 1) 37),(R (R Z2619 u52 52) u59 59),Z3765⟩,⟨Z899,(R u37 Z1879 37),(R u57 Z2924 57),Z3908⟩⟩,⟨⟨⟨Z155,Z4067,Z155,Z155⟩,(R u85 Z1157 85),(R (R Z2141 u44 44) u58 58),Z3412⟩,⟨⟨Z475,Z4146,Z475,Z475⟩,(R u21 Z1456 21),(R u63 (R u15 Z2402 15) 63),Z3639⟩,⟨(R u78 Z699 78),Z1752,Z2687,Z3792⟩,⟨(R u27 Z953 27),(R u37 Z1910 37),Z3052,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3996,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1020,Z1983,Z3178⟩,⟨⟨Z184,Z4089,Z184,Z184⟩,(R u56 Z1201 56),(R u37 Z2284 37),Z3501⟩,⟨(R u15 Z513 15),(R u78 Z1540 78),Z2475,Z3686⟩,⟨(R u15 Z785 15),Z1796,(R u56 Z2768 56),Z3863⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4019,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1061 85),(R u56 Z2025 56),Z3303⟩,⟨⟨Z353,Z4109,Z353,Z353⟩,(R u57 (R u27 Z1251 27) 57),(R Z2351 u14 14),Z3545⟩,⟨(R (R Z563 u79 79) u91 91),Z1647,(R (R Z2563 u52 52) u58 58),Z3742⟩,⟨Z823,Z1845,(R (R Z2853 u120 120) u127 127),Z3885⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4038,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1108 85),(R u57 Z2067 57),Z3333⟩,⟨⟨(R u1 Z420 1),Z4130,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1432,Z2382,Z3598⟩,⟨(R Z613 u108 108),Z1712,Z2639,Z3774⟩,⟨Z906,(R u101 Z1891 101),(R u57 Z2928 57),Z3913⟩⟩,⟨⟨⟨Z159,Z4071,Z159,Z159⟩,(R u85 Z1168 85),Z2170,Z3433⟩,⟨⟨(R Z484 u14 14),Z4152,(R Z484 u14 14),(R Z484 u14 14)⟩,Z1500,(R (R Z2432 u79 79) u127 127),Z3645⟩,⟨(R u78 Z718 78),Z1758,(R Z2694 u120 120),Z3826⟩,⟨Z969,(R u101 Z1933 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4000,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1032,(R u101 Z1995 101),(R Z3182 u64 64)⟩,⟨⟨Z190,Z4093,Z190,Z190⟩,Z1214,(R u101 Z2304 101),Z3509⟩,⟨(R u15 Z519 15),(R u78 Z1546 78),(R Z2483 u108 108),Z3707⟩,⟨Z795,Z1801,Z2778,Z3873⟩⟩,⟨⟨⟨Z88,Z4023,Z88,Z88⟩,(R u85 Z1066 85),(R u56 Z2031 56),(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z378,Z4115,Z378,Z378⟩,Z1305,Z2358,Z3566⟩,⟨Z570,Z1653,(R Z2590 u113 113),Z3756⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1865 u108 108),(R u56 Z2869 56),Z3899⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4042,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,Z2086,Z3341⟩,⟨⟨(R u65 Z443 65),Z4135,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1437,(R u15 Z2389 15),Z3615⟩,⟨(R Z617 u108 108),Z1727,(R (R Z2644 u113 113) u123 123),Z3780⟩,⟨Z932,(R u101 Z1896 101),(R u122 (R u121 Z2975 121) 122),Z3921⟩⟩,⟨⟨⟨Z163,Z4076,Z163,Z163⟩,Z1182,(R (R Z2194 u44 44) u59 59),Z3439⟩,⟨⟨(R u78 Z491 78),Z4159,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1511,Z2439,Z3653⟩,⟨(R u78 Z723 78),Z1763,Z2700,Z3830⟩,⟨(R Z988 u91 91),(R u101 Z1938 101),(R u122 Z3091 122),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3988,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1001,(R u37 Z1960 37),(R u57 Z3111 57)⟩,⟨⟨Z175,Z4082,Z175,Z175⟩,(R u56 Z1192 56),(R (R Z2218 u105 105) u108 108),Z3463⟩,⟨Z499,(R Z1524 u14 14),(R Z2459 u64 64),Z3661⟩,⟨(R (R u15 Z747 15) u31 31),Z1775,(R u101 (R u85 Z2736 85) 101),Z3841⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4007,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1038,Z2016,(R u63 Z3225 63)⟩,⟨⟨(R u78 Z291 78),Z4100,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1225,Z2330,Z3517⟩,⟨(R u27 (R u15 Z529 15) 27),(R (R Z1627 u28 28) u31 31),(R u57 Z2490 57),Z3715⟩,⟨(R u78 Z816 78),Z1818,Z2806,Z3878⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4028,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1077 21),Z2048,Z3321⟩,⟨⟨Z403,Z4121,Z403,Z403⟩,(R Z1335 u89 89),(R u78 Z2368 78),Z3574⟩,⟨(R (R Z590 u28 28) u44 44),Z1659,(R (R Z2615 u52 52) u59 59),Z3762⟩,⟨Z896,(R Z1870 u108 108),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3905⟩⟩,⟨⟨⟨Z150,Z4048,Z150,Z150⟩,(R u21 Z1142 21),Z2135,Z3385⟩,⟨⟨Z469,Z4142,Z469,Z469⟩,(R Z1444 u91 91),(R u63 (R u15 Z2398 15) 63),Z3620⟩,⟨(R u78 Z654 78),Z1735,Z2681,Z3787⟩,⟨(R u27 Z944 27),(R u37 Z1906 37),(R u122 (R u121 Z2980 121) 122),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3993,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1014 u28 28) u52 52),(R u37 Z1971 37),Z3158⟩,⟨⟨Z180,Z4086,Z180,Z180⟩,(R u56 Z1198 56),Z2276,Z3491⟩,⟨(R u78 Z503 78),(R u78 Z1536 78),Z2464,Z3668⟩,⟨(R u15 Z782 15),Z1787,(R u56 Z2765 56),Z3860⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4013,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1050 21),(R u56 Z2021 56),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z333,Z4106,Z333,Z333⟩,(R u57 Z1242 57),Z2341,Z3524⟩,⟨Z547,(R (R Z1632 u28 28) u64 64),Z2551,Z3722⟩,⟨Z820,(R (R Z1842 u44 44) u52 52),(R u63 (R u56 Z2815 56) 63),Z3882⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4035,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1083 21),(R Z2058 u120 120),Z3327⟩,⟨⟨(R u1 Z408 1),Z4126,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R u78 Z2373 78),Z3579⟩,⟨Z596,(R u37 (R u1 Z1678 1) 37),(R Z2620 u59 59),Z3767⟩,⟨Z901,(R u37 (R Z1888 u5 5) 37),(R u57 Z2925 57),Z3909⟩⟩,⟨⟨⟨Z156,Z4068,Z156,Z156⟩,(R u85 Z1158 85),(R Z2142 u58 58),Z3415⟩,⟨⟨Z479,Z4148,Z479,Z479⟩,(R Z1470 u31 31),Z2409,Z3641⟩,⟨(R u78 Z700 78),Z1753,Z2688,Z3816⟩,⟨(R u27 Z954 27),(R u37 Z1911 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3931⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3997,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1022,(R u101 Z1985 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z185,Z4090,Z185,Z185⟩,(R u56 Z1202 56),(R u37 Z2287 37),Z3505⟩,⟨(R u27 Z515 27),Z1541,Z2476,Z3689⟩,⟨(R u15 Z786 15),Z1797,(R u56 Z2769 56),Z3864⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4020,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1062 85),(R u56 Z2028 56),Z3306⟩,⟨⟨Z359,Z4111,Z359,Z359⟩,Z1288,(R Z2353 u14 14),Z3546⟩,⟨(R (R Z564 u79 79) u91 91),Z1649,(R (R Z2565 u52 52) u58 58),Z3746⟩,⟨(R u21 (R u1 Z836 1) 21),Z1850,(R (R Z2856 u120 120) u127 127),Z3886⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4039,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1109 85),(R u57 Z2070 57),Z3335⟩,⟨⟨(R u1 Z421 1),Z4131,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1433,(R u63 Z2385 63),Z3604⟩,⟨(R Z614 u108 108),Z1723,(R (R Z2641 u113 113) u123 123),Z3775⟩,⟨Z923,(R u101 Z1892 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3915⟩⟩,⟨⟨⟨Z160,Z4072,Z160,Z160⟩,(R u85 Z1169 85),Z2183,Z3434⟩,⟨⟨(R u78 Z486 78),Z4156,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1501,(R (R Z2433 u79 79) u127 127),Z3649⟩,⟨(R u78 Z719 78),Z1759,(R Z2695 u120 120),Z3827⟩,⟨Z972,(R u101 Z1934 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4001,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1033,(R u101 Z1996 101),(R Z3183 u58 58)⟩,⟨⟨Z247,Z4094,Z247,Z247⟩,Z1216,(R u101 Z2311 101),Z3510⟩,⟨(R u27 Z520 27),Z1548,(R Z2484 u108 108),Z3708⟩,⟨Z796,Z1808,Z2796,Z3874⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4024,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1068 85),Z2033,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z379,Z4116,Z379,Z379⟩,(R (R Z1310 u28 28) u58 58),(R u78 Z2359 78),Z3568⟩,⟨Z576,Z1655,Z2594,Z3758⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1866 u108 108),(R u56 Z2875 56),Z3900⟩⟩,⟨⟨⟨Z139,Z4043,Z139,Z139⟩,(R u21 Z1130 21),Z2117,Z3352⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4136,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1438,(R u63 Z2390 63),Z3616⟩,⟨Z618,Z1728,(R (R Z2646 u113 113) u123 123),Z3782⟩,⟨Z934,(R u101 Z1898 101),(R u122 (R u121 Z2976 121) 122),Z3922⟩⟩,⟨⟨⟨Z164,Z4077,Z164,Z164⟩,Z1187,(R (R Z2195 u44 44) u59 59),Z3445⟩,⟨⟨(R u78 Z492 78),Z4165,(R u78 Z492 78),(R u78 Z492 78)⟩,Z1513,Z2444,Z3654⟩,⟨(R u15 Z725 15),Z1765,(R u37 (R u21 Z2710 21) 37),Z3831⟩,⟨Z989,(R u101 Z1941 101),(R u122 Z3093 122),Z3982⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
