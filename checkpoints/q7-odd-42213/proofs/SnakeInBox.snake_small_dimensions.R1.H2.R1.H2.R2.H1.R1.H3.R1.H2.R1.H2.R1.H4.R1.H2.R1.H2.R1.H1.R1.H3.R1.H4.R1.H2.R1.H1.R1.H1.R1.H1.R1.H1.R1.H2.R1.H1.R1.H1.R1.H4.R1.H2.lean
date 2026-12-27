import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2550970 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 565315) (lf 141304224555201) (lf 9518817198302440767492)) (node (lf 14295408773) (lf 14027432133) (lf 3424585) (lf 14295408773)) (node (lf 88859811120685952352403462) (lf 53332555767885) (lf 105562780467216) (lf 88859811120685952352403462)) (node (lf 132504104607913) (lf 128108474212521) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 1543577607) (lf 117111478853765) (lf 3547567) (lf 1543577607)) (node (lf 87970997764232) (lf 1712209) (lf 3473751) (lf 87970997764232)) (node (lf 1044931881915957384) (lf 123710025195735) (lf 125356540198966) (lf 1044931881915957384)) (node (lf 1396149973036711958) (lf 132507057823949) (lf 1396149973036711958) (lf 1396149973036711958))) (node (node (lf 9740061023700435124228) (lf 118210990497927) (lf 3457321) (lf 9740061023700435124228)) (node (lf 1581217) (lf 132506252353741) (lf 3359079) (lf 1581217)) (node (lf 4228243495) (lf 1013431976714698912) (lf 2064451) (lf 4228243495)) (node (lf 139101174472891) (lf 8892402629997261095088) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 927837190414786694) (lf 1044949476249747592) (lf 3473719) (lf 927837190414786694)) (node (lf 55528088969221) (lf 120960574849172) (lf 3539313) (lf 55528088969221)) (node (lf 62126769446957) (lf 1612349146650951718) (lf 131956697071716) (lf 62126769446957)) (node (lf 12953575599) (lf 1876181) (lf 12953575599) (lf 12953575599)))) (node (node (node (lf 1597575) (lf 1614019) (lf 1157563658807279808) (lf 1597575)) (node (lf 47832446984199) (lf 1695823) (lf 3244363) (lf 47832446984199)) (node (lf 6715398561535624495238) (lf 139103053766869) (lf 14228414548) (lf 6715398561535624495238)) (node (lf 3959873587) (lf 136904835670185) (lf 3959873587) (lf 3959873587))) (node (node (lf 4764917767) (lf 47834058006599) (lf 3211543) (lf 4764917767)) (node (lf 10738630792) (lf 53331750395977) (lf 3375457) (lf 10738630792)) (node (lf 1053944579064430754) (lf 15101321423) (lf 16912924726) (lf 1053944579064430754)) (node (lf 12282282134) (lf 7584211023) (lf 12282282134) (lf 12282282134))) (node (node (lf 13490004103) (lf 8486430125394151096454) (lf 3195179) (lf 13490004103)) (node (lf 12953329809) (lf 8855446076609906966728) (lf 3506535) (lf 12953329809)) (node (lf 12819226791) (lf 6913040483) (lf 15772319828) (lf 12819226791)) (node (lf 1564735) (lf 1007667) (lf 1564735) (lf 1564735))) (node (node (lf 7674638256168252833928) (lf 1695949) (lf 3408193) (lf 7674638256168252833928)) (node (lf 125905692598437) (lf 1540282755446358038) (lf 3252619) (lf 125905692598437)) (node (lf 62126769446929) (lf 130857454854310) (lf 131956831289446) (lf 62126769446929)) (node (lf 1441187619047702576) (lf 8255135803) (lf 1441187619047702576) (lf 1441187619047702576)))) (node (node (node (lf 4630585349) (lf 55531042054213) (lf 3227907) (lf 4630585349)) (node (lf 14429642899) (lf 100949364644900102929432590) (lf 3375445) (lf 14429642899)) (node (lf 26940786663433) (lf 1826911) (lf 2064419) (lf 26940786663433)) (node (lf 33538661720085) (lf 876643) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 13355786375) (lf 56629748359175) (lf 3178789) (lf 13355786375)) (node (lf 14966841505) (lf 62127843385361) (lf 3514795) (lf 14966841505)) (node (lf 7315365933) (lf 53332689952801) (lf 12885778496) (lf 7315365933)) (node (lf 12819325083) (lf 1076488969238724782) (lf 12819325083) (lf 12819325083))) (node (node (lf 11342585993) (lf 1477224663142154308) (lf 3375413) (lf 11342585993)) (node (lf 319523) (lf 5704933395) (lf 3342701) (lf 319523)) (node (lf 8781505959783715618958) (lf 1603340847750594596) (lf 16644751446) (lf 8781505959783715618958)) (node (lf 4362592311) (lf 1666398938913718322) (lf 4362592311) (lf 4362592311))) (node (node (lf 1220629) (lf 1794255) (lf 3547567) (lf 1220629)) (node (lf 1368103) (lf 14899929238) (lf 3416479) (lf 1368103)) (node (lf 106114751783057) (lf 136905372803303) (lf 2031723) (lf 106114751783057)) (node (lf 1441187618913386528) (lf 210014909087806) (lf 1441187618913386528) (lf 1441187618913386528)))) (node (node (node (lf 10000343173) (lf 97926090784102505085681668) (lf 3326211) (lf 10000343173)) (node (lf 12282159239) (lf 14966972615) (lf 3539285) (lf 12282159239)) (node (lf 1333091880732491784) (lf 6510338135) (lf 16644472884) (lf 1333091880732491784)) (node (lf 11363464594523139899412) (lf 62129722662989) (lf 11363464594523139899412) (lf 11363464594523139899412))) (node (node (lf 13356032135) (lf 98531217821735768159698950) (lf 3309863) (lf 13356032135)) (node (lf 4362346513) (lf 132506252353743) (lf 3391845) (lf 4362346513)) (node (lf 15906349229) (lf 1585320401457250336) (lf 14228676692) (lf 15906349229)) (node (lf 35738221977645) (lf 1657386792662171696) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 9731956871) (lf 1477224663142137864) (lf 3522869) (lf 9731956871)) (node (lf 1351717) (lf 1531274456545771540) (lf 3441009) (lf 1351717)) (node (lf 62125695688745) (lf 1892455) (lf 131956428636256) (lf 62125695688745)) (node (lf 106115691405495) (lf 2039989) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 46732801122309) (lf 7315529805) (lf 3293511) (lf 46732801122309)) (node (lf 56628540153895) (lf 122060556427418) (lf 3441023) (lf 56628540153895)) (node (lf 132503030833321) (lf 136905372803301) (lf 16644964464) (lf 132503030833321)) (node (lf 869299194305052832) (lf 141304224751841) (lf 869299194305052832) (lf 869299194305052832))))) (node (node (node (node (lf 1106053) (lf 581699) (lf 141303956250849) (lf 1106053)) (node (lf 954862087049461892) (lf 14832771277) (lf 3457353) (lf 954862087049461892)) (node (lf 100617059377319) (lf 6510321749) (lf 16644177936) (lf 100617059377319)) (node (lf 3691421747) (lf 136905372803273) (lf 3691421747) (lf 3691421747))) (node (node (lf 2617319431) (lf 125907571875973) (lf 3383707) (lf 2617319431)) (node (lf 10738647188) (lf 53331750412361) (lf 3490135) (lf 10738647188)) (node (lf 1044931881915941000) (lf 15101321435) (lf 126456051843126) (lf 1044931881915941000)) (node (lf 1396146124410372118) (lf 132507057627309) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 9740205138888510980100) (lf 127008023109831) (lf 3506473) (lf 9740205138888510980100)) (node (lf 1843361) (lf 123709085556881) (lf 3408231) (lf 1843361)) (node (lf 7449600047) (lf 1153045214564941984) (lf 2064579) (lf 7449600047)) (node (lf 106115557138605) (lf 9445818463007429755056) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 114908697059465) (lf 1044949476249731208) (lf 3506487) (lf 114908697059465)) (node (lf 55528894341157) (lf 1761367) (lf 3359091) (lf 55528894341157)) (node (lf 35737416572945) (lf 128108608413863) (lf 16644866148) (lf 35737416572945)) (node (lf 12819325111) (lf 17181909224) (lf 12819325111) (lf 12819325111)))) (node (node (node (lf 1597587) (lf 1630403) (lf 3162371) (lf 1597587)) (node (lf 1252047976952643590) (lf 7449731143) (lf 3293515) (lf 1252047976952643590)) (node (lf 8486285992611741450374) (lf 123709890928845) (lf 14362632278) (lf 8486285992611741450374)) (node (lf 3691405331) (lf 9150666052579048063176) (lf 3691405331) (lf 3691405331))) (node (node (lf 4765048839) (lf 56630151028807) (lf 3277079) (lf 4765048839)) (node (lf 119859250946194) (lf 62128917192781) (lf 3408225) (lf 119859250946194)) (node (lf 4094042157) (lf 14967070935) (lf 116561118134336) (lf 4094042157)) (node (lf 4228358203) (lf 7584210991) (lf 4228358203) (lf 4228358203))) (node (node (lf 9731907717) (lf 8486466157489704943750) (lf 3244331) (lf 9731907717)) (node (lf 15100813457) (lf 8855378520966094717072) (lf 3539303) (lf 15100813457)) (node (lf 11745419407) (lf 106993846205060452603936802) (lf 16644735060) (lf 11745419407)) (node (lf 35738356244535) (lf 811091) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 1543675923) (lf 1679555) (lf 3440961) (lf 1543675923)) (node (lf 125905424130181) (lf 1540278906820018198) (lf 3449251) (lf 125905424130181)) (node (lf 106114751783081) (lf 127558852591782) (lf 16644882534) (lf 106114751783081)) (node (lf 1441187619047702560) (lf 1153060608667254972) (lf 1441187619047702560) (lf 1441187619047702560)))) (node (node (node (lf 2483200005) (lf 46734143692805) (lf 3252619) (lf 2483200005)) (node (lf 1237127) (lf 14027448519) (lf 3391829) (lf 1237127)) (node (lf 1333091880732508196) (lf 53332690034775) (lf 2064547) (lf 1333091880732508196)) (node (lf 1387141674136125476) (lf 1007723) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 13355835527) (lf 56630687948871) (lf 3227941) (lf 13355835527)) (node (lf 999887088542466190) (lf 62128917192721) (lf 3539297) (lf 999887088542466190)) (node (lf 11879686309) (lf 1585320401457348688) (lf 131954281152576) (lf 11879686309)) (node (lf 1548349) (lf 1974385) (lf 1548349) (lf 1548349))) (node (node (lf 13490069641) (lf 12101424440460528091144) (lf 3391797) (lf 13490069641)) (node (lf 811043) (lf 6107586579) (lf 3285391) (lf 811043)) (node (lf 1450033) (lf 1603336999258325028) (lf 16913186902) (lf 1450033)) (node (lf 4362592303) (lf 2072825) (lf 4362592303) (lf 4362592303))) (node (node (lf 3556941843) (lf 1794243) (lf 3178821) (lf 3556941843)) (node (lf 30239724216359) (lf 14430027926) (lf 3359103) (lf 30239724216359)) (node (lf 132504104607919) (lf 136904835915977) (lf 2031851) (lf 132504104607919)) (node (lf 141300197744801) (lf 210014908956734) (lf 141300197744801) (lf 141300197744801)))) (node (node (node (lf 11074084997) (lf 97926681079912863791333380) (lf 3350935) (lf 11074084997)) (node (lf 14429642887) (lf 16040714439) (lf 3359063) (lf 14429642887)) (node (lf 792726454291169416) (lf 6510338127) (lf 16912908340) (lf 792726454291169416)) (node (lf 1387141674136010772) (lf 62129722662957) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 1122313) (lf 118211393167559) (lf 3375401) (lf 1122313)) (node (lf 6509830161) (lf 123709085573265) (lf 3457381) (lf 6509830161)) (node (lf 3288719399) (lf 1585320401323032608) (lf 14362894422) (lf 3288719399)) (node (lf 4362575925) (lf 1657386792661942320) (lf 4362575925) (lf 4362575925))) (node (node (lf 11745239183) (lf 1044949476249747652) (lf 3359031) (lf 11745239183)) (node (lf 29140078370853) (lf 1531270608053633044) (lf 3457393) (lf 29140078370853)) (node (lf 35737416605737) (lf 1612349146651181126) (lf 16644833376) (lf 35737416605737)) (node (lf 12953575611) (lf 2072805) (lf 12953575611) (lf 12953575611))) (node (node (lf 12147925139) (lf 6241755205) (lf 3342663) (lf 12147925139)) (node (lf 56627600613383) (lf 1810525) (lf 3473791) (lf 56627600613383)) (node (lf 106114751766673) (lf 132506789388489) (lf 16913399920) (lf 106114751766673)) (node (lf 1153027620231151776) (lf 141304224751809) (lf 1153027620231151776) (lf 1153027620231151776))))) (node (node (node (node (lf 1597573) (lf 680003) (lf 141303956250817) (lf 1597573)) (node (lf 1237015) (lf 14027432077) (lf 3490121) (lf 1237015)) (node (lf 127005875314855) (lf 123709890978005) (lf 16912613392) (lf 127005875314855)) (node (lf 3959857203) (lf 136905372803241) (lf 3959857203) (lf 3959857203))) (node (node (lf 4764803079) (lf 8412670172895966150788) (lf 3178761) (lf 4764803079)) (node (lf 10067542152) (lf 62127843434569) (lf 3539287) (lf 10067542152)) (node (lf 10994736881380318609442) (lf 123710025162959) (lf 131953610063926) (lf 10994736881380318609442)) (node (lf 104465886920854) (lf 1957999) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 9731907719) (lf 127008023044231) (lf 3522857) (lf 9731907719)) (node (lf 12953329809) (lf 132506252353737) (lf 3424615) (lf 12953329809)) (node (lf 11879702695) (lf 1153045214564843680) (lf 16644636744) (lf 11879702695)) (node (lf 139101174472885) (lf 1007715) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 6493974569610265067656) (lf 745551) (lf 3522871) (lf 6493974569610265067656)) (node (lf 55528894275589) (lf 52232641372183) (lf 3391859) (lf 55528894275589)) (node (lf 62126769446953) (lf 131407143297191) (lf 16913301604) (lf 62126769446953)) (node (lf 12819292335) (lf 1007707) (lf 12819292335) (lf 12819292335)))) (node (node (node (lf 873787397950718084) (lf 1613893) (lf 3187075) (lf 873787397950718084)) (node (lf 1237139) (lf 5302181903) (lf 3342667) (lf 1237139)) (node (lf 8486322024707295297670) (lf 139103322218701) (lf 2031651) (lf 8486322024707295297670)) (node (lf 1482805) (lf 893035) (lf 1482805) (lf 1482805))) (node (node (lf 10134560903) (lf 56630687899719) (lf 3490077) (lf 10134560903)) (node (lf 10478164998020239933460) (lf 62128917192777) (lf 3440993) (lf 10478164998020239933460)) (node (lf 7315267629) (lf 14967038159) (lf 123158187999296) (lf 7315267629)) (node (lf 8254890043) (lf 7449927759) (lf 8254890043) (lf 8254890043))) (node (node (lf 11342520453) (lf 1646665) (lf 3309867) (lf 11342520453)) (node (lf 15101075617) (lf 5839167571) (lf 3178861) (lf 15101075617)) (node (lf 16040452263) (lf 1876069) (lf 16913170516) (lf 16040452263)) (node (lf 4362592315) (lf 811059) (lf 4362592315) (lf 4362592315))) (node (node (lf 10134659219) (lf 1794253) (lf 3506497) (lf 10134659219)) (node (lf 6641602578041397330052) (lf 14899929286) (lf 3187075) (lf 6641602578041397330052)) (node (lf 97318524493969) (lf 136904835916005) (lf 16913317990) (lf 97318524493969)) (node (lf 11806208975238779502624) (lf 7449862207) (lf 11806208975238779502624) (lf 11806208975238779502624)))) (node (node (node (lf 4630683653) (lf 55531042086981) (lf 3260675) (lf 4630683653)) (node (lf 1499287) (lf 14966989007) (lf 3473749) (lf 1499287)) (node (lf 1333088032240467976) (lf 6510338139) (lf 16644374568) (lf 1333088032240467976)) (node (lf 1387141674136125460) (lf 1958123) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 11208417415) (lf 56630687883271) (lf 3211559) (lf 11208417415)) (node (lf 999903581619536014) (lf 123709085573321) (lf 3342691) (lf 999903581619536014)) (node (lf 11611185293) (lf 1585320401457348640) (lf 16644571200) (lf 11611185293)) (node (lf 35738222026805) (lf 62129856946225) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 13490266249) (lf 1477220814650114056) (lf 3473717) (lf 13490266249)) (node (lf 1351843) (lf 1744981) (lf 3375473) (lf 1351843)) (node (lf 35737416622121) (lf 1603340847750348836) (lf 125359358771296) (lf 35737416622121)) (node (lf 4228341815) (lf 2040037) (lf 4228341815) (lf 4228341815))) (node (node (lf 46732801122323) (lf 1053962173398220994) (lf 3227973) (lf 46732801122323)) (node (lf 56628003282983) (lf 14832853147) (lf 3383707) (lf 56628003282983)) (node (lf 106114751766697) (lf 136904835915945) (lf 2064491) (lf 106114751766697)) (node (lf 141300197728433) (lf 210014103650366) (lf 141300197728433) (lf 141300197728433)))) (node (node (node (lf 13221568645) (lf 117111747322053) (lf 3416479) (lf 13221568645)) (node (lf 14429905047) (lf 13893165199) (lf 3408215) (lf 14429905047)) (node (lf 1044931881915957412) (lf 6376087639) (lf 105565330604086) (lf 1044931881915957412)) (node (lf 1499191) (lf 13429734148749316948012) (lf 1499191) (lf 1499191))) (node (node (lf 40134925950983) (lf 127007486189767) (lf 3408169) (lf 40134925950983)) (node (lf 6510092321) (lf 123709085556937) (lf 3506533) (lf 6510092321)) (node (lf 4228259887) (lf 123710025212113) (lf 2031683) (lf 4228259887)) (node (lf 4094074925) (lf 1657386792527724592) (lf 4094074925) (lf 4094074925))) (node (node (lf 13892722831) (lf 936859236700815496) (lf 3408183) (lf 13892722831)) (node (lf 29139809902597) (lf 1531274456545656852) (lf 3482023) (lf 29139809902597)) (node (lf 26941055115281) (lf 1612349146651181094) (lf 16913268832) (lf 26941055115281)) (node (lf 106115691372719) (lf 2072789) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 14295408787) (lf 7315497029) (lf 3375433) (lf 14295408787)) (node (lf 56628540137479) (lf 53332555817045) (lf 3506559) (lf 56628540137479)) (node (lf 132504104607917) (lf 136904835899593) (lf 2064632) (lf 132504104607917)) (node (lf 1153027620231053472) (lf 141304224686305) (lf 1153027620231053472) (lf 1153027620231053472))))) (node (node (node (node (lf 1204359) (lf 811075) (lf 141303956119745) (lf 1204359)) (node (lf 47832446984211) (lf 14832738501) (lf 3162443) (lf 47832446984211)) (node (lf 127004935774343) (lf 139103322218715) (lf 12215148598) (lf 127004935774343)) (node (lf 3557187603) (lf 132506789159081) (lf 3557187603) (lf 3557187603))) (node (node (lf 2617434119) (lf 1630279) (lf 3293449) (lf 2617434119)) (node (lf 10738647176) (lf 62128917192783) (lf 3318163) (lf 10738647176)) (node (lf 1433773) (lf 15101321431) (lf 16644489270) (lf 1433773)) (node (lf 12752183446) (lf 7584211047) (lf 12752183446) (lf 12752183446))) (node (node (lf 11342520455) (lf 7896134315035445444742) (lf 3162411) (lf 11342520455)) (node (lf 15101075617) (lf 123709085524113) (lf 3457383) (lf 15101075617)) (node (lf 16040468655) (lf 1153045214430625952) (lf 16913072200) (lf 16040468655)) (node (lf 139101174472877) (lf 1007699) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 7674638256168252850312) (lf 12175328519692063703106) (lf 3375425) (lf 7674638256168252850312)) (node (lf 88255274378863047984037892) (lf 1540282755446358086) (lf 3539315) (lf 88255274378863047984037892)) (node (lf 62125695639569) (lf 130857454854342) (lf 15435915366) (lf 62125695639569)) (node (lf 1581121) (lf 1007675) (lf 1581121) (lf 1581121)))) (node (node (node (lf 1409359877) (lf 46734412161093) (lf 3195139) (lf 1409359877)) (node (lf 12282159251) (lf 7449731087) (lf 3359055) (lf 12282159251)) (node (lf 1384489) (lf 139103053717709) (lf 2031779) (lf 1384489)) (node (lf 29140480991253) (lf 909419) (lf 29140480991253) (lf 29140480991253))) (node (node (lf 11208302727) (lf 47833655336967) (lf 3522845) (lf 11208302727)) (node (lf 10478164998020239884300) (lf 53331750363153) (lf 3490145) (lf 10478164998020239884300)) (node (lf 3020201997) (lf 1843297) (lf 126456722931776) (lf 3020201997)) (node (lf 4228341787) (lf 1080995317913600174) (lf 4228341787) (lf 4228341787))) (node (node (lf 13490004101) (lf 40136939708425) (lf 3326251) (lf 13490004101)) (node (lf 303139) (lf 6107603027) (lf 3309933) (lf 303139)) (node (lf 16040583343) (lf 1603340847750594628) (lf 15772336214) (lf 16040583343)) (node (lf 35738356211759) (lf 679987) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 10403111059) (lf 1695939) (lf 3522881) (lf 10403111059)) (node (lf 8412526040113556504708) (lf 122060220711062) (lf 3219847) (lf 8412526040113556504708)) (node (lf 132503030849705) (lf 128108608659625) (lf 16107044971) (lf 132503030849705)) (node (lf 1441187619047604256) (lf 210014909087838) (lf 1441187619047604256) (lf 1441187619047604256)))) (node (node (node (lf 4630814725) (lf 55531042021381) (lf 3293443) (lf 4630814725)) (node (lf 1761431) (lf 16040730831) (lf 3490133) (lf 1761431)) (node (lf 1333091880732508168) (lf 53332690001999) (lf 16912810024) (lf 1333091880732508168)) (node (lf 1387137825643986964) (lf 1941613) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 13355901063) (lf 98530627489893313900199942) (lf 3227943) (lf 13355901063)) (node (lf 1318945) (lf 132505178595529) (lf 3375461) (lf 1318945)) (node (lf 15906218149) (lf 12986944728738600452128) (lf 16913006656) (lf 15906218149)) (node (lf 4094124085) (lf 1657386792662171728) (lf 4094124085) (lf 4094124085))) (node (node (lf 7379454313395251101828) (lf 1477224663142154248) (lf 3506485) (lf 7379454313395251101828)) (node (lf 1368227) (lf 1531274456545771588) (lf 3408241) (lf 1368227)) (node (lf 26941189333009) (lf 1062977070777794724) (lf 126458870415456) (lf 26941189333009)) (node (lf 4228309039) (lf 2040021) (lf 4228309039) (lf 4228309039))) (node (node (lf 5704687637) (lf 1679437) (lf 3162439) (lf 5704687637)) (node (lf 30239321546759) (lf 14967070875) (lf 3408255) (lf 30239321546759)) (node (lf 97318390276241) (lf 128108608430249) (lf 2064619) (lf 97318390276241)) (node (lf 141300197728417) (lf 1720442135247568958) (lf 141300197728417) (lf 141300197728417)))) (node (node (node (lf 13221666949) (lf 125907840344261) (lf 3514795) (lf 13221666949)) (node (lf 14429905047) (lf 16040845519) (lf 3424599) (lf 14429905047)) (node (lf 1044928033423917192) (lf 6376054863) (lf 123157516910646) (lf 1044928033423917192)) (node (lf 1396149973036711974) (lf 13429720636300764741676) (lf 1396149973036711974) (lf 1396149973036711974))) (node (node (lf 40134926016521) (lf 127008023060679) (lf 3424553) (lf 40134926016521)) (node (lf 1319057) (lf 132505178579145) (lf 3539301) (lf 1319057)) (node (lf 7449485359) (lf 1153045214564942032) (lf 2031811) (lf 7449485359)) (node (lf 106115557187765) (lf 141303419363505) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 13892706439) (lf 1044945627757707400) (lf 3424567) (lf 13892706439)) (node (lf 55528894308389) (lf 121510330671253) (lf 3506545) (lf 55528894308389)) (node (lf 62125695672361) (lf 1612345298024710182) (lf 126459138850916) (lf 62125695672361)) (node (lf 12953575607) (lf 2072757) (lf 12953575607) (lf 12953575607))) (node (node (lf 12147925125) (lf 7315628109) (lf 3408201) (lf 12147925125)) (node (lf 88859811084653856798556166) (lf 6241869909) (lf 3539327) (lf 88859811084653856798556166)) (node (lf 106114751733905) (lf 136904835899561) (lf 106114751733905) (lf 106114751733905)) (node (lf 1153027620096835744) (lf 141304224686273) (lf 1153027620096835744) (lf 1153027620096835744))))))
set_option maxRecDepth 65536 in
private def p2550970 : Prog := (q (q (q (q (q (q (q (q (q (w 0xba22bfc22d05cd 0xf1c1f94581859a 0x161627884b88b07 0x13d424d458789ae) (w 0x116a2c5c47d0b13 0x3cc0cf458d89ea 0x112c073812503ae 0x104420684130862)) (q (w 0xfc2218c0010816 0xf240d0458f874e 0x164e16682d88b23 0xbba279c4f509e5) (w 0xfda2cac3250476 0xf7c2be4597878a 0xfe4296459987b2 0x101c29b43f987f6))) (q (q (w 0x29a1fcc3f90aba 0x784094459b8186 0x30405341db83b6 0x167e1e9851a8b3b) (w 0x13d424845a18a32 0x165c1ad45a38936 0x169627884688b2f 0xf422d3c5a305b5)) (q (w 0xcda271c42309c6 0x12822d4c41d0956 0xf8a2d5c4c709ba 0xf2c1a945ad8712) (w 0x16c627884928b5f 0x12c425745b38956 0x16962d28452895f 0xbca2dac4af066d)))) (q (q (q (w 0x16a424945b7847e 0x16e600781968b53 0x125c20f8457032d 0x16f619382f08b77) (w 0x16fe17383c707dd 0x124c20e84ab0675 0x170e2c684668b83 0x4a2214c4290115)) (q (w 0x87417045c582ea 0x172622d819e8b8f 0x167a2e5c3c907dd 0x107c216459f87b2) (w 0xf4c1ee854a883f 0x1134253848a885b 0x14622e6c12504ce 0x16fa2e7c3df07a6))) (q (q (w 0x69a146c28d051e 0x106c227428f8392 0xf341a9444f824a 0x17461d383f48b7f) (w 0xa0612f828104c1 0x322e9c4f108a5 0x115a29fc50f0a7e 0xb6a2eac4970962)) (q (w 0x175e0c185bb8b76 0xb6c25d84dd0929 0x16940f845d986a6 0x17062e082dc8bb7) (w 0xfaa2eec4b1092d 0xc9c17743eb872e 0x178627a84c08bbf 0xcfa2f1c0c10141))))) (q (q (q (q (w 0xf3c16d45e5861a 0x113622681248bcf 0x141a2f4c29b0761 0x7aa283c0d70352) (w 0x176c0cd45eb8b86 0x7aa2f6c0df02ca 0x107423485ef83a2 0x10760c1819508a6)) (q (w 0x17c605b803b0151 0x67a2f9c053014d 0x17ac0cf45f583a2 0x6ec0c185eb83a2) (w 0x13c421e45f7817a 0x1c405245f988a6 0x11aa2fec0850bf7 0xb9a2ffc43f09d6))) (q (q (w 0x108c24d86018632 0x18161e781948c07 0xb9c27c84eb093d 0x181e2758480893f) (w 0x13ac22f4609895a 0x13a4208445f89f2 0x10fa305c0010896 0x64a21fc4d909d6)) (q (w 0x13a424444d98306 0x180e30184908c1b 0x183e24984f108fd 0x67a2e4c4230b91) (w 0x60c0cf4611879a 0x185606f83528c27 0x128a20cc41b0831 0x118e231841b8962)))) (q (q (q (w 0x184a30bc0df0225 0x1dc16c461983a2 0x1876248861b8606 0xd52211c49b0846) (w 0xd8c1f1461f81be 0x188e16682e68c43 0x654312c5a503d5 0x118e23181a28c4f)) (q (w 0x18a622184b10909 0x2315c21105ad 0x94a208c4130822 0xb62129c2dd0c1e) (w 0x1112209c2cd0c06 0x108423244458842 0x180e156825688cb 0x49222cc42108b1))) (q (q (w 0x112c092460b8c16 0x122624482668897 0x136a0dfc1bf0251 0x182412844db89ba) (w 0x84412846098676 0x18be0b286168c5b 0x114c24985e7032d 0xef421084e08c63)) (q (w 0x137424143bd88de 0x120e30782da8843 0xcd2319c3030665 0xc0416b46358606) (w 0x103420580008c6f 0x167c06f85648817 0xc0c209440d87aa 0x110626e84408827)))))) (q (q (q (q (q (w 0xbaa300c2cd0c01 0x37c08a463988c6 0x104e03b84128c77 0x18fe2a6863d8aa6) (w 0xec038830304a5 0x15ec05380a3055a 0x17c2129c40503e6 0x18c419c863b00e2)) (q (w 0x12c427884ad0886 0x1204242847f09d6 0xd5219cc21104a2 0x125c1cb84b1097a) (w 0x160c0a982db0782 0x13c421e84f70226 0xce415080770c62 0x103410882530812))) (q (q (w 0x151c28b85650622 0xf540e482f10a9a 0x3c404e81a707a6 0xcbc1b28363044e) (w 0x1802129c1050b3e 0xc6419c4397893a 0x13b4266839d055a 0x99c0c984870262)) (q (w 0xd5417e8301079a 0x124c25c82d70c2a 0x8441cb84f108a6 0x145c2b282cd081a) (w 0x15042ba85530a8e 0xa241e983d50a9a 0x89c0788253048e 0x167c08280390416)))) (q (q (q (w 0x18fa129c36307c6 0x167c113823f07a6 0x94e1eb825307ae 0x19c03282850591) (w 0xce627a843a8513 0x17dc29b436388b6 0x110e04b82f0872f 0x10141cb44538622)) (q (w 0xe5e07882ad0af6 0x120427584ad0c65 0x151c11383970c5a 0xf542b283d70a9a) (w 0x8fc22983d30a52 0x18f4310859f04a6 0x167c1e983d70a9a 0x18940c94253844e))) (q (q (w 0x6fe0e181be872f 0x12da21fc43f022d 0x2540d3445389ea 0xbac1e5835a88b7) (w 0x7ec0b881be8903 0x16c033448583fa 0x12b61d383ee892f 0x96225cc4eb09f1)) (q (w 0xc9417644bd8c1e 0x16042d182d889ef 0xd8425884c88b47 0x13c426144a38946) (w 0xdc01c81a88963 0x17de14d83ae8be3 0x952310c3cb06bd 0x524085458b8b16))))) (q (q (q (q (w 0xbcc0d481a70be2 0x161c1dc45f1813a 0x18961d3835a8b0f 0x128e1d384a305cd) (w 0xd1a318c3c506b5 0x1312319c30d057a 0x5f40ed44b98972 0x131a31dc1fb03fe)) (q (w 0x12c424944c789ba 0x12c619383448927 0x141e2f8809d0a0d 0x17c615c83250689) (w 0x12ea19cc3390981 0x6405144bb89ba 0xdc41f14019814e 0x7f226ec4030983))) (q (q (w 0x70c0df81db028a 0x7fc0bd81da8c7b 0x16c0a8463f83f6 0x6fc31e81db02e2) (w 0x4a20a8c63f0386 0x7fc0ec81dd02fa 0x114c24d41c383f6 0x8b410882eb06a6)) (q (w 0xac412c44538692 0x106620c80008937 0x95231ec34906b9 0x7240d246418906) (w 0x11c4237464381e2 0x6940a580b488df 0x5140d2414b83ca 0x8b41a4835e828b)))) (q (q (q (w 0x14140b3857a8c8b 0x31c0ed81fc8c8f 0x131627584c4818f 0x13ae0e381c10251) (w 0x5160ee814503f9 0x28a2d1c2cd0b45 0x183423a4649812a 0x159223ac21b04ce)) (q (w 0xec2306c5470422 0x82c12543b1872a 0x92610582488497 0x892123c20b048d) (w 0x35c08442098412 0x43606b810c8213 0xeba085c0d70215 0x3540764225872a))) (q (q (w 0x35606a80ee81db 0x1032077c3950bd1 0xe542fb43af87a6 0xe7e1c6839e872b) (w 0x4021cec38d0739 0x34407f410181a2 0x3fe100821a81a3 0x8e210dc203046d)) (q (w 0x80410c42378406 0x8e61c8834a8433 0x18fa073c0cf01cd 0xc7c146434b818a) (w 0x5460628150851b 0x10c21c8c19d0a0d 0x105c00040cf819e 0x103e2078000881b))))))) (q (q (q (q (q (q (w 0x492000c4150001 0x11240924415888e 0x105e2438266824b 0x99a218c48b04cd) (w 0x123c1484267891a 0x8e625a82388523 0xf42223c4e507a1 0x13d414843d189ce)) (q (w 0x111e27884468523 0x11da217c471085d 0x13b420a444989da 0x105e2768416882b) (w 0x492207c4ef081d 0x13a4219412589de 0x10de27484368867 0x109a000c4d30001))) (q (q (w 0x129c23c4427894e 0x1036253840c88e3 0x32218c4a70861 0x82c006426f84de) (w 0x9ae135800c8417 0x32139c2730019 0x150c00644778a72 0x3629d800c88f3)) (q (w 0x9d2005c00b04e9 0x2413a4005800a 0x34e06982388013 0x11e211cc50908ed) (w 0x142c00642758a26 0x37c2df8192801b 0x61c0c2860a88ef 0x11e60cd819501ba)))) (q (q (q (w 0x11de2e9858508ed 0x14004800b0a7d 0x23c29f44878ae6 0xfc08c408f8132) (w 0x122e1e983af0a8e 0xcfa246c4650341 0x176c0c942b98572 0x123e0ee81fc867f)) (q (w 0x96210cc4730431 0x179c0ca44a7855a 0x182a25ac5d30b62 0x4a2269c0f501f6) (w 0x99a0b8c17b02e2 0x18f20bdc2a70556 0x5940f842a781f2 0x15cc0b885028557))) (q (q (w 0x133c1cf41718a1e 0x62c0d044cf8862 0x139e0ef81a689cb 0xcd2274c527013e) (w 0x18f2276c2fd062a 0xcac24344ef874e 0xd2431244f1865a 0x4f409f83f089eb)) (q (w 0x4f409f83f48a0f 0x105c266839c8a13 0x7540cf4417871a 0x14e6096839c8a17) (w 0xd7a285c1890a15 0x4ec31e453b8052 0x9c29d413f827e 0xd3e1a4834e8a77))))) (q (q (q (q (w 0x9fe13d827f06a9 0xe3429c844f09a1 0xe4c1c783ee8a7f 0x150e00981148727) (w 0x16fe113831105dd 0x82a2edc3e707e1 0x2400645e78016 0x362a7800b000a)) (q (w 0xd7a08bc5ff022d 0x3e41a482a70516 0x17a611382ee8a9f 0xade15b82bf090d) (w 0x10c22fbc4650995 0x12222ffc31b062a 0x10ea312c31b062a 0x53c0df45c98b92))) (q (q (w 0x3141a58151090a 0x5f40b98128818b 0x8ec12085e6829f 0x119c2c681a082a3) (w 0x8ec19682ec82fb 0xd9c0a68108837f 0x16cc16e410986d6 0x98400e825a865b)) (q (w 0x96e104825a803b 0xcd4130c5b305b1 0x179e016825c890b 0xf8a31fc13f03dd) (w 0x18d21c1c383080a 0xad41a24635817a 0xa64125464b8652 0x20c00380568c9b)))) (q (q (q (w 0x13ac0a7848e8c9f 0x16f20a7c1c30382 0xbc05241c3812e 0x274178448f8352) (w 0x53e1ff814e8b7b 0xbca025c04b0151 0xa641244651813a 0x29a329c2f305e2)) (q (w 0x11405f86558126 0x102c23980fe8caf 0x11ce310857e81ff 0x188602d82a100cd) (w 0x19661b3825306d1 0x196232dc1e508b5 0xea41f7436d86da 0x8a414682908cbb))) (q (q (w 0xa3627985890752 0x1202148c5ab06b5 0x95a1d4c5890bc2 0x84416e448188fa) (w 0x19861a483508cbf 0x682331c1830329 0x131c1af466583a2 0xf4c2a0466788c2)) (q (w 0x19ae06183428cd3 0x65231ac3190c69 0xbdc1a145d58baa 0x2f42f742f585ea) (w 0x17be150834085ef 0x652336c03b04a9 0x304051466f80ee 0x7600e825a8ce3)))))) (q (q (q (q (q (w 0x12fa12dc48d0949 0x3040fd448d88b2 0xbc414c82f28ce7 0x19d606680a28533) (w 0xf8a33bc17d03d5 0xdc1784407880e 0xd4179403785da 0xde61bc83e28cf3)) (q (w 0xb6a33dc1db03f1 0x60c33245d58baa 0x19a6334853c8ccb 0xeea33ec38507c5) (w 0x19e41b5467f82ca 0x4261b9823f0212 0xbc233cc0bd03d5 0x41408f46818656))) (q (q (w 0x1a1602480a68d07 0x10e2247c099091d 0x63c2234427884e 0x1a1e08281a8831f) (w 0x29a328c0310ca1 0x30c051468980aa 0x1400582388d17 0x89211cc5490012)) (q (w 0x5ac2e24147828e 0x7c16f820882d7 0x7540eb85cc803f 0x1d403c84188413) (w 0x2ae0d880aa85bf 0x6c615a82bd0011 0x2ca2a4c0950349 0xb3422940ab8156)))) (q (q (q (w 0x1716108835288a7 0x29a346c09f0351 0xf4c28646518ca2 0x118e23182e88a1b) (w 0x30433d468f8632 0xda414d82468cf7 0xa6e22c8192848f 0xcca1b4c1b307d5)) (q (w 0x8b420943eb8632 0x143628685108d23 0xd1a0b6c16d092d 0xf942234497852a) (w 0x1446202867c888f 0x2a233ec1bb0335 0x2442db4693809a 0x17ee01d85fa8d2b))) (q (q (w 0x34a34bc4b90959 0xa1c00f40d3840e 0x81e0038652803f 0xa32143c38d099d) (w 0x99a146c2a5063e 0x1852152c2fd0602 0x63c16d42fd8692 0x1ac29d860a831f)) (q (w 0x65c0c9813d0356 0x116430981a30226 0x3e40c18465088a 0x4ac0c9413d8a1a) (w 0x111422c813d0226 0x44a095c0f90306 0x3e409f81430b92 0x1ac206413d854e))))) (q (q (q (q (w 0xd4c0d180150a76 0x174c2c2858d032e 0x19a40c1843d0876 0x143407c80df0692) (w 0x11642dc812a802b 0x14e2035c6690306 0xd4c1a8827d076a 0x454089806b097e)) (q (w 0x113420a84cd002a 0x60c09e834901f2 0x1434153838f01be 0xfa416983d0802b) (w 0x4f613e84168257 0xf4420582cf0431 0x5409e83e90256 0x93c13e83b5025a))) (q (q (w 0x1ac25f835306a2 0xa9c1c7854f0cd2 0xd7c08a80250226 0x4ae286834901f2) (w 0xb3410884bd05ad 0x3fe28680fe827b 0x18ac16d82df0549 0x12341a9413f8a1a)) (q (w 0x18441ae41ab832e 0x9f6116835a8433 0xc04142a78692 0x8b41754083800e) (w 0x21c0c581a285a7 0x12e03f804a8317 0x197203fc4970685 0x4b4143435b878e)))) (q (q (q (w 0x7a21afc3b70776 0x5f60e8818302fa 0x6840cf80270115 0xd401c82ee8117) (w 0xb401882ee806b 0xf9418e83ee8063 0xed62868478871f 0x102a1e8c50d09a5)) (q (w 0x143400043e98a1a 0x102e286840e8003 0x1042207c50d0831 0x143420644118a1a) (w 0x1066286844c881b 0x112a226c50d089d 0x143420a444b8a1a 0x4962868124882b))) (q (q (w 0x14fa227c50d0b99 0x143410444798a1a 0xb7e28682de8413 0x3421e1c2a10785) (w 0x1062068c40d0872 0x3c42774439881a 0xe1c2b5811b0af2 0xf02246c37700aa)) (q (w 0x109209bc1370266 0xab41dd43e987d2 0x12f62078266892f 0x133e151822904a1) (w 0x472269c0df032d 0xdaa00dc1210036 0x1222083c107048a 0x19ba189c3170626)))))))) (q (q (q (q (q (q (q (w 0x83c25e43178376 0x88404082e08913 0x15cc1e985768103 0x29c03680a88443) (w 0xb8607c861280db 0xf8a25ec5e906c1 0x4c400a437d86fa 0x60c170819303aa)) (q (w 0x10ec2f0858d0ba6 0x37c21e858506a2 0x2740d240158692 0x13be00a81128263) (w 0x1ee03d808d0145 0x166a286c09d014d 0x130a29cc055012a 0x6e422644b5896a))) (q (q (w 0x16940f444c3836a 0x3e406f84ee8a77 0x14fe207847a89df 0x11ca205c40b0851) (w 0xfa40214429845a 0x6ec14d84fe87d3 0x11ce04b82ee8537 0x10a62c485e10851)) (q (w 0x18f201cc0390491 0x48a19cc6170672 0x17742c9454f81b2 0x15ce03b819508ae) (w 0xfaa2bbc22d09e9 0x6ec19f43eb855a 0xe64227433f81be 0x127c25645a58736)))) (q (q (q (w 0xf2c262827c893f 0xe9c256849f09f2 0x114053427d845a 0x16e606f8192893f) (w 0x153a019c0330491 0x92612c83530076 0xd4a20ac4150999 0x176a070c0e1042e)) (q (w 0x5940f444cd839a 0x74c0e684188a9f 0x1736318858e8b93 0xd7220bc4ed082d) (w 0xe9c25684ed878a 0x5040a1835c8bb7 0x22c000842a8287 0x22e07b840c8003))) (q (q (w 0x37c1a4806b0229 0xd7602a859c80d7 0x186a215c2110b5d 0x11642d88317079e) (w 0x17a603c84108b5f 0x45408c813b0201 0xae01581148c17 0x19f2308c1d107e1)) (q (w 0x3d4227461581be 0x6b427146178466 0x176c32185d0835b 0x77406b812889c7) (w 0x8840d381a903b2 0x150e007854281af 0x66a0abc1570895 0x99a31ec0db0372))))) (q (q (q (q (w 0xfd41f9828b07ca 0xfce04280a28517 0x33a321c1df03f5 0x33e06f818301b6) (w 0x57e0af81590895 0x4520abc15d02ad 0x112c0ab813b07d2 0xf4408986690822)) (q (w 0x9ec07f415d8cd2 0xaa1e8c2d905b6 0x8408a402b804a 0x8601582eb004e) (w 0xd82015c18502b9 0x57607c82e107da 0x1a2a1b0c0f906c1 0x21c272465d812a))) (q (q (w 0x4a6110812889cb 0x18ea0edc22103b5 0x8841a5463b8442 0x31e11080c68697) (w 0x12275c22109d5 0x88400440058442 0x2e110800a8013 0x53a062c2210189)) (q (w 0x8840a8414f8442 0x5ae110816a82a3 0x19ea0d8c2210361 0x142c0ab42218442) (w 0x19a420883e90222 0x55e0c481ac8223 0x236051808d04e9 0x9d20c4c1cf0831)))) (q (q (q (w 0x6c400281ad8016 0x7f20d8c2bd056a 0x3a409142b582d6 0x2ac05a43e98442) (w 0x6b202fc09300be 0x1062055c0050012 0xbaa0d6c1b50372 0xd241a942eb845e)) (q (w 0xbae04482ea86a7 0x142e0f281e30251 0x64e0dc80e30325 0x4a2337c6890a8d) (w 0x24c05041d983b2 0x5d40ed4093808e 0x31a050c67303fe 0x2840e381c102d6))) (q (q (w 0x7740ec40c78802 0x766109848882d7 0x15220eec3ab07e1 0x30c33741ff8a16) (w 0x1542cd44898aba 0x111e06984468a93 0x31a0a7c0c1029d 0x162c17340c78186)) (q (w 0x35408e458b845a 0x103c223466f8036 0x111e109821103b2 0x16ae16985ab0c89) (w 0x91e1ba824706d5 0x98233dc5990b41 0x98616686350606 0x18c2249c49309e9)))))) (q (q (q (q (q (w 0x100c1f14631874e 0x24c0464635870a 0x1044189408d8186 0xc4e02382468127) (w 0x18aa208c49305b5 0x72433944938b66 0x19f6078811e8ce7 0x4cc123800301a9)) (q (w 0x16ac06c867c8007 0x48206ac2cd08a6 0x146a001c11f0006 0x11f4267411f8b32) (w 0x4416d4121851a 0x131c27e85968267 0xeb417384a10836 0xd5a123c233063e))) (q (q (w 0x352146c3a1043e 0x8b42b2860d0cda 0x151c16984a10842 0x16c40c740d5859a) (w 0xb341698453093a 0x1a1a0c7c3490422 0x3942eb4357812a 0x41418980028743)) (q (w 0x63c2b6800386ea 0x63e0c682e3049a 0x63e0c785390a8d 0x122410884b5054d) (w 0x214343856d074e 0xcbc2948077031e 0x30c349808c831f 0x4ec10b80d0811b)))) (q (q (q (w 0x163c16d81e9004e 0x11a42fa81a109ca 0x174c2c684f30bba 0x1c40ca845108ae) (w 0x63c0c181d1011a 0x3462a0810f059a 0x177416d85390c19 0xb3403b819508ae)) (q (w 0x85c0b08438831f 0xb6c0f480270276 0x11a42fa81a109ca 0x115c2e9858d0bba) (w 0x234038819508a2 0xf9c0c7852903a2 0x19ec16680d10792 0x23633d81bb0a82))) (q (q (w 0x97c13182930495 0x100c046857a81a3 0xc5a046c5650afa 0x4ee0d0845d0ba6) (w 0x15f20c7c18303a2 0x236046824b87aa 0x3ac111868301a1 0x1541c0808f0132)) (q (w 0x414322856a811f 0x1dc13040d181e2 0x1572111c67b01d7 0x19ec046826181d6) (w 0x8442d3857e811b 0xea424042a7859a 0x15f2189c3a7045a 0x14da1d4c08d07f2))))) (q (q (q (q (w 0x9409f408d811a 0x159409084a704a2 0x12742d882cd0c1a 0xab412684a10842) (w 0x2142118580827f 0xc6433d83ad859a 0xf1414843c98752 0xa4613e822d0afe)) (q (w 0x69a211c3a70632 0x108c2a3868903e6 0x10142bd86870ada 0xe7c1f3841483e7) (w 0xedc1f7812d0a12 0xfac1d28301092e 0x12a427e834d06da 0x162420d813f09b6))) (q (q (w 0x15b415683190942 0xb5a09fc2cd0846 0xccc25585b1088e 0xbac04382290606) (w 0x108c09f858105ce 0xc6433482cd055a 0xd742a3413f8306 0xf240f98529027e)) (q (w 0xea433d82cd0af6 0x2362be808d080a 0x140c30d82af0b51 0xcca0f9c0b70192) (w 0x15f2114c2d90b66 0x1dc20842af8c6a 0x151c116860d059a 0x15941ba856d0b5a)))) (q (q (q (w 0x1752175c3e306fe 0xbac2bd43018376 0xabc2be808d0cf6 0xe1ea8002855f) (w 0x14dc15782230ab9 0x1c401d8640855f 0xbae0668675014e 0xb4a124c3c30491)) (q (w 0xbac26480850836 0x1594306822d0aee 0x15ec1ba837f0ada 0x151c1668635080e) (w 0xc348856c85d7 0x16b42a3818d05c6 0xec04285e28007 0xa9c2c580d500e2))) (q (q (w 0x151c108834d059a 0x4e41e2824881ab 0x7f40e481db07ee 0x108425d80c10142) (w 0x186c248849509e6 0x3542b68659074a 0x144c16683850302 0x844175855d0632)) (q (w 0x159206ac5ad0a8e 0x15ec06a813987aa 0x15740018529027e 0x19ec2d6854705d6) (w 0xe2be82af011a 0x15aa046c0770cf5 0x17842bb80d58d0e 0x25403b82db0922))))))) (q (q (q (q (q (q (w 0x4fe2bc8211059a 0x4fa0c0c4b90ba1 0xc33d855b07fa 0x17ec2c5413f8a8a) (w 0xc6410882cd054e 0xa9e1ab856a8493 0x4fc2a280950492 0x8441668300827f)) (q (w 0x100429a808d0306 0x926001867b0ab6 0xec0388483094d 0x3041d6859d0146) (w 0x14d41ff8579059a 0x924108831901d6 0xc33d813f0a4e 0x3ac29a413f8a8a))) (q (q (w 0xabe1ed85628493 0x21409d42eb8006 0xd5e075855a8277 0x152209fc13f05d5) (w 0x149c0c181d10276 0x19ec20085350a72 0x88c2ad413b8006 0xacc1dd42eb8276)) (q (w 0x4d4246812286bb 0x1a40b684eb0442 0x2ec150850302fe 0x178425583350666) (w 0x186c18184910b62 0xc33d82cd0182 0x156c18c80550a1e 0x1a609d82eb0a6a)))) (q (q (q (w 0x23c09ac18f0a4d 0x14d42a482e3010a 0x5c16d408f8802 0x174c2d8819707a2) (w 0x23c124855a802f 0x13ac1f4413b8ac6 0xa84281817f02da 0x30419a83330176)) (q (w 0x186c18185b10956 0x23c2ad83190276 0xb3403485630702 0x15428780030cf6) (w 0xef40f44069827e 0x4ee10b83a0811f 0x156a09fc25b0b01 0x5b629a84010632))) (q (q (w 0x12442c482d3054d 0xb342a2821105b6 0xf340cc418f8a72 0x63c2ad42498bb2) (w 0x63e33d8135011a 0x96e183830d090d 0x143c063c0c70a69 0x140c0bb81fe854f)) (q (w 0x46c0a981ed0172 0x7240dd824901b2 0x34412a81a50076 0x11bc22c85e10842) (w 0xb6c24c8491092a 0xb3434485450422 0x1dc17280850a1e 0x121a068c55b054e))))) (q (q (q (q (w 0x18cc1a1864b060e 0xc0410881538a8a 0x30c06885270306 0x156c153818f00ee) (w 0x1a4001867b059a 0x8d431c40d18622 0xc64068417781fa 0x63e29c854481a3)) (q (w 0x199416d85270422 0x129424e84650b62 0x7b633d82cd0b02 0x7fe2ad86330a89) (w 0x156c068808d03d9 0x156c2878003018e 0xb9c11680d483db 0x84416d84910b12))) (q (q (w 0x356042818f059a 0x63e3258323090d 0x13cc207828b0c45 0x114410a82170b12) (w 0x21c0dd83170baa 0x149c0c181d10112 0x14f433d82cd01aa 0x2340f6855b01a2)) (q (w 0x143c001855b018e 0x31e0e58188811b 0x71c0e081db0569 0x88c29a80c10142) (w 0x1a42878003011a 0x54a034c003055e 0x4fa046c55b0186 0x63a050c18303a2)))) (q (q (q (w 0x30c2a2808d03fe 0xf4c001408d8ab6 0xe9c14840d180d2 0x34e20780d281ab) (w 0x85c09fc5e10255 0x540cb81ab08a2 0x54e0c180df0692 0x442067c0dd019d)) (q (w 0x5408a812b0bee 0x3e40c180df09de 0x5de04481768313 0x16242f0815d05cd) (w 0x8442dd415d8b1a 0x55c067418f81be 0x55e24c849108ca 0x72e22b85dd0c35))) (q (q (w 0x65c06e80d302ad 0x60c24c8459032a 0x55e0e5819681a7 0x72e07b822f0c71) (w 0x115c08885dd0265 0x33c0cb8113022a 0x117421e82e103aa 0x3e40c18669002e)) (q (w 0x21427140cf82a6 0x16242f084f305d2 0x124c19941118c3a 0x12dc222813e8227) (w 0xd2406f8351097e 0x1dc0ab41338306 0x21c03b80ce827f 0x17620abc17708c6)))))) (q (q (q (q (q (w 0x63e0c781d5879a 0x182c08c843702bd 0x37c108818e82bf 0x76610081d8831f) (w 0x156a0f6c077031d 0x145406f8183027e 0x7fe1e982cd00d2 0x168c014808701a5)) (q (w 0x1dc30d83030826 0x3dc2314029859a 0x19a401440d38112 0xf4c034851502da) (w 0xa6200855b03fe 0xb3406f8183027d 0x7fe0608642827f 0x71c0b583ad034d))) (q (q (w 0x149c18c850f03fe 0xf4c0348515027e 0x5ae1ef8518827f 0x7ca09fc3d3027e) (w 0x7b404641f38606 0xb3409f83df0a32 0x4fe1e980690a2a 0xaba10ac0950289)) (q (w 0xf4c01483d3027e 0x4fe0ef845a8053 0xa61e980290a4e 0x173a111c50f03b5) (w 0xa61e985710052 0x4aa0ffc1ff0a4d 0x161422084c701c2 0x37c1a4845d08c2)))) (q (q (q (w 0x19cc17040e18306 0x1a428a82af01c2 0xa40b581ff0ae2 0x60c0ab416b87a6) (w 0x1a428a82cd01f2 0x44429341578ae2 0x10042ad82cd02ae 0x176a088c3ff0af2)) (q (w 0x173a0abc5e109e6 0xf4c0b5816d0222 0x16340c541118052 0x5dc0ca80cf08a2) (w 0x33e16680f90306 0x33c29380c10429 0x15c4034851500ee 0x143c27581b30052))) (q (q (w 0xf4c08881c50a32 0xccc0298620819f 0x16c405d84ab0a06 0x156c181861b090a) (w 0x10040b681f503ee 0x14642758077019e 0xf4c166850f0a8a 0x7ca067c111038a)) (q (w 0xb34066855b0632 0x5b603485148223 0x11f40a2815d0a4d 0xac41898257010a) (w 0x5cc0b88579007e 0x8b4166822303fa 0x13ac0b685190222 0x5ac0e381c1038a))))) (q (q (q (q (w 0x143c2b880cf0052 0x108c2ad411187a6 0x4441ff84010af2 0x33c01483d3059a) (w 0x3ac014c3d30a6a 0x3ae1fe8356819f 0xa2046c0cf0119 0xf4c28c808d01d6)) (q (w 0x3ae16681ec811b 0xaba088c451062d 0x18f41da40eb81d6 0x14540758518828b) (w 0x1982046c08d07a6 0x142c0d340eb8b0e 0x5ae04a80a682bb 0x7a4079840d0359))) (q (q (w 0x11a430c84e50042 0x174c2c685890882 0x7440cb845108aa 0x37c16681830276) (w 0x65c0c3802a8277 0x184a015c43b08a2 0x73c079862f06c6 0x10f424e802082db)) (q (w 0x5c60dd80288043 0x61e07d82350945 0x19fc1dc8279050d 0x70622c863c832b) (w 0x116426d863d0329 0x6560b28499092a 0x180a0e2c183062d 0x1724047403d807a)))) (q (q (q (w 0x1382047c431050e 0x5941dd808f0382 0x10c2138100811f 0xb6c0f4821703a6) (w 0x11a4010862f0232 0x115c2e984410bba 0x17b40cd80b908aa 0x37c1ac82cd0376)) (q (w 0x15c429e81650276 0x146404685790a2a 0x66a010c02907a6 0x8415740438a76) (w 0x133430b402187a6 0x178427984f5071e 0xe6c1cc82170056 0xce407585d901f6))) (q (q (w 0x15c416680df0692 0x146401481650a7a 0x842b583a70a2a 0xae04683d30af2) (w 0xb9c1c782330329 0xe9c248858909e6 0x10c06e84748277 0x14c2814043848e)) (q (w 0x89c15080b904ba 0x11a4173867f03e2 0x11542e9858909b6 0x10c0e9814508a2) (w 0xb64106827b05fe 0xb340c3813b05b6 0x15140b2853d0ae2 0x23a021c3a70052))))))))) (q (q (q (q (q (q (q (q (w 0xb6413d82fb0bde 0xc740ca80c305b6 0x5c40218311063e 0x842b583a70056) (w 0x15c416680cf0ab6 0x15e428c85150a7a 0x1dc014808d07a6 0xaba010c3d30a32)) (q (w 0x145401082cd031e 0x72a010c3d30a32 0xdec14640298112 0x10e09684788057) (w 0x17a044c20101fd 0xe342d24007800e 0x23606f812a80bf 0x1a047c2030515))) (q (q (w 0xe4c047400784e2 0x1784220808c811f 0x15c40348020819f 0x972010c3df07a6) (w 0x6b200fc0a9003e 0x1a60b6862f0116 0x82045c4db08c1 0xdaa010c67b00ee)) (q (w 0x21433240a9844e 0x10d4011810081ff 0x6d40dc8141024a 0x57c0c281968047) (w 0x19a080c459088a 0x17602e80b5052a 0x496184830f090d 0x4ae0db81bd0831)))) (q (q (q (w 0x184a096c19103d1 0x66a079c1d701e6 0xec03881190bf2 0x16e209dc0a70146) (w 0x5160dd81418a76 0x111422c854309a5 0x37c0998661097e 0x199a099c0f90306)) (q (w 0x57e31c81a30796 0x1ae22280f900d5 0x7ba0b6c17309d5 0x3520aac1d302aa) (w 0x55a06ac27d078e 0x2f41cb417181f2 0xc6406a41738376 0x60c0e8817281ab))) (q (q (w 0x63e05e833e830f 0x16da0c3c0df030d 0xf3c2ec4191813a 0x65606f82110356) (w 0xfd201cc0390349 0x69417881c90622 0x15c41e985748337 0x6b630282d88347)) (q (w 0x4da0dcc37306cd 0x49c13482bf0762 0x1574201857a826f 0x63e0b2818e8383) (w 0x16ea0e5c3d30a99 0x19aa0e7c0dd0426 0xbb20e9c321060e 0x8e20ebc3250476))))) (q (q (q (q (w 0x198a006c00d0042 0xc9c1a141ed80ee 0x110a0f9c401019a 0x33425841f5867a) (w 0x7d40f940cd8802 0x71c0ed40cd819a 0xbcc12981a8838f 0x42c041848e83b7)) (q (w 0x18d40d381a90292 0x143c1e9851283e7 0x1d403c800083eb 0x1d42f440018306) (w 0x7fe196833283ef 0x60c22880cf08a9 0x80e1418342819f 0x177a10ac3050685))) (q (q (w 0x25c1794223812e 0x8da119c1f50416 0x53411242358892 0x320a6c36b06ce) (w 0x9bc119827507ba 0x360fa827304d6 0xda112c325006d 0x50c31f40378642)) (q (w 0x8f400e41438692 0x10ac16b401d86e6 0x57a119c5b10b0a 0xbb20afc0f9045a) (w 0x13da116c367053e 0x100c1bc42398486 0x12cc2d784aa847b 0x54411d8004848f)))) (q (q (q (w 0x9a414b801c82a3 0x189200ec1b9029a 0x131410c41b98866 0xfc427f84f908ca) (w 0x8ee20284c08433 0xf8a093c1270cdd 0x13cc2e6424986e6 0x167212ac3a70bc2)) (q (w 0x16443084257812e 0x9a6107863684bb 0x94412c8025046d 0xc6c1518332846f) (w 0x91612282f284df 0x116403b86050c35 0x9ce25585b10966 0xb6c16c827b0111))) (q (q (w 0x98e15f82628113 0x8b213cc32b0885 0x264328422d8486 0x2360c1808c8487) (w 0x73a119c2110465 0x19a400041cf80f2 0x16002800c8003 0x6aa0f9c4dd03e5)) (q (w 0x4540678011001e 0x60c07c801509b2 0x12c2007c0df0692 0x85200ac3270406) (w 0x3442a941ab8646 0xf5c2a685750386 0xf5c2a640d18a2e 0x119427d825c8407)))))) (q (q (q (q (q (w 0x8560e884cb098e 0xb9a0bec1bb02f9 0x4442c484f3011e 0xca4055827703a2) (w 0x34c043840f0646 0x60c0e785410622 0x28406882cd0b3e 0x23e10183110b3e)) (q (w 0xf54303860d04b1 0x93415081ef08d6 0x3440b1803f03a2 0x44606183408143) (w 0x11a42d8862b0271 0x58c16681d103de 0xf5c2a6811105f6 0x153405080d1011e))) (q (q (w 0x9d2047c0b907ae 0x32c025865700f6 0xe72025c08f0a0a 0x64c30f806904fe) (w 0x161423b82330882 0x15d422e84610ba6 0x84406f81830a82 0x1a41f9866480d3)) (q (w 0x1c403a82df09a2 0x4e406f82110b76 0x60c01481cf0186 0x1504166804b0a36) (w 0x2aa014c20301a2 0x9e400a84b10526 0x175a00ac0c30446 0xf542cf83af0c1a)))) (q (q (q (w 0x122c314849a8097 0x141401f83d50c1a 0xb04161857b0c8e 0x151c1eb854d01a2) (w 0xfc09e813880d3 0xaec03f850505f6 0xf5c2a680690156 0x30c06881b10a8e)) (q (w 0x1a615080150aa6 0xfc11e813d0ac9 0xa8406885050596 0x60c2b9407b8a8e) (w 0x3141a5851b0366 0x151c014853700f6 0x9c400a85530a26 0xbec0d5854d04da))) (q (q (w 0x30c03483230686 0x15b4277859e8053 0xdf412486470aca 0x34401482c5058e) (w 0x20c03180608053 0x19740b5814b0166 0xa4294809507b2 0x9c419182f50356)) (q (w 0x4ea014c0c300d2 0xebc32385370376 0xf640f9813f0b3e 0x2ac18580d1012a) (w 0xd1c1a283230652 0x15b2030c0c30052 0xdf4124856502a6 0x64327406381a2))))) (q (q (q (q (w 0x168c04280a30b36 0x43c28d807700c6 0xc4400a855301a2 0x2ac185854d05f6) (w 0xd1c1a283230652 0x18429480c30052 0x12c08040618b32 0x8bc1b8857b075e)) (q (w 0x15fc173803b0ada 0x124404285890b36 0x1dc2c985a30932 0xbec18880d10aea) (w 0xf8c2a9854d059a 0x2ac18580150a8e 0xd1c1a283230652 0x12e2cf80c30052))) (q (q (w 0x924029864d003d 0x18432b804b06fa 0x540148345068e 0x5f429440158186) (w 0x594042859f012a 0xcbc00a83f90382 0x5142b2401f81a2 0x7440c180d102ca)) (q (w 0xcbc00a81c107f2 0x45c0f4402987aa 0xec0d481bb01e2 0xa3c0618165014e) (w 0xfe40e080290a52 0x7c068832f002a 0x7542dd40158b3e 0xa600a857c803f)))) (q (q (q (w 0xb7c08981210549 0x151c30682ad0b76 0xc6416685410aea 0x12e2b280290aba) (w 0x162430082270039 0x18741b983b305aa 0x92c2b280df0096 0xc64069856d0afa)) (q (w 0x145c16680290aba 0x62200ec51b0306 0x33a025c57500f2 0x12c2dd8197042e) (w 0x145c07c80e10316 0x12e166818302ee 0x62c08a80110111 0x115c2c684410bba))) (q (q (w 0x16ec0cb845108aa 0xb340c1817701f2 0x145c025807700a7 0x7406a851b003a) (w 0x1572025c0290aba 0x4b2030c02901aa 0x11742c6801708ce 0x14dc0b280c7033e)) (q (w 0x36c06f81830aea 0x5e2a080dd081a 0xc640ab84910111 0x5c06080a300e2) (w 0x5dc07c8085010e 0xb34014855d0306 0x145c06e806101be 0x15740c180f90d1e))))))) (q (q (q (q (q (q (w 0x12c28b82cd0052 0x15f200bc51b003a 0x10a200ec517075e 0x12e109820f0126) (w 0x45402980110119 0x11542f084410096 0x1dc2dd819708a2 0x145c07c85410aea)) (q (w 0x157428d818302ee 0x4600e82cd0052 0x1d40af80e100a5 0x7400880870316) (w 0x146c0c1851701f2 0xa418c855c8023 0x16240548622803b 0xdc40c1819708a2))) (q (q (w 0x12e2b6801d0afa 0x14e28d80f100ee 0xec127825f0a8d 0x16242208623022a) (w 0x834228845504a6 0x1dc2dd81970096 0xb342be837100a6 0x442b6801d0306)) (q (w 0x145c28d80170af6 0x15f41d780290aba 0x462be83d90a2e 0x25400884e70a51) (w 0x4629b80110a52 0x4408f802904c1 0x15f2001c5750006 0xb440ec401187b2)))) (q (q (q (w 0x5e16e82d9059e 0x153200ec09b0d09 0x3242f940298606 0xa8c11586088097) (w 0x113c10481dc80a7 0xce14e803280c3 0xa141648295000d 0x164022806700ca)) (q (w 0x154c1e98550800f 0xdc1128008808b 0x1661fe85e4806f 0x18e2c1835b0411) (w 0x32032c6310959 0x26c122406780fa 0x1d61e9854680d3 0x15ea024c0490ca9))) (q (q (w 0x1ee03a838307a6 0x1fe2a980030a99 0x171a043c1490219 0x1a541c840898616) (w 0x743448019001a 0xb40d2401d813a 0x542ae402d805e 0x2361e98528805f)) (q (w 0x52001c0210005 0x8c08c401587a6 0x10f415581ef0c5e 0x860b280df08d2) (w 0x8e046809d03b5 0x6140da81cd0281 0x23e1eb81ca811b 0x7e0ca83cb003d))))) (q (q (q (q (w 0x24e06f821100ee 0x2561eb83d300fd 0xf4c2ae40238046 0x8e011809b802a) (w 0x7e10880df003d 0x102a050c183031d 0x5cc313801300e6 0x601380008027)) (q (w 0x2141fa845f0cc9 0x74417682f30622 0x684000819e804f 0x91c19d40018306) (w 0xd940934073817a 0x1022054c395028e 0x79c08780ab81a2 0x2ce1ba83e307a6))) (q (q (w 0xdd41e98659005d 0xc4414d83f48173 0x364105809105e2 0x9c1b2811d0036) (w 0x2cc05c83a5077e 0x60c1f1810703a2 0xdd401183d90b42 0x14da00dc1f5012a)) (q (w 0x6e00d83d30476 0x196400d80a90299 0xdd411683d507b2 0x6e1e9802f012a) (w 0x28a054c3d30a6d 0x25c034801900ce 0x24c2a340678182 0x19c2a640698aca)))) (q (q (q (w 0x145c00885a100d2 0x6741e9810907aa 0x2a404a801b0046 0x19c0e8802280cf) (w 0xf541e9856480d3 0x26c03481728127 0x37c011818300ce 0x145c04980110b42)) (q (w 0x12008c3d30036 0x95a002c00b0012 0x16b41fd807f00aa 0x38c07540098152) (w 0x145a00dc1610736 0x25c338402387a6 0x7f40b681fa80cf 0x8e011851480d3))) (q (q (w 0xeea02cc2c100b1 0x3b203fc3ab0a0e 0x6340414093831a 0x2560b884a88107) (w 0x28e12085e705e5 0x20403e81f504d5 0x22415e821d0146 0x1f401b800c80fb)) (q (w 0x1bc17c40378102 0xdc005832105e2 0x13da005c07d03ae 0xc140fa800502a2) (w 0x6b2005c00b0616 0x4a01bc5d30b62 0x4e2f5867701fa 0xffc03481c70c75)))))) (q (q (q (q (q (w 0x86426384ec80d3 0x18641d3806f88c2 0x12ec1a9407d83a2 0x3e403782e08103) (w 0xacc05d833a80df 0x28e11384728113 0x2ce10782a904a1 0xb4401280790a7d)) (q (w 0x2cc16e84a7046e 0x1e6156820f04d2 0x13d2003c0bf000d 0x20424a40b38d2e) (w 0x2ca040c65f0422 0x48c01140b38436 0x64023800c8173 0x31e064849e818b))) (q (q (w 0x8a024c0c10091 0x640064047808e 0x27412182070197 0x31c00640cf8022) (w 0x32400882070032 0x95c10380c4818f 0x31600880c1012e 0x2460088091040d)) (q (w 0x95c00c803100ad 0x1352018c24d0182 0x191c18883bb02e2 0x31c29480230062) (w 0x93415680cf018a 0x15b41d3802f0766 0x1141e980970022 0x54c01140318006)))) (q (q (q (w 0x7400485650a52 0x11416a854707aa 0xc4008856d0006 0x19ec0f3806700e2) (w 0x304001804507a6 0x12dc2f0806a8013 0x159417e8529097e 0xf5430680230722)) (q (w 0x1ec2bd824d0a22 0xf4c2b685750012 0x4433d8003008a 0x56c2264009811e) (w 0x130c0f581f1039a 0xe1c011403182aa 0x18e102806280af 0x8a033c3850045))) (q (q (w 0x5e4011406b82ea 0x31e0bf8022818b 0x8a064c3890045 0xddc01140cf86de) (w 0x34e0b7802281a3 0x8a028c0510045 0x134011405580aa 0x3560818022809b)) (q (w 0x8a06dc1050045 0x46c01140dd81d2 0x386087810a8047 0x2a2049c10f0125) (w 0x24297407b80f6 0x34c09440e98022 0x132403240d3818a 0x264006406589fa))))) (q (q (q (q (w 0x32036c06d014e 0xe2016c06d005a 0xf0201cc2f30532 0xd4070406d81a6) (w 0xe604e8038806b 0x66c18880f10979 0xe9c2f084f309c6 0xbbc01980b48133)) (q (w 0x24e09b80928067 0x2d610f837b04c5 0x13cc2e885bf04a9 0xc440c084f481a7) (w 0x38617982f1044e 0xae203ec0f900f9 0x13400640eb864a 0x5a41ae400d808e))) (q (q (w 0x13606d868c808f 0xb201ec2310079 0x30403440198032 0x354275402d83ea) (w 0x7d40ef813103f2 0xcc4018826680d3 0x125a018c3150552 0x206dc3ab02b2)) (q (w 0x10740e881eb0b86 0x3b6058850c8003 0x15f4078c3030859 0x3f41eb802881fb) (w 0x7d40ae402981e2 0xe8c077806c81e3 0x7940f1850b057e 0xa6434081a7000a)))) (q (q (q (w 0x19c008809f05e6 0x172c269406783ea 0x138426a845909e6 0x1b62ff817b0cfe) (w 0x1b410282010bb1 0xce407a8419089a 0x37c1a4808d0036 0x34a036c165074e)) (q (w 0x27e0e8858d01fe 0x12069c0290135 0xff402c81d301d6 0x21404e813480b3) (w 0x166193805881d7 0xa406981c30ab5 0x4cc1b4800e8053 0x32606483e2801f))) (q (q (w 0x15f2069c42d0af9 0xf742be40cd819a 0x3f60fa84ea81df 0x53a07fc1f50441) (w 0x6e4073410183ea 0x664057812f00c6 0xc6c03040af8306 0x2bc0de81b700c6)) (q (w 0x13cc16c83c7059e 0x12a422c842f0b62 0x84c10784b30956 0x1dc15685c10676) (w 0x2e4067808680c3 0x7e407f80dd0046 0x16c02e82888047 0x1c01180fd03c2)))))))) (q (q (q (q (q (q (w 0x140c02880c7012e 0x149c03080b70176 0x15e429e85710052 0x1e1a685450ab6) (w 0x304034806b01ad 0x10b40038023813a 0xd6411a40078a6a 0x2e4020838b084a)) (q (w 0x9401d80d901ca 0x6dc03f805e804b 0x17140cc8355078a 0xc5428180c7004a) (w 0xb8c199808904de 0x126422c81830a7a 0x136c25d849109e6 0xab431685b10956))) (q (q (w 0x197c24a8421094e 0x158c10880770052 0x149c00385450af2 0x156c29a842d0046) (w 0x3e421f8496800f 0xc440194023874e 0x2541994025812e 0x1bc0e480250077)) (q (w 0xab4014856b074e 0xfb430940258a8a 0x1e400b835f01ee 0x11fc26b85dd062a) (w 0x115c199826f08ba 0xab40f68273006e 0x183c11b404180ee 0x113c238820f05ba)))) (q (q (q (w 0x6dc0de80770256 0x3cc04580da80a3 0xc5418d805080b7 0xb3c279806280a3) (w 0xccc114820f0952 0x1040de805103fe 0x10602d8077055a 0x1041ac80c10049)) (q (w 0x14f42b8802905c6 0x96274834d0a8a 0x1dc012801f0ac5 0x15142bc855b085a) (w 0x1e2be8535000e 0x14d400fc05504ad 0xc440514025800e 0x12bc293833706c2))) (q (q (w 0x135426f85e10132 0x140c05d81670776 0x25c1d380290096 0xacc02585028083) (w 0x15e42b580970082 0x156c29a8007004a 0x30402480ca804b 0x9434a8535012e)) (q (w 0x119c17b4007800e 0xcea012c1bb013e 0x9429380990952 0xab405e8029012e) (w 0x9cc19d40418ad6 0x151402080068093 0x34a020c55b0af2 0x6ec05e82e30002))))) (q (q (q (q (w 0x149a025c55b000e 0x104025804d809a 0x149c05085628083 0xcdc18885bd07c2) (w 0x124236854b095e 0xab4020816503e2 0x2f42bc80290a8a 0x1062ad80070376)) (q (w 0x962b580250af1 0xe9c04c84d5008d 0x7404e80bf0a06 0x94293856b0af2) (w 0x962ad80070082 0x34414084f108e5 0x152a023c23f00aa 0x11a41f085d3038a))) (q (q (w 0x2f405082ab0ac6 0x644293404b8376 0x10401280470096 0x70c2bc855b000e) (w 0x15f429a802d000f 0xb8c0e88012804b 0x2f40c181bb0a7a 0x96c06185f08027)) (q (w 0xb600383fd00b2 0x12ac1548417069d 0x16c42e080530976 0x197c10880e3092a) (w 0x11a401840418102 0xdc024833504de 0x1dc05e81bb04e6 0xf6c02085628063)))) (q (q (q (w 0x15ac2a283b30a7a 0x1dc05e857d0a96 0x942ad80ef0a96 0xb401bc029000e) (w 0xb8c000842c805b 0x942ad80bd0376 0xde01b804d0afa 0x14f401480310859)) (q (w 0x156c01285450ae2 0x162012c57d006e 0xb42be403784b6 0x16411c825a805b) (w 0x15f40168025000e 0x7e29a801f004b 0x158c00781bf0249 0x3e293802507c2))) (q (q (w 0x152c03b8153055d 0x14d400383ff001e 0x15f400f85270ad6 0x3c0808006801f) (w 0xf02007c57d0a6a 0x3c41d883a3018a 0x25c02b868d01aa 0x13c049401f837e)) (q (w 0xae1bd80b50056 0x19e40f881af0085 0x11a40a18661015a 0x174c2f084bb083e) (w 0x1854228845508ae 0x1dc015856301be 0x9dc00f80ef0a96 0x149c34082b7090e)))))) (q (q (q (q (q (w 0xa404b81bf0026 0x15ac01280070766 0x156c00780bd0376 0x3c04b85b6801f) (w 0x4e066800f804a 0x3ac2ca8037000d 0x94007800b0a96 0x1e00985350afa)) (q (w 0x2e01f81670045 0x89c042821509e9 0xe9c0e8802701c2 0xe420e8522801f) (w 0x29417880b100e2 0x2f40dd8097014e 0x244006801101d2 0x2dc2da80648027))) (q (q (w 0xc4417980a7044e 0x16f200fc09705e2 0x7a011c03901da 0x17f433b401f855a) (w 0x74405e81bb0c4e 0x7c29285330306 0x4401480130046 0x1c0048091001a)) (q (w 0x8c007851e8027 0x442ab8091001a 0x14b41ea85550ab2 0x5400380130012) (w 0x3e0038075000e 0x2fc01983110075 0x2c0e48501012e 0x14bc1d382ad00de)))) (q (q (q (w 0x2dc03886488017 0xf4137833b002e 0x26423e84910952 0x14ac005851d013a) (w 0x44297853107ae 0x72a005c2ad0012 0xab400583d700e6 0x2dc0e480188017)) (q (w 0x26423382ab0a9e 0x1f428f81bb013a 0x2400585570a5a 0x1a005c0110122) (w 0x540054013802a 0x2e0148007001e 0x14cc2b786690061 0x4c2ac808f0012))) (q (q (w 0x3c00380290016 0x2ca005c00700ea 0x17fc036826507ca 0x24055400f83ee) (w 0x2a2009c3d30192 0xf5400340098012 0x7440b98556802f 0x4c06f8183002a)) (q (w 0x185200cc0110012 0x174c1ee81cb00ee 0x148c00e80b70042 0x15a42af856d0032) (w 0x4c00480110ace 0x72c23d800e8033 0xf7422684190896 0xce429480f501f6))))) (q (q (q (q (w 0x14841d3801b011a 0x68c0b28669049a 0x3e13b807d05c6 0x6e0f8809908cd) (w 0x6ec00d401f82ca 0x14007801d016e 0x59404b81bf04f2 0x1600480130032)) (q (w 0x7405b81bb003d 0x5428f400f813a 0x4c004801900fa 0x1c0058017000a) (w 0x640048013001e 0x16003800b002e 0x6a432d80b10069 0x7404e8011034e))) (q (q (w 0x240c38525001f 0x542ac40138026 0x2c00285610026 0x292002c017000e) (w 0xf5c04b86530106 0x2e0488011001a 0x15342a385750061 0x2400583d30cd2)) (q (w 0x1ea004c09b07ae 0x2e004824d0766 0x15340dd80bd0001 0x2c1e983d705c6) (w 0xf4c03385288003 0x14a2005c0090002 0xf4c005800f0002 0x141e9802f0012)))) (w 0x34a000c029000e 0x1600085510006 0x23a000c0010089 0x19ec00080050006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2550970 : (runProg 5 (evenMask 217) (s2550970,get4 s2550970 0) p2550970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h28 h44 h52 h58 h59 h62 h63 h64 h76 h79 h92 h108 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2550970 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u37 (R u1 Z1666 1) 37),Z3306,(R (R u1 Z18 1) u5 5)⟩,⟨(R u76 Z500 76),(R u101 Z1932 101),Z3654,(R u76 Z500 76)⟩,⟨Z962,Z2340,Z3903,Z962⟩,⟨Z1226,Z2689,Z1226,Z1226⟩⟩,⟨⟨(R u1 Z90 1),Z1753,Z3339,(R u1 Z90 1)⟩,⟨(R (R u76 Z612 76) u92 92),Z2011,Z3721,(R (R u76 Z612 76) u92 92)⟩,⟨(R Z1040 u92 92),Z2409,Z4057,(R Z1040 u92 92)⟩,⟨(R (R Z1364 u28 28) u59 59),Z2791,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R Z162 u12 12),Z1800,Z3512,(R Z162 u12 12)⟩,⟨(R u79 (R u76 Z809 76) 79),Z2051,Z3784,(R u79 (R u76 Z809 76) 79)⟩,⟨(R u21 Z1140 21),(R Z2483 u108 108),(R Z4099 u62 62),(R u21 Z1140 21)⟩,⟨Z1530,Z2908,Z1530,Z1530⟩⟩,⟨⟨(R Z349 u69 69),(R Z1869 u108 108),Z3577,(R Z349 u69 69)⟩,⟨Z899,(R (R Z2165 u105 105) u108 108),Z3832,Z899⟩,⟨Z1197,(R (R Z2619 u52 52) u59 59),Z4144,Z1197⟩,⟨(R u79 Z1587 79),(R u122 (R u121 Z2980 121) 122),(R u79 Z1587 79),(R u79 Z1587 79)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u101 (R u65 Z1692 65) 101),(R Z3314 u127 127),(R u65 Z27 65)⟩,⟨Z532,Z1958,Z3665,Z532⟩,⟨Z983,Z2361,Z3996,Z983⟩,⟨(R u57 Z1248 57),Z2693,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z103 1),Z1770,Z3424,(R u1 Z103 1)⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z2022,Z3758,(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u79 Z2417 79),(R Z4063 u62 62),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R u63 Z2814 63),(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u76 Z176 76),Z1814,Z3519,(R u76 Z176 76)⟩,⟨(R u76 Z820 76),Z2058,Z3791,(R u76 Z820 76)⟩,⟨(R u85 Z1166 85),(R u57 Z2490 57),Z4119,(R u85 Z1166 85)⟩,⟨Z1553,(R u57 Z2925 57),Z1553,Z1553⟩⟩,⟨⟨Z405,(R u101 Z1889 101),Z3615,Z405⟩,⟨Z922,(R (R Z2193 u44 44) u59 59),Z3854,Z922⟩,⟨Z1202,(R (R Z2642 u113 113) u123 123),Z4150,Z1202⟩,⟨(R (R Z1628 u28 28) u64 64),(R u57 Z3124 57),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1726,Z3321,(R u1 Z39 1)⟩,⟨(R u76 Z542 76),Z1983,Z3707,(R u76 Z542 76)⟩,⟨Z995,Z2382,(R Z4013 u62 62),Z995⟩,⟨Z1305,(R u37 (R u21 Z2719 21) 37),Z1305,Z1305⟩⟩,⟨⟨(R u65 Z118 65),Z1775,Z3488,(R u65 Z118 65)⟩,⟨(R u79 Z760 79),Z2030,Z3763,(R u79 Z760 79)⟩,⟨(R u21 Z1085 21),Z2444,Z4073,(R u21 Z1085 21)⟩,⟨(R u85 Z1487 85),(R Z2858 u127 127),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z1839 u44 44) u52 52),Z3563,(R u76 Z184 76)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u57 Z2074 57),Z3817,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1180,(R (R Z2563 u52 52) u58 58),(R Z4130 u60 60),Z1180⟩,⟨(R u63 Z1560 63),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨Z459,(R u101 Z1895 101),Z3620,Z459⟩,⟨Z936,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3875,Z936⟩,⟨Z1216,Z2678,(R Z4156 u60 60),Z1216⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1734,Z3327,(R u65 Z63 65)⟩,⟨(R u76 Z546 76),(R u101 Z1995 101),Z3715,(R u76 Z546 76)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u63 Z2388 63),(R Z4047 u60 60),(R (R Z1015 u28 28) u52 52)⟩,⟨(R Z1313 u58 58),Z2765,(R Z1313 u58 58),(R Z1313 u58 58)⟩⟩,⟨⟨(R u65 Z130 65),Z1791,Z3505,(R u65 Z130 65)⟩,⟨(R u14 Z791 14),Z2045,Z3776,(R u14 Z791 14)⟩,⟨(R u85 Z1111 85),(R (R Z2460 u44 44) u64 64),Z4082,(R u85 Z1111 85)⟩,⟨Z1511,(R (R Z2881 u52 52) u64 64),Z1511,Z1511⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1844 u44 44) u52 52),Z3570,(R u79 Z331 79)⟩,⟨Z883,(R (R Z2140 u44 44) u58 58),Z3828,Z883⟩,⟨Z1189,Z2594,Z4137,Z1189⟩,⟨Z1580,(R u122 (R u121 Z2976 121) 122),Z1580,Z1580⟩⟩,⟨⟨Z479,(R u37 Z1908 37),Z3649,Z479⟩,⟨Z945,(R (R Z2325 u105 105) u125 125),Z3883,Z945⟩,⟨Z1221,Z2684,(R Z4162 u60 60),Z1221⟩,⟨(R Z1653 u92 92),Z3302,(R Z1653 u92 92),(R Z1653 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u37 (R u1 Z1672 1) 37),Z3307,(R u65 Z19 65)⟩,⟨(R Z510 u78 78),(R u101 Z1933 101),Z3656,(R Z510 u78 78)⟩,⟨Z967,(R u14 Z2342 14),(R Z3915 u60 60),Z967⟩,⟨(R u57 Z1239 57),Z2690,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u1 Z91 1),Z1754,Z3341,(R u1 Z91 1)⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z2016,Z3722,(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨(R Z1041 u92 92),(R u79 Z2412 79),Z4058,(R Z1041 u92 92)⟩,⟨(R (R Z1365 u28 28) u59 59),Z2795,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R Z163 u12 12),Z1808,Z3514,(R Z163 u12 12)⟩,⟨(R u79 (R u76 Z810 76) 79),Z2052,Z3786,(R u79 (R u76 Z810 76) 79)⟩,⟨(R u21 Z1144 21),(R Z2484 u108 108),(R Z4100 u62 62),(R u21 Z1144 21)⟩,⟨Z1537,Z2911,Z1537,Z1537⟩⟩,⟨⟨Z386,(R Z1870 u108 108),Z3578,Z386⟩,⟨Z901,Z2170,Z3833,Z901⟩,⟨Z1199,Z2630,(R Z4145 u60 60),Z1199⟩,⟨(R u79 Z1591 79),(R (R (R Z3103 u92 92) u108 108) u123 123),(R u79 Z1591 79),(R u79 Z1591 79)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 (R u65 Z1698 65) 101),Z3317,(R u65 Z32 65)⟩,⟨(R (R Z534 u12 12) u15 15),(R u37 Z1970 37),Z3668,(R (R Z534 u12 12) u15 15)⟩,⟨Z985,Z2366,Z3998,Z985⟩,⟨(R u57 Z1251 57),Z2694,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u1 Z104 1),Z1771,Z3427,(R u1 Z104 1)⟩,⟨(R (R Z669 u69 69) u78 78),Z2025,Z3759,(R (R Z669 u69 69) u78 78)⟩,⟨(R u21 Z1078 21),(R u79 Z2421 79),Z4068,(R u21 Z1078 21)⟩,⟨(R u21 Z1449 21),(R u63 Z2815 63),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R u76 Z178 76),Z1817,Z3521,(R u76 Z178 76)⟩,⟨(R u76 Z821 76),Z2060,Z3792,(R u76 Z821 76)⟩,⟨(R u85 Z1167 85),Z2511,(R Z4121 u60 60),(R u85 Z1167 85)⟩,⟨Z1554,(R u57 Z2926 57),Z1554,Z1554⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1890 101),Z3616,(R u1 Z408 1)⟩,⟨Z925,(R (R Z2194 u44 44) u59 59),Z3861,Z925⟩,⟨Z1213,(R (R Z2644 u113 113) u123 123),(R Z4151 u60 60),Z1213⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z3208 u125 125),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1727,Z3322,(R u1 Z43 1)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u101 Z1985 101),Z3708,(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1011 u28 28) u52 52),Z2383,(R Z4014 u62 62),(R (R Z1011 u28 28) u52 52)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u37 (R u21 Z2720 21) 37),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z127 65),Z1782,Z3491,(R u65 Z127 65)⟩,⟨(R u79 Z772 79),Z2031,Z3764,(R u79 Z772 79)⟩,⟨(R u85 Z1103 85),(R (R Z2456 u44 44) u64 64),Z4075,(R u85 Z1103 85)⟩,⟨Z1500,Z2859,Z1500,Z1500⟩⟩,⟨⟨(R u76 Z185 76),(R Z1840 u44 44),Z3564,(R u76 Z185 76)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u57 Z2083 57),Z3823,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1182,(R (R Z2565 u52 52) u58 58),(R Z4131 u62 62),Z1182⟩,⟨(R u63 Z1562 63),(R u122 (R u121 Z2973 121) 122),(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨(R u14 Z465 14),(R u101 Z1898 101),Z3632,(R u14 Z465 14)⟩,⟨Z941,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3880,Z941⟩,⟨Z1217,Z2681,(R Z4157 u60 60),Z1217⟩,⟨Z1642,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z1642,Z1642⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1735,Z3328,(R u65 Z64 65)⟩,⟨(R u76 Z547 76),(R u101 Z1996 101),Z3716,(R u76 Z547 76)⟩,⟨(R Z1036 u92 92),(R u63 Z2390 63),(R Z4048 u62 62),(R Z1036 u92 92)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2766,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z141,Z1796,Z3508,Z141⟩,⟨(R u14 Z792 14),Z2046,Z3780,(R u14 Z792 14)⟩,⟨(R u21 Z1130 21),(R (R Z2461 u44 44) u64 64),Z4084,(R u21 Z1130 21)⟩,⟨(R u14 Z1512 14),(R (R Z2884 u52 52) u64 64),(R u14 Z1512 14),(R u14 Z1512 14)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1865 u108 108),Z3572,(R u79 Z334 79)⟩,⟨Z894,(R (R Z2141 u44 44) u58 58),Z3829,Z894⟩,⟨Z1193,(R (R Z2615 u52 52) u59 59),(R Z4138 u60 60),Z1193⟩,⟨(R u79 Z1582 79),(R u122 (R u121 Z2977 121) 122),(R u79 Z1582 79),(R u79 Z1582 79)⟩⟩,⟨⟨(R u76 Z488 76),(R u37 Z1910 37),Z3651,(R u76 Z488 76)⟩,⟨Z946,Z2329,Z3884,Z946⟩,⟨Z1222,Z2685,(R Z4163 u62 62),Z1222⟩,⟨(R Z1655 u92 92),Z3303,(R Z1655 u92 92),(R Z1655 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u37 (R u1 Z1677 1) 37),Z3308,(R u65 Z23 65)⟩,⟨Z512,(R u101 Z1935 101),Z3658,Z512⟩,⟨Z971,Z2356,(R Z3916 u62 62),Z971⟩,⟨(R u57 Z1242 57),Z2691,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z92 1),Z1763,Z3351,(R u1 Z92 1)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z2017,Z3724,(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2413,Z4061,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1388 u89 89) u92 92),Z2806,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩⟩,⟨⟨(R u76 Z172 76),Z1811,Z3515,(R u76 Z172 76)⟩,⟨(R u79 Z811 79),Z2054,Z3787,(R u79 Z811 79)⟩,⟨(R u85 Z1156 85),(R Z2486 u108 108),(R Z4111 u60 60),(R u85 Z1156 85)⟩,⟨Z1539,(R u57 Z2923 57),Z1539,Z1539⟩⟩,⟨⟨Z400,(R u37 Z1879 37),Z3579,Z400⟩,⟨Z903,Z2188,Z3835,Z903⟩,⟨Z1200,Z2639,(R Z4146 u62 62),Z1200⟩,⟨(R u79 Z1596 79),(R u63 (R u57 Z3117 57) 63),(R u79 Z1596 79),(R u79 Z1596 79)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1712,Z3318,(R (R u65 Z34 65) u69 69)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u37 Z1971 37),Z3670,(R u79 (R u76 Z539 76) 79)⟩,⟨Z988,Z2369,(R Z4011 u60 60),Z988⟩,⟨Z1288,(R u37 (R u21 Z2710 21) 37),Z1288,Z1288⟩⟩,⟨⟨(R u65 Z116 65),Z1773,Z3456,(R u65 Z116 65)⟩,⟨(R u14 Z694 14),Z2028,Z3760,(R u14 Z694 14)⟩,⟨(R u21 Z1080 21),(R u79 Z2426 79),Z4070,(R u21 Z1080 21)⟩,⟨(R u21 Z1456 21),(R u63 Z2823 63),(R u21 Z1456 21),(R u21 Z1456 21)⟩⟩,⟨⟨(R u76 Z181 76),Z1818,Z3524,(R u76 Z181 76)⟩,⟨(R u76 Z822 76),(R u57 Z2067 57),Z3810,(R u76 Z822 76)⟩,⟨(R u85 Z1168 85),Z2541,(R Z4122 u62 62),(R u85 Z1168 85)⟩,⟨(R u63 Z1557 63),(R u57 Z2927 57),(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1891 101),Z3618,(R u65 Z434 65)⟩,⟨Z930,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3866,Z930⟩,⟨Z1214,Z2675,(R Z4152 u62 62),Z1214⟩,⟨(R Z1630 u64 64),(R u63 Z3231 63),(R Z1630 u64 64),(R Z1630 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1729,Z3323,(R u1 Z44 1)⟩,⟨(R u79 (R u76 Z544 76) 79),(R u101 Z1986 101),Z3712,(R u79 (R u76 Z544 76) 79)⟩,⟨(R (R Z1013 u28 28) u52 52),(R u63 Z2385 63),(R Z4031 u60 60),(R (R Z1013 u28 28) u52 52)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u101 (R u85 Z2742 85) 101),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z128 65),Z1785,Z3500,(R u65 Z128 65)⟩,⟨(R u79 Z775 79),Z2042,Z3774,(R u79 Z775 79)⟩,⟨(R u85 Z1108 85),(R (R Z2458 u44 44) u64 64),(R Z4076 u60 60),(R u85 Z1108 85)⟩,⟨Z1501,Z2863,Z1501,Z1501⟩⟩,⟨⟨(R u76 Z187 76),(R (R Z1842 u44 44) u52 52),Z3568,(R u76 Z187 76)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2117,Z3826,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1187,(R (R Z2567 u52 52) u58 58),Z4133,Z1187⟩,⟨(R u63 Z1566 63),(R u122 (R u121 Z2974 121) 122),(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨Z469,(R u101 (R Z1904 u69 69) 101),Z3635,Z469⟩,⟨Z943,(R u101 Z2311 101),Z3881,Z943⟩,⟨Z1219,Z2682,(R Z4158 u62 62),Z1219⟩,⟨Z1647,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z1647,Z1647⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1749,Z3331,(R u65 Z65 65)⟩,⟨(R u76 Z548 76),(R u101 Z1997 101),Z3718,(R u76 Z548 76)⟩,⟨(R Z1037 u92 92),(R u63 Z2394 63),Z4050,(R Z1037 u92 92)⟩,⟨Z1341,(R Z2777 u62 62),Z1341,Z1341⟩⟩,⟨⟨Z151,Z1797,Z3509,Z151⟩,⟨(R u14 Z793 14),Z2048,Z3782,(R u14 Z793 14)⟩,⟨(R u21 Z1131 21),Z2463,(R Z4097 u60 60),(R u21 Z1131 21)⟩,⟨(R u14 Z1517 14),(R (R Z2885 u52 52) u64 64),(R u14 Z1517 14),(R u14 Z1517 14)⟩⟩,⟨⟨(R u79 Z335 79),(R Z1866 u108 108),Z3574,(R u79 Z335 79)⟩,⟨Z897,(R (R Z2143 u44 44) u58 58),Z3830,Z897⟩,⟨Z1194,(R (R Z2616 u52 52) u59 59),(R Z4139 u62 62),Z1194⟩,⟨Z1584,(R u122 (R u121 Z2978 121) 122),Z1584,Z1584⟩⟩,⟨⟨(R u76 Z489 76),(R u37 Z1911 37),Z3652,(R u76 Z489 76)⟩,⟨Z956,Z2330,Z3885,Z956⟩,⟨Z1223,Z2687,(R (R Z4165 u60 60) u62 62),Z1223⟩,⟨(R Z1657 u92 92),Z3304,(R Z1657 u92 92),(R Z1657 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u37 (R u1 Z1678 1) 37),Z3309,(R u65 Z25 65)⟩,⟨Z528,(R u101 Z1936 101),Z3661,Z528⟩,⟨Z972,Z2358,Z3986,Z972⟩,⟨(R u57 Z1245 57),Z2692,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u1 Z102 1),Z1765,Z3357,(R u1 Z102 1)⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z2019,Z3756,(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨(R u85 Z1060 85),(R u79 Z2415 79),(R Z4062 u60 60),(R u85 Z1060 85)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),(R u63 Z2811 63),(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u76 Z175 76),Z1813,Z3517,(R u76 Z175 76)⟩,⟨(R u79 Z813 79),Z2055,Z3789,(R u79 Z813 79)⟩,⟨(R u85 Z1159 85),(R Z2487 u108 108),(R Z4112 u62 62),(R u85 Z1159 85)⟩,⟨Z1541,(R u57 Z2924 57),Z1541,Z1541⟩⟩,⟨⟨Z404,(R u37 (R Z1888 u5 5) 37),Z3614,Z404⟩,⟨Z906,(R (R Z2191 u44 44) u59 59),Z3841,Z906⟩,⟨Z1201,(R (R Z2641 u113 113) u123 123),Z4148,Z1201⟩,⟨Z1606,(R u63 (R u57 Z3118 57) 63),Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1723,Z3319,(R u1 Z37 1)⟩,⟨(R u76 Z541 76),(R u37 Z1974 37),Z3680,(R u76 Z541 76)⟩,⟨Z989,Z2372,(R Z4012 u60 60),Z989⟩,⟨Z1296,(R u37 (R u21 Z2716 21) 37),Z1296,Z1296⟩⟩,⟨⟨(R u65 Z117 65),Z1774,Z3458,(R u65 Z117 65)⟩,⟨(R u14 Z697 14),Z2029,Z3762,(R u14 Z697 14)⟩,⟨(R u21 Z1082 21),Z2435,Z4072,(R u21 Z1082 21)⟩,⟨(R u21 Z1461 21),(R Z2856 u127 127),(R u21 Z1461 21),(R u21 Z1461 21)⟩⟩,⟨⟨(R u76 Z182 76),Z1822,Z3525,(R u76 Z182 76)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u57 Z2070 57),Z3816,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1170 85),(R (R Z2562 u52 52) u58 58),Z4128,(R u85 Z1170 85)⟩,⟨Z1558,(R u57 Z2928 57),Z1558,Z1558⟩⟩,⟨⟨(R u65 Z443 65),(R u101 Z1894 101),Z3619,(R u65 Z443 65)⟩,⟨Z934,(R (R Z2218 u105 105) u108 108),Z3868,Z934⟩,⟨Z1215,Z2677,Z4154,Z1215⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1732,Z3325,(R u1 Z45 1)⟩,⟨(R u79 (R u76 Z545 76) 79),(R u101 Z1987 101),Z3713,(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2387,(R Z4032 u62 62),(R (R Z1014 u28 28) u52 52)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2753,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z129 65),Z1787,Z3501,(R u65 Z129 65)⟩,⟨Z777,Z2043,Z3775,Z777⟩,⟨(R u85 Z1109 85),(R Z2459 u64 64),(R Z4077 u62 62),(R u85 Z1109 85)⟩,⟨(R u14 Z1506 14),(R (R Z2880 u52 52) u64 64),(R u14 Z1506 14),(R u14 Z1506 14)⟩⟩,⟨⟨Z190,(R (R Z1843 u44 44) u52 52),Z3569,Z190⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z2138 u44 44) u58 58),Z3827,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1188,(R Z2590 u113 113),Z4134,Z1188⟩,⟨(R u63 Z1571 63),(R u122 (R u121 Z2975 121) 122),(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨(R u14 Z478 14),Z1905,Z3642,(R u14 Z478 14)⟩,⟨Z944,(R u101 Z2317 101),Z3882,Z944⟩,⟨Z1220,Z2683,(R Z4159 u62 62),Z1220⟩,⟨Z1648,(R u63 (R Z3237 u59 59) 63),Z1648,Z1648⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1750,Z3337,(R u65 Z70 65)⟩,⟨(R u79 Z557 79),(R u101 Z1998 101),Z3719,(R u79 Z557 79)⟩,⟨(R Z1039 u92 92),(R u63 Z2399 63),Z4056,(R Z1039 u92 92)⟩,⟨(R (R Z1363 u28 28) u59 59),(R Z2778 u62 62),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨Z160,Z1799,Z3510,Z160⟩,⟨(R u79 (R u76 Z808 76) 79),Z2049,Z3783,(R u79 (R u76 Z808 76) 79)⟩,⟨(R u21 Z1133 21),(R Z2482 u108 108),(R Z4098 u60 60),(R u21 Z1133 21)⟩,⟨Z1527,Z2894,Z1527,Z1527⟩⟩,⟨⟨(R u79 Z344 79),(R Z1868 u108 108),Z3575,(R u79 Z344 79)⟩,⟨Z898,Z2161,Z3831,Z898⟩,⟨Z1195,(R (R Z2618 u52 52) u59 59),Z4141,Z1195⟩,⟨(R u79 Z1585 79),(R u122 (R u121 Z2979 121) 122),(R u79 Z1585 79),(R u79 Z1585 79)⟩⟩,⟨⟨(R u76 Z499 76),(R u37 Z1913 37),Z3653,(R u76 Z499 76)⟩,⟨Z959,(R u14 Z2336 14),Z3886,Z959⟩,⟨Z1225,Z2688,Z1225,Z1225⟩,⟨(R Z1658 u92 92),Z3305,(R Z1658 u92 92),(R Z1658 u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2550970 ok2550970)
