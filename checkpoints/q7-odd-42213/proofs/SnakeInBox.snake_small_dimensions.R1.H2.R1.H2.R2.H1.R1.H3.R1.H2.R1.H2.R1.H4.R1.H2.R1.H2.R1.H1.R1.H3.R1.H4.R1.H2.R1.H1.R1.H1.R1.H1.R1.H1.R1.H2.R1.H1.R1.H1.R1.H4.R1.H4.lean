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
private def s2549785 : Store4 := (node (node (node (node (node (lf 57349) (lf 3154436111) (lf 123709085556881) (lf 3326245)) (node (lf 11745239183) (lf 30239925518358) (lf 6376054863) (lf 116557896908816)) (node (lf 4093911061) (lf 565315) (lf 132506789388489) (lf 126456051843126)) (node (lf 56627600613383) (lf 876635) (lf 67076786634802) (lf 15772418144))) (node (node (lf 4630585349) (lf 35737416622097) (lf 50583239802948) (lf 3350935)) (node (lf 84672462880915) (lf 4094124085) (lf 53332622934048) (lf 14227767331)) (node (lf 999903581216882830) (lf 97926090784102505085681668) (lf 1941739) (lf 136352327729216)) (node (lf 1384489) (lf 6241755205) (lf 141304224522429) (lf 16643981419))) (node (node (lf 10134560903) (lf 132503030849681) (lf 14899929238) (lf 3178833)) (node (lf 47832446984199) (lf 4228341815) (lf 59380406698052) (lf 13087604776)) (node (lf 303139) (lf 56630687948871) (lf 9298226494919463764140) (lf 2064451)) (node (lf 1044928033423917192) (lf 7449731087) (lf 141303956250849) (lf 1044928033423917192))) (node (node (lf 110510650499207) (lf 3959873587) (lf 6510321749) (lf 3342701)) (node (lf 14429905047) (lf 35738289143840) (lf 131407143297191) (lf 116560312827956)) (node (lf 88255274378863047984037892) (lf 40136939708425) (lf 62129789599792) (lf 14227955796)) (node (lf 4094042157) (lf 44535388905489) (lf 3318163) (lf 4094042157)))) (node (node (node (lf 1106053) (lf 4058562945784431820814) (lf 132506252353681) (lf 3309863)) (node (lf 26940249612297) (lf 12752183446) (lf 123710025162959) (lf 15771762704)) (node (lf 6241624085) (lf 1614019) (lf 136905372803273) (lf 136351656640566)) (node (lf 88859811084653856798556166) (lf 1794253) (lf 2039989) (lf 15301697636))) (node (node (lf 10000343173) (lf 35737416605713) (lf 121510330671253) (lf 3342661)) (node (lf 46732801122323) (lf 4094074925) (lf 1153045214564942032) (lf 15302156388)) (node (lf 6510092321) (lf 125907840344261) (lf 62129722662957) (lf 14227767363)) (node (lf 26391030841380) (lf 14027432133) (lf 8255299647) (lf 136355548954736))) (node (node (lf 13355835527) (lf 132504104607917) (lf 6376104027) (lf 3277139)) (node (lf 12282159251) (lf 12953575611) (lf 1062977070777794724) (lf 123156577386536)) (node (lf 1351843) (lf 98531217821735768159698950) (lf 62129856897071) (lf 123158724870216)) (node (lf 876591) (lf 14027448463) (lf 1157563659344281824) (lf 876591))) (node (node (lf 9731907717) (lf 29140480991253) (lf 139103322218715) (lf 3309935)) (node (lf 87970997764232) (lf 106115691421873) (lf 127558852591782) (lf 126455917625396)) (node (lf 125905692598437) (lf 43985364631560) (lf 9445818464107210014928) (lf 16913170516)) (node (lf 3020201997) (lf 53331750363153) (lf 3326217) (lf 3020201997)))) (node (node (node (lf 1335431) (lf 11745419407) (lf 6107603027) (lf 3244331)) (node (lf 7674638256168252833928) (lf 4094124083) (lf 14967038159) (lf 11275624488)) (node (lf 414364153214566412) (lf 55530505183301) (lf 9150666052579048063144) (lf 116561118134336)) (node (lf 127005875314855) (lf 1925327) (lf 1876181) (lf 16913301604))) (node (node (lf 13221666949) (lf 62125695639569) (lf 52232641372183) (lf 3293511)) (node (lf 46732801122309) (lf 139101174472885) (lf 1153045214564843680) (lf 16107462768)) (node (lf 1843361) (lf 8412670172895966150788) (lf 13429734148749316948012) (lf 15033983072)) (node (lf 97318121824421) (lf 14832738501) (lf 8188182590) (lf 97318121824421))) (node (node (lf 1122313) (lf 132503030800529) (lf 14832853147) (lf 3162467)) (node (lf 1761431) (lf 12819325111) (lf 56631493189671) (lf 15771959336)) (node (lf 55528357437477) (lf 118210990497927) (lf 7449927727) (lf 15772221512)) (node (lf 1532077) (lf 16040845519) (lf 1157561459784024256) (lf 1532077))) (node (node (lf 11342585993) (lf 29140413874196) (lf 1135028616763703500) (lf 3219847)) (node (lf 10738630792) (lf 106115557105825) (lf 128108608659625) (lf 16912908340)) (node (lf 6641602578041397330052) (lf 936859236700815496) (lf 9445818464106941382832) (lf 14362173526)) (node (lf 15906250925) (lf 101553901283135817486237712) (lf 3277079) (lf 15906250925)))) (node (node (node (lf 873787397950718084) (lf 8781505959783715618958) (lf 102157552558725185994768402) (lf 3211569)) (node (lf 5570224147) (lf 12819325083) (lf 53332690051105) (lf 12886237248)) (node (lf 855771900466610318) (lf 55530236715013) (lf 893035) (lf 126456722931776)) (node (lf 6715398561535624495238) (lf 1679437) (lf 17181909224) (lf 136354877866086))) (node (node (lf 4764803079) (lf 91882494649641645491191824) (lf 51682885550102) (lf 3244363)) (node (lf 14295408773) (lf 4362592315) (lf 1876069) (lf 98967321215016)) (node (lf 12953329809) (lf 43435608825863) (lf 132507057823917) (lf 16107044931)) (node (lf 128104984289417) (lf 7449747535) (lf 141304224751809) (lf 128104984289417))) (node (node (lf 40134925950981) (lf 8855234388183685070992) (lf 53332555817045) (lf 3178861)) (node (lf 12282159251) (lf 35738356260913) (lf 56631426072614) (lf 105565196386356)) (node (lf 29140078338053) (lf 8486430125394151096454) (lf 1974385) (lf 117661971955796)) (node (lf 1925307) (lf 44535523123217) (lf 3227907) (lf 1925307))) (node (node (lf 7379454313395251101828) (lf 30239992635415) (lf 53332690001999) (lf 100065222246416)) (node (lf 14698111123) (lf 1153027620231151776) (lf 136904835915977) (lf 116560447045686)) (node (lf 25841275035655) (lf 1044949476249731208) (lf 1007667) (lf 16913186902)) (node (lf 3288719399) (lf 123709085573265) (lf 3326235) (lf 3288719399))))) (node (node (node (node (lf 155653) (lf 7449468967) (lf 132506252353737) (lf 3162407)) (node (lf 13892722831) (lf 34088551759894) (lf 12913153249393756520526) (lf 117657408552976)) (node (lf 6241394709) (lf 581699) (lf 132506789388457) (lf 12214689846)) (node (lf 56628540203047) (lf 12175328519692063703106) (lf 2072825) (lf 131956428636256))) (node (node (lf 2483200005) (lf 62126769446959) (lf 50583239802900) (lf 3178821)) (node (lf 1220629) (lf 35738221977645) (lf 53332622835744) (lf 14228414548)) (node (lf 1318945) (lf 97926681079912863791333380) (lf 1958123) (lf 16913006656)) (node (lf 26940786663461) (lf 7315497029) (lf 16980353213) (lf 16644923512))) (node (node (lf 11208302727) (lf 106114751766697) (lf 14430027926) (lf 3211601)) (node (lf 1252030384766599174) (lf 4228309039) (lf 59380406698020) (lf 109962437656616)) (node (lf 319523) (lf 56630687883271) (lf 1957999) (lf 2064579)) (node (lf 1044931881915957384) (lf 4058707078566841466894) (lf 141303956250817) (lf 1044931881915957384))) (node (node (lf 11342520455) (lf 3691405331) (lf 6510321741) (lf 3211631)) (node (lf 118209782145159) (lf 292768064666468384) (lf 130857454854342) (lf 117659824472116)) (node (lf 88255274414894044026257412) (lf 44535120437257) (lf 62129655382064) (lf 15772319828)) (node (lf 3288702989) (lf 62128917192781) (lf 3326211) (lf 3288702989)))) (node (node (node (lf 1335429) (lf 11879702695) (lf 8855446076609906966728) (lf 3326247)) (node (lf 114908697059465) (lf 12282282134) (lf 15101321431) (lf 131951059927056)) (node (lf 270233571573268492) (lf 1630403) (lf 136905372803241) (lf 16912924726)) (node (lf 88859811120685952352403462) (lf 1925325) (lf 2072805) (lf 15772450916))) (node (node (lf 11074084997) (lf 62126769446957) (lf 120960574849172) (lf 3162439)) (node (lf 3556941829) (lf 106115557187765) (lf 1013431976714698912) (lf 15436374118)) (node (lf 53330676293649) (lf 112713432342661) (lf 62129722466349) (lf 14228676692)) (node (lf 22542538801160) (lf 14832771277) (lf 8255168575) (lf 16913399920))) (node (node (lf 11208417415) (lf 132503030833297) (lf 8255152219) (lf 3211615)) (node (lf 14429642899) (lf 106115691372719) (lf 1892455) (lf 125355600674856)) (node (lf 1368227) (lf 118211393167559) (lf 7584211023) (lf 125357748158536)) (node (lf 876603) (lf 14966972615) (lf 1157563659344281792) (lf 876603))) (node (node (lf 11342520453) (lf 33538661720085) (lf 123709890928845) (lf 3342703)) (node (lf 10738647188) (lf 106115691421857) (lf 130857387475110) (lf 12080472116)) (node (lf 99517145063557) (lf 43985364615176) (lf 9445818464107210014896) (lf 123159664394326)) (node (lf 7315234853) (lf 62127843385361) (lf 3162391) (lf 7315234853)))) (node (node (node (lf 1597575) (lf 16040452263) (lf 5704933395) (lf 3309867)) (node (lf 1204243) (lf 4094124059) (lf 1008928926708973774) (lf 12080021539)) (node (lf 14966595739) (lf 42336097181701) (lf 9150634525732254580904) (lf 117660629778496)) (node (lf 127004935774343) (lf 1794243) (lf 1876149) (lf 15435915366))) (node (node (lf 1105927) (lf 62126769446929) (lf 51682885648454) (lf 3342663)) (node (lf 12147925139) (lf 139101174472877) (lf 1153045214430625952) (lf 16644333688)) (node (lf 12953329809) (lf 1630279) (lf 13429720636300764741676) (lf 15302418532)) (node (lf 97318121824393) (lf 1695823) (lf 8188051518) (lf 97318121824393))) (node (node (lf 22541129293831) (lf 132504104607889) (lf 14967070875) (lf 3228003)) (node (lf 12282159239) (lf 12819292335) (lf 61029808136231) (lf 131952670539816)) (node (lf 29139809902597) (lf 127008023109831) (lf 110620845065368920025317422) (lf 131954818023496)) (node (lf 1925293) (lf 1712209) (lf 3162371) (lf 1925293))) (node (node (lf 13490069641) (lf 32988905898004) (lf 1826911) (lf 10939924496)) (node (lf 1269787) (lf 141300197630113) (lf 136905372803303) (lf 105565330604086)) (node (lf 8412526040113556504708) (lf 8560226109437932765320) (lf 9445818463007429755056) (lf 15772336214)) (node (lf 15906218149) (lf 101553901350691461298487312) (lf 3293463) (lf 15906218149)))) (node (node (node (lf 1089541) (lf 1450033) (lf 1744981) (lf 3227955)) (node (lf 3025491222364862709779) (lf 1548349) (lf 53332689952801) (lf 1335363)) (node (lf 999887088542466190) (lf 55531042086981) (lf 909419) (lf 12885778496)) (node (lf 8486322024707362447522) (lf 5436448837) (lf 1007707) (lf 16913317990))) (node (node (lf 2617434119) (lf 106114751783081) (lf 122609976533143) (lf 3260747)) (node (lf 954862087049461892) (lf 35738356211759) (lf 59930162520101) (lf 100066832859176)) (node (lf 15100813457) (lf 56630687899719) (lf 139104396091597) (lf 16107724912)) (node (lf 792726454291169416) (lf 6375989319) (lf 141304224686305) (lf 792726454291169416))) (node (node (lf 40134926016521) (lf 3691421747) (lf 6510321755) (lf 3195245)) (node (lf 14429642899) (lf 35738356260897) (lf 60480052314150) (lf 12080144436)) (node (lf 55528894341157) (lf 8486466157489704943750) (lf 62129856946257) (lf 123159530176596)) (node (lf 1053944579064430754) (lf 62128917192783) (lf 3252619) (lf 1053944579064430754))) (node (node (lf 1155085) (lf 34638307581975) (lf 6510338135) (lf 105562780467216)) (node (lf 119859250946194) (lf 9445602264933595480224) (lf 136904835915945) (lf 117659958689846)) (node (lf 56628003282983) (lf 647245) (lf 811091) (lf 125359358771296)) (node (lf 4228259887) (lf 123709085556937) (lf 3178789) (lf 4228259887))))) (node (node (node (node (lf 155655) (lf 4228243471) (lf 123709085524113) (lf 3211559)) (node (lf 13892706439) (lf 104465886920854) (lf 123710025195735) (lf 123154966773776)) (node (lf 4093911053) (lf 680003) (lf 136904835899593) (lf 15772074038)) (node (lf 56628540137479) (lf 1695949) (lf 2040037) (lf 136354475212896))) (node (node (lf 4630683653) (lf 35737416605737) (lf 46734747664404) (lf 3227973)) (node (lf 3556941843) (lf 4362575925) (lf 53332488618016) (lf 14362632278)) (node (lf 4362346513) (lf 97926681115943859833552900) (lf 1941613) (lf 13422362691)) (node (lf 22542605918217) (lf 7315628109) (lf 1153060608667254972) (lf 2064491))) (node (node (lf 13355786375) (lf 132503030833321) (lf 122060220711062) (lf 3293521)) (node (lf 1252047976952643590) (lf 11732417495893935570990) (lf 55531914428452) (lf 116559507521576)) (node (lf 417827) (lf 98530627489893313900199942) (lf 7584211047) (lf 116561655005256)) (node (lf 1044931881915941000) (lf 14027448519) (lf 141303956119745) (lf 1044931881915941000))) (node (node (lf 13490004103) (lf 92484965266054652776169490) (lf 6241820749) (lf 3244399)) (node (lf 10134659209) (lf 35738289045536) (lf 130857454854310) (lf 123157382692916)) (node (lf 99517413531813) (lf 43985364631620) (lf 141303419363505) (lf 131955623329876)) (node (lf 7315267629) (lf 53331750395921) (lf 3350935) (lf 7315267629)))) (node (node (node (lf 1597573) (lf 16040468655) (lf 8855378520966094717072) (lf 3162411)) (node (lf 6493974569610265067656) (lf 104465886920854) (lf 15101321423) (lf 136349106503696)) (node (lf 414348759649124364) (lf 1613893) (lf 132506789159081) (lf 13087801408)) (node (lf 100617059377319) (lf 1695939) (lf 2072789) (lf 131956697071716))) (node (node (lf 13221568645) (lf 35737416572945) (lf 1761367) (lf 3211591)) (node (lf 5704425477) (lf 139101174472891) (lf 1153045214564941984) (lf 1335403)) (node (lf 1319057) (lf 117111478853765) (lf 13429734148749317144652) (lf 14362001475)) (node (lf 26391030841352) (lf 15906513101) (lf 7449862207) (lf 16913465464))) (node (node (lf 13355901063) (lf 106114751733905) (lf 6376087635) (lf 3318163)) (node (lf 1237127) (lf 12953575607) (lf 61029808365639) (lf 126455112319016)) (node (lf 1351717) (lf 127007486189767) (lf 7584210991) (lf 126457259802696)) (node (lf 10994736881380318609442) (lf 16040714439) (lf 1157563659344150720) (lf 10994736881380318609442))) (node (node (lf 13490004101) (lf 32988906012708) (lf 139103322218709) (lf 3252619)) (node (lf 10067542152) (lf 106115691323553) (lf 132506789404901) (lf 15772057652)) (node (lf 125906229469349) (lf 128106595147913) (lf 8892402629997261095088) (lf 125358687682646)) (node (lf 7315365933) (lf 62128917192721) (lf 3211543) (lf 7315365933)))) (node (node (node (lf 1335443) (lf 12819226767) (lf 6107619411) (lf 3326251)) (node (lf 1543675923) (lf 8254906427) (lf 1843297) (lf 12080930868)) (node (lf 14966841505) (lf 55531042054213) (lf 9150666052578913616040) (lf 123158187999296)) (node (lf 127005875364007) (lf 1925339) (lf 1745077) (lf 15772467302))) (node (node (lf 1543577607) (lf 91880723694654925561987088) (lf 51682885648406) (lf 3162443)) (node (lf 14295408787) (lf 1564735) (lf 6913040483) (lf 2064419)) (node (lf 15100813457) (lf 47834058006599) (lf 139104396091621) (lf 1925187)) (node (lf 128104984289447) (lf 5436465223) (lf 7382745150) (lf 128104984289447))) (node (node (lf 40133315338247) (lf 7084346957107568115856) (lf 122060556427418) (lf 3309923)) (node (lf 14429642887) (lf 864796144299327662) (lf 60480052543558) (lf 16912810024)) (node (lf 55528894308389) (lf 127008023044231) (lf 1080995317913600174) (lf 136352864600136)) (node (lf 1433763) (lf 53331750412361) (lf 3187075) (lf 1433763))) (node (node (lf 110512261177481) (lf 103366241058964) (lf 53332690034775) (lf 92368640737296)) (node (lf 1270064576834265106) (lf 869299194305052832) (lf 132506789404873) (lf 13087719478)) (node (lf 1368103) (lf 1044945627757707400) (lf 1007715) (lf 131955757547606)) (node (lf 15906349229) (lf 123709085573321) (lf 3326231) (lf 15906349229)))) (node (node (node (lf 1409359877) (lf 35737416622121) (lf 51132995624981) (lf 3277107)) (node (lf 10134659219) (lf 35738222026805) (lf 53332555735073) (lf 1597603)) (node (lf 999903581619568790) (lf 46734412128261) (lf 876643) (lf 15772155968)) (node (lf 8486285992611741450374) (lf 6241787981) (lf 1007675) (lf 16107044971))) (node (node (lf 4764917767) (lf 106114751783057) (lf 14899929286) (lf 3293515)) (node (lf 1237015) (lf 4362592311) (lf 55531981545509) (lf 105564391079976)) (node (lf 15101075617) (lf 47833655336967) (lf 132507057627309) (lf 16643981379)) (node (lf 1044931881915957412) (lf 7449731143) (lf 141304224686273) (lf 1044931881915957412))) (node (node (lf 9740205138888510980100) (lf 3959857203) (lf 6241869909) (lf 3244397)) (node (lf 118209782145171) (lf 35738356162593) (lf 131407277777095) (lf 13087703092)) (node (lf 55528894275589) (lf 1646665) (lf 62129789829200) (lf 125358553464916)) (node (lf 1417261) (lf 53331750395977) (lf 3260675) (lf 1417261))) (node (node (lf 112711552868493) (lf 34088551858214) (lf 6510338127) (lf 13087408144)) (node (lf 2214813717) (lf 1153027620231053472) (lf 128108608430249) (lf 123157516910646)) (node (lf 30239321546759) (lf 745551) (lf 811059) (lf 126458870415456)) (node (lf 7449485359) (lf 132505178579145) (lf 3227941) (lf 7449485359))))) (node (node (node (node (lf 9518817198302440767492) (lf 7449600047) (lf 132505178546321) (lf 3227943)) (node (lf 927837190414786694) (lf 12752183462) (lf 15101321435) (lf 126453501706256)) (node (lf 6241624097) (lf 811075) (lf 128108474212521) (lf 131953610063926)) (node (lf 88858040197222780681601030) (lf 1679555) (lf 2040021) (lf 16913268832))) (node (node (lf 4630814725) (lf 62125695672361) (lf 50583239688212) (lf 3293509)) (node (lf 5704425491) (lf 4362575917) (lf 123710025212113) (lf 15033720928)) (node (lf 6509830161) (lf 117111747322053) (lf 62129722662989) (lf 13423370312)) (node (lf 26940786647049) (lf 3984911095072614285324) (lf 8255299679) (lf 2064619))) (node (node (lf 11208351879) (lf 106114751766673) (lf 1794139) (lf 3342673)) (node (lf 1237139) (lf 106115691405495) (lf 59380406452260) (lf 117659019165736)) (node (lf 811043) (lf 98531217785703672605851654) (lf 62129856897103) (lf 117661166649416)) (node (lf 385069) (lf 14966989007) (lf 141303419248833) (lf 385069))) (node (node (lf 110512261111943) (lf 1482805) (lf 123709890978005) (lf 3285391)) (node (lf 87970997764232) (lf 35738154827808) (lf 1071984270166769830) (lf 125356405981236)) (node (lf 95119098552453) (lf 40136872591368) (lf 141303419314353) (lf 136353669906516)) (node (lf 4094009381) (lf 62128917192777) (lf 3178761) (lf 4094009381)))) (node (node (node (lf 1204359) (lf 12819226791) (lf 5839167571) (lf 3195179)) (node (lf 7674638256168252850312) (lf 4228358203) (lf 14967070935) (lf 16912613392)) (node (lf 414364153214615564) (lf 46734412161093) (lf 136904835670185) (lf 109964048269376)) (node (lf 100616656707719) (lf 1794255) (lf 2072757) (lf 136354743648356))) (node (node (lf 11074183301) (lf 62126769446953) (lf 52232641470487) (lf 3227975)) (node (lf 5704687637) (lf 106115557138605) (lf 9445746397716005126304) (lf 1925283)) (node (lf 1581217) (lf 125907571875973) (lf 13429734148749317144620) (lf 14362894422)) (node (lf 26391030824968) (lf 14027432077) (lf 8188182622) (lf 26391030824968))) (node (node (lf 13356032135) (lf 132504104607913) (lf 14967087323) (lf 3342687)) (node (lf 1499287) (lf 12953575599) (lf 61029808365607) (lf 11275165736)) (node (lf 29140078370853) (lf 127008023060679) (lf 7449927759) (lf 13422649416)) (node (lf 1433773) (lf 13893165199) (lf 1157563658807279808) (lf 1433773))) (node (node (lf 110512261111941) (lf 32988906012692) (lf 139103322218701) (lf 3187075)) (node (lf 10738647176) (lf 141300197744817) (lf 128108608659657) (lf 131953475846196)) (node (lf 125905424130181) (lf 1044949476249747652) (lf 9445818464107209818288) (lf 126458199326806)) (node (lf 11879686309) (lf 101553310987325458780586000) (lf 3227927) (lf 11879686309)))) (node (node (node (lf 1597587) (lf 16040583343) (lf 5839151123) (lf 3178801)) (node (lf 3422740499) (lf 4501284810151336230938) (lf 53332690051153) (lf 12215148598)) (node (lf 14966841499) (lf 46734143692805) (lf 1925227) (lf 125357211287616)) (node (lf 127005875298439) (lf 1053962173398220994) (lf 2039929) (lf 131956831289446))) (node (node (lf 2617319431) (lf 91882494582086001678942224) (lf 47834259308566) (lf 3195211)) (node (lf 12147925125) (lf 35738356244535) (lf 106993846205060452603936802) (lf 2064547)) (node (lf 15101075617) (lf 56630151028807) (lf 132507057823949) (lf 1925315)) (node (lf 128104984289445) (lf 6376005711) (lf 141304224751841) (lf 128104984289445))) (node (node (lf 40134925950983) (lf 8855301943827497320616) (lf 1810525) (lf 3342691)) (node (lf 14429905047) (lf 1581121) (lf 60480052543526) (lf 100067638165556)) (node (lf 55528088969221) (lf 7896134315035445444742) (lf 1076488969238724782) (lf 16913072200)) (node (lf 1925295) (lf 62127843434569) (lf 3195139) (lf 1925295))) (node (node (lf 13490266249) (lf 1499191) (lf 6510338139) (lf 98965710602256)) (node (lf 12550627475) (lf 1153027620231151792) (lf 132506789404841) (lf 109963377180726)) (node (lf 30239724216359) (lf 1044949476249747592) (lf 1007699) (lf 136353804124246)) (node (lf 1433647) (lf 132506252353743) (lf 3277083) (lf 1433647)))) (node (node (node (lf 2483101701) (lf 62125695688745) (lf 51132995510293) (lf 3211583)) (node (lf 10403094675) (lf 4362575931) (lf 53332622934096) (lf 13423108168)) (node (lf 999903581619536014) (lf 55531042021381) (lf 1007723) (lf 131954281152576)) (node (lf 8486322024707295297670) (lf 7315529805) (lf 17249050813) (lf 16108052592))) (node (node (lf 4765048839) (lf 132504104607919) (lf 122060220711062) (lf 3342667)) (node (lf 47832446984211) (lf 4362592303) (lf 59930162274341) (lf 11274838056)) (node (lf 123708011454609) (lf 56629748359175) (lf 139104127590605) (lf 16644595832)) (node (lf 8560081976655523119240) (lf 5302181903) (lf 141304224555201) (lf 8560081976655523119240))) (node (node (lf 9731907719) (lf 3557187603) (lf 53332555767885) (lf 3309933)) (node (lf 12282159239) (lf 35738289143856) (lf 128108608413863) (lf 109963242962996)) (node (lf 88253503491431971867082756) (lf 44535120453701) (lf 62129789829168) (lf 126458065109076)) (node (lf 3288703013) (lf 62127843418185) (lf 3293443) (lf 3288703013))) (node (node (lf 9731956871) (lf 34088551858198) (lf 6376087639) (lf 109960827043856)) (node (lf 6241624091) (lf 1153027620096835744) (lf 136905372803301) (lf 125356540198966)) (node (lf 56628540153895) (lf 876623) (lf 679987) (lf 15033262176)) (node (lf 4228243495) (lf 132506252353741) (lf 3309861) (lf 4228243495))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ca3d7c33b0865 0x10d23d8c34108f2 0x15dc2d947b3881e 0x13642be82808f6b) (w 0xb0c0bb827c8f6f 0x17ec3088161039a 0x174c2ec85d50bb6 0x15142d847b9800e)) (q (w 0x1ef62bc827e8f77 0x9fa3dfc57f0869 0x103c21147c184b6 0x31c06680188f87) (w 0x1bc429a86e68f8b 0x163c3d647c78dde 0x16dc38a47c98b12 0x171439147cb8b72))) (q (q (w 0x1c8a2e2c7cb0f0e 0x3ba3e5c787026e 0xb3c0ed47cd8262 0x4bc07742c98592) (w 0x1f4625a84d48f9f 0x18da3e9c40f0865 0x1f3c38a47d58ce2 0x16623ebc0ef0262)) (q (w 0x15ec26247d98a1e 0x1c3c28387168fb7 0xd3c22145078d7a 0x1f7e00e82708fbb) (w 0x16ba3f0c48b0881 0x1f9621987e38aee 0x16ca3f3c40f0849 0x17b406147e9857a)))) (q (q (q (w 0x1fb62f680c48fd7 0x9c23f7c24303b5 0x7c00e87f184b6 0x814100827c8fe7) (w 0x81615e82e48403 0x1bc23fac4030965 0x16923fbc5890b06 0x17842f945358a6a)) (q (w 0x160c2c687668bc3 0x1fe62c686e08be7 0x15142b047fb8b1e 0x184c326863c8ffb) (w 0x1f923ffc1cd0706 0x621dfc3bf0782 0xad414443c186a2 0x7342f286148fcb))) (q (q (w 0x20063da84328c2b 0x200e166818f0509 0x17ba402c57d0989 0x15142da45ef8cda) (w 0xdd41d48376900f 0x17d62f285f48753 0x1ace359873f0031 0x1cfe372813d0db1)) (q (w 0x1c421e0c30b0781 0x702404c75b027a 0x1692405c1490296 0x122c21f480d8a4a) (w 0x20462cd85b2901f 0x462409c5790b65 0x15fc2124815813e 0x184e30981cc902f))))) (q (q (q (q (w 0x206627e81930385 0xa2a40dc3cd0aad 0xec41cb481d8322 0x12c425983cb089e) (w 0x20862a185b4903f 0x344352872f0f89 0x52c14586968f8b 0x143412781c29047)) (q (w 0x209e0aa8272904b 0x9ba414c2bd05c1 0x1cc074482b84b6 0x20be02880f0905b) (w 0x9f2418c07301dd 0x20d612d8833857a 0x10ca41bc15504d9 0x15fc137483988f6))) (q (q (w 0x20f62bc87e89077 0x210623d883f9066 0x1762421c2a505cd 0x1c30888458cda) (w 0x1c4228638908f 0x9c0d548458706 0x212e12d826c9093 0x1292426c66d0c71)) (q (w 0x96c13e484f88c2 0x214e0aa84c490a3 0x13022f1c5e50bc5 0x215621085e58af6) (w 0x215e23d81290941 0x108a42cc1550351 0x2176230885b815e 0x166242fc155098d)))) (q (q (q (w 0xc54387486189be 0x14f41cb48638e2e 0xc2c2b8856b078a 0x15c40f8856890cb) (w 0x128a433c5690a82 0xc54210486987da 0x176c2ec800690d7 0x83c10582f68bb3)) (q (w 0x9c42bf842285ef 0x21b618a83668bb7 0x21be36f83150dcd 0x1bda438c6150cd5) (w 0xda2439c6ff062a 0x211c0e6487587ce 0x21de1f38364908f 0xe0a308c6110399))) (q (q (w 0xaac0ed46398c72 0x21e61f384a48557 0x216243dc31506c9 0x205c138487d845e) (w 0x2206230849e90ff 0x220e1f383ed0cfd 0x1282413c2a5104d 0x117c210488588c2)) (q (w 0x17542e98006910f 0x1fdc0aa87908ba7 0x11843e145d58b0a 0x222e23084229113) (w 0x81c2a982b910e1 0xa02438c5af0b66 0x27c07d488d84b6 0x22460aa81aa911f)))))) (q (q (q (q (q (w 0x222242bc46110ad 0x1da4444c779015e 0xc54057887e9127 0x1d5c36a87910baa) (w 0x1fdc2c185850ed2 0x160c449487f8322 0x21fc2c387f7069e 0xebc205487f8b0e)) (q (w 0x1c8a449c08f011a 0xf9c3d585c3106a 0x1d5c199887b02ea 0x16143c885870ed2) (w 0x21fc1a785830e16 0x3ba430c8610fee 0x2f4140487f825a 0x1da44308888912b))) (q (q (w 0x21863fb85830b0e 0x3aa444c0a301d5 0x27c08d48978246 0xe0c3ea864a9133) (w 0x1f5610880868c97 0xb9a44dc07701e1 0xabc155489d845a 0x227e24584aa8557)) (q (w 0xa22450c3c50955 0x15f426148a3819e 0x15ec26a48a584e2 0x8f415548a7886e) (w 0x23a454c2fd05f2 0x15142d748ab8102 0x22be244843c915b 0xaaa458c0dd0885)))) (q (q (q (w 0x1092459c2b10f4e 0x13c14548b590c6 0xf342aa48b7809a 0x153c2a887fe9173) (w 0x22f62bd84d89177 0x67245fc4570951 0x10c07748c1841e 0xa2445b88c09187)) (q (w 0x230606b84430516 0x157a462c54509a9 0x15d426a48c78a8a 0x11bc1fd84b29193) (w 0x233623984b09197 0xbe417f82490591 0x234624584b0919f 0x2304411c0d71045))) (q (q (w 0xfdc24484b09183 0x110c26f828a91a7 0x3bc01480ea91ab 0x13ce279859891af) (w 0x16c46cc3eb06d5 0xb2410582fc91b7 0xb2246ec2af0556 0x237e17c82ff048e)) (q (w 0xb2411e80810431 0x237c15782ab11ba 0xb2c12481da8433 0x237617c82ff058e) (w 0x76a470c33b0871 0x15143af48e3858e 0xcec21b48e58eca 0xeb61d684b291cf))))) (q (q (q (q (w 0x13a22f1c5e3000d 0x16c1b548e989da 0x23b6109828691d7 0x135a477c3eb0ff9) (w 0xad414248f1896a 0x16d447ac17511e7 0xa14108811e91ef 0x82c142421185a6)) (q (w 0x23ee25a84d891f3 0x8c43d548fd8676 0x8c43b248ff8d1e 0xb2417e49018d02) (w 0x9dc4114903826e 0xacc15681da9047 0xb2c47c82fc920b 0x241e166828491f3))) (q (q (w 0x242633d82310e3d 0x1892485c0cf01d5 0x21361918383109a 0xabe157824905fd) (w 0x24363ab83150f21 0x66a023c0470fa9 0x148c2ab419b8296 0xd6e185835a8aaf)) (q (w 0xd5a1acc30b06b1 0xc2419843578616 0x6660a581988663 0x6720cfc14b033d) (w 0x148c2aa419d8296 0x150629085408aab 0x5ca0b8c14902e1 0x148c40d41738292)))) (q (q (q (w 0x17562c185d48fab 0x14b240dc5231171 0x1464299452d8a32 0x14c628c85308a67) (w 0x61a297c5190a5d 0x50c0c541878286 0x50e0a181888317 0x10620c4c14504c9)) (q (w 0xc041924265860a 0xc8e1808322864b 0xd221a2c3030689 0xc0c1a343498606) (w 0x57e0a0815e868f 0x154a190c3010641 0x147425b44198a36 0x5860a08160896f))) (q (q (w 0x200a0b1c14102c5 0x19c40c40df81be 0x200e184881e8aa7 0x237a40cc1d310c9) (w 0x12041df481f8266 0x219628d88ba877f 0x230210cc1330431 0x5043dc48b984ee)) (q (w 0x177e2ef80068f73 0x1a2ebc5d7000d 0x18340e640078bba 0x73630781cc8bbb) (w 0x622306c61b0311 0x18d41c141898c3a 0x186e31b83828c1f 0xe0a30ec63b0705))))))) (q (q (q (q (q (q (w 0x18fc1c146358c7a 0x99632482648707 0x12da31bc653096d 0x195425b463b8cae) (w 0x12de32884b68c7b 0x180a2f5c66f0bd5 0x19bc31546038cde 0x177633785dc8c57)) (q (w 0x12da307c66f0c1d 0x19c432d44b78cde 0x175e33885d68c7f 0x186a0e6c6710399) (w 0x19b42fe461b8ce2 0x181e33686068bfb 0x18ba312c66d0c49 0x19b4306462f8cda))) (q (q (w 0x18de33686368c1b 0x1872003c667000d 0x1934313461d8cce 0x18c632686308c4f) (w 0x177a322c64d0c89 0x193431a45df8c9a 0x180631086008c6b 0x182a2fcc6210bf1)) (q (w 0x18842f4460b8c42 0x188639b80188bd3 0x621c6c38d0031 0xc2c00c43098612) (w 0xe1e1c380188617 0x621c9c3930031 0x1ccc00c46498d82 0x194639380188c9b)))) (q (q (q (w 0x62329c72b0031 0x1d0c00c46558e1a 0x196e39d80188caf 0x62333c72f0031) (w 0x1cc400c466d8dea 0x19c636e80188cdf 0xe5a00cc67d0031 0x1a741cb4017802e)) (q (w 0x3600683968cfb 0x19f2009c013072d 0x1abc31043978d5e 0x18ee0a3863a8c43) (w 0x12da31ec1470c79 0x51c31b44b7828e 0x18de3488648828f 0x1942324c6a90c99))) (q (q (w 0x1a8c329464d8d3e 0x194e34c86548ca3 0x196a32ac6b70cad 0x1a9433346578d62) (w 0x199e34b866c8cb7 0x19c2336c6a70cdd 0x19cc00c466f8d2a 0x19c60aa88a48033)) (q (w 0x19ce0aa880504d9 0x54c12f825d108d 0x1aca33ec27304de 0x1e8c0068013002e) (w 0x34c06483088d33 0x1d5c02d81ae8d3b 0x13a22eac5830baa 0x23dc478469f8322))))) (q (q (q (q (w 0x7bc0b946b38a8a 0x64c27e85530382 0x1b0605784248aa7 0x1b76201850d06ed) (w 0x14640f283a30ffd 0x1ba237ac4c3098a 0x1762386c6df0676 0x10d421c8417067a)) (q (w 0x1bbc2a286e88e4f 0x1a7418583748e57 0x139234ec0c901a6 0x91c471472f8322) (w 0x1cc617f82f9047a 0x8f4399c2cb05f9 0x16c2398c731120a 0x104442247378a86))) (q (q (w 0xf9c1b5473b8826 0x21160a684c48e87 0x1084051857b04ea 0x205c13748a5884e) (w 0x5ec0c08846902f 0x91c11e81da9177 0x15140bf84d6847b 0x11dc4084247896a)) (q (w 0xf6c1f183829183 0x237e0bf88f087b7 0x157a471c22f05cd 0x28247bc5190a36) (w 0x11641c140db81b6 0x18d432f8532921f 0x244e131827e9223 0x38448ac2cd0511)))) (q (q (q (w 0x246622c8420922f 0x116448dc4770941 0x12f40c581a8923b 0x203622b880c923f) (w 0x246a490c051035d 0x248e1ed891b88b6 0x1a62492c17f09b1 0x231234cc491091e)) (q (w 0x5c32948c5896a 0x9f2493c00d0026 0x5f414049298af2 0x24b622b84229257) (w 0x1292497c2cd05e9 0x16c2498c46107c6 0x16d2499c1fb03fa 0x14c249ac1fb03fa))) (q (q (w 0x24de28c860f0cb2 0x7ec0fc89291265 0x8e42ee86169253 0x24e630786408473) (w 0x794298493b87e2 0xc842f18628927b 0x130a190c301004a 0x15f426c493f8a3a)) (q (w 0x250e0fd827c9283 0x23c24a2c03d09b1 0x130a4a3c1fd03f2 0xec4a24949896a) (w 0x252e25a84c0928b 0x25361d083a5098d 0x19824a7c27b1181 0x24f628c893d0c2a)))))) (q (q (q (q (q (w 0x254628f851b0b5d 0xae44a9c59d0b65 0x255e1d284c092ab 0x138a4acc5950ed1) (w 0x12d44a2495b869e 0x128c1dc85ae92bb 0x146449f495f88fa 0x5c0098648927f)) (q (w 0x163c4ac4961801a 0xac435b88b292b3 0x258e15a85b29167 0x10fa4b2c0e10519) (w 0x1c74493496788e6 0xe6c1cf8854924f 0x259e199896692d3 0x199420c496b817a))) (q (q (w 0x25b62ce85b08ccb 0xa32087c0f5021d 0x5c185496f82ea 0x25ce335841892e3) (w 0x25d61a4862f0c71 0x25de10e82250c25 0x5c00680130cb5 0x38c22149798ee6)) (q (w 0x1ffa4bec35112f7 0x1044210497f92aa 0x20f641e827e9303 0x130a4c1c4b50989) (w 0xccc21f498583ca 0x11f423b8634930f 0x11f423b86389313 0x246620889189317)))) (q (q (q (w 0x86445482170555 0x76a099c133103e 0x25c210cc249047e 0xde2155c34b06a2) (w 0x124421e48a98656 0xcc41ba49718696 0xaf441e498d8752 0x138c1098198907b)) (q (w 0xb41b7498f89d2 0xcc41b7402d86ee 0x264e19883709323 0xd124a3c94705c9) (w 0x60c13e4995807e 0xa024ccc2bb132f 0xed426a499b830a 0xcfc0c3499d8772))) (q (q (w 0x26860c68286933f 0xd624d1c1eb02bd 0xd5a26ec4dd079a 0x269602683cb0876) (w 0x269e00385f10185 0x142628485c30b31 0x22124d4c3e90945 0xfd425849ab8252)) (q (w 0xd6a4d7c48d135b 0x2dc07849b18796 0x3c03c49b380da 0x235c07580ef0176) (w 0x16940f8825880f3 0x86439941f185fe 0x86646e82ad120a 0x12244dac04506b1))))) (q (q (q (q (w 0x1f824dbc4410886 0x35c22049b981a2 0x8662de82189377 0x3c24dec3e70945) (w 0x35c22149bf80d2 0x11041e583589383 0x33407749c38886 0x271e02f812d138b)) (q (w 0x3c24e4c06901d9 0x3aa4e5c0eb0082 0x188c19149cd81a2 0xef41a349cf8ba6) (w 0x274e043811e93a3 0x139245ec8bd0f5d 0x23b24eac4e310c2 0x12c0ce48ed842e))) (q (q (w 0x27662a585ae93af 0xf0a4edc1eb126d 0xefe2a58335077e 0x4821e1c3150989) (w 0x100c2b9412181f6 0x4fe09f873093bb 0x109a2f2c5e50849 0x100c2584731862a)) (q (w 0x278618e842693bf 0x278e224844d0845 0x11024f2c2bd04fd 0x4c425649e781a2) (w 0xc04182842493d3 0x163c39486db015e 0x1f9a4f5c7410b1a 0x114c25647e7815e)))) (q (q (q (w 0x4a4414445188a2 0x12aa414c2a508a7 0x102425749ed826a 0x5b413a49ef8b76) (w 0x228624488a082db 0x27c61828303086d 0x47a4f9c1b109c9 0x9ba1e4c4b10792)) (q (w 0x4bc07549f5815e 0x27e603b80ec93ef 0x12c24c8c02d1321 0x4bc17c43f987f2) (w 0x11041e5844293f7 0x27fe09e80ea93fb 0x39a500c12d1059 0x186411b4a0380e2))) (q (q (w 0x281611682e4846f 0x1102503c25b0b01 0x21aa504c43d009a 0x12c2214a0b88c2) (w 0x1662507c4e9141b 0x163439444ff89fe 0x284e05787c29423 0xa941374a1588ae)) (q (w 0x286616482f4942f 0x8cc50dc12505c9 0x4f42df84ac943b 0xeb61d685a4943f) (w 0x28c510c2a51055 0x289624684b09447 0x12aa513c0a301d1 0xaf416f4a29891a)))))))) (q (q (q (q (q (q (q (w 0x28b603683709457 0x2792517c13d0961 0xfac2b049e584b6 0x1662519c2331463) (w 0x8bc2b0450b8a16 0xd3c507898e946b 0x4a4421498f89f2 0x144e0d08512941f)) (q (w 0x139251bc12905c1 0x123c2204a398332 0x28f609188849477 0x3ba51fc40306f1) (w 0x290e0698a4180ca 0xa12522c5bb0a69 0x9a42c0496392c6 0x291e06b87cc84d3))) (q (q (w 0x3ba524c0451381 0x4c40754a4b80ee 0x293e303818a949b 0x1942528c7bf0501) (w 0x1d8c009800d002e 0x836106855494a7 0x10da11dc23b0fdd 0x10a419847ef881e)) (q (w 0x11241c143318062 0xb0c3ff4429874a 0x2c42f14a558582 0x27444c4a578152) (w 0x3ee14c80fa9133 0x29661fa83fb0025 0x11c52dc0cf0509 0x3ee07d811a94bb)))) (q (q (q (w 0x96c12f8027134d 0x269e20f826f04e6 0x1a7a52fc0d7087d 0x24ac0b04a6189e2) (w 0x18442ef85fd0182 0xfc21b4a638c26 0xd1a532c0c10502 0x103c4734a67876a)) (q (w 0x268616589a094d3 0x1ad2535c0e10515 0x14942614a6d8b1e 0x102409d808e94df) (w 0x1f8e3f1843494e3 0x2862539c12710d1 0xf341ab4a19825e 0x59c0e243cd89ca))) (q (q (w 0x29d6152826c82cf 0x5140a080af04e1 0x127a0a0ca6d0d26 0x4e417e414588f6) (w 0x29b603b80e88d27 0x1ad253bc3c70965 0x5060a086a10b1a 0x257c1da85771071)) (q (w 0x142e2e1850a8d43 0x203235ac2a504e5 0x32c3ee480d8536 0x29e606b881c92bf) (w 0x12c21d6c46f0759 0x15a253dc13b0812 0x27da53ec5430a4a 0xc1c31e4a7f817a))))) (q (q (q (q (w 0x51e18381468c7b 0x12da31dc3070c75 0xec41984307860e 0x10a628c84288663) (w 0x154a25bc00f1385 0x146448845538012 0x4fe2df813e9223 0x154a1dfc481077d)) (q (w 0xe744b4455380ce 0xefe1eb83be92d3 0x26361ba80311319 0x1082540c1550fe1) (w 0x15c39d8a57121e 0xd941b383dd07aa 0xe0a487c1410162 0x214a541c45908be))) (q (q (w 0x9a42124853896a 0xdc49b873b0b36 0xd9c1cf81eb003e 0x131446288fb06ca) (w 0x7e0a084b50982 0x19cc435880d10bd 0x2544a2884684d3 0x9c413681fb051e)) (q (w 0x96c42882810352 0x9b2406c14102fe 0x96c40681a903c2 0x27ac12d87df02fe) (w 0x20361d189368fbf 0x6ac46f851b0fbd 0x16023efc4b502fe 0x57413848478c76)))) (q (q (q (w 0x2a1e207886a950b 0xa024e7c141139d 0xa4413e4a8982fe 0xcec26a4291851e) (w 0x2582546c4b51517 0x15ec21149618f16 0x3c00480ba951f 0xc4429384c09523)) (q (w 0x98c1404a938af6 0x77c0b14a95817e 0x26fe05b89be952f 0x2a6606580b301d5) (w 0x19b254dc13d01e1 0x226a54ec0cd018e 0xfa43a94a9f825e 0x7ac2984aa187da))) (q (q (w 0x2a8e2bd84c50982 0x4c00680170031 0x29dc2564aa58d12 0x7e4101856094ef) (w 0x27662bb89d8954f 0x15742b081e51221 0x99622682649553 0x9fc13e803b0189)) (q (w 0x104022843e9557 0xe8c29487fe955b 0x2abe0a084c50986 0x18600480611325) (w 0x264e2cd847f0b5d 0xd1a558c7bd0b61 0x24b42554ab38c66 0x11fc24087fe925b)))))) (q (q (q (q (q (w 0xe742504ab58282 0x5044384ab78946 0x21960a0886490e3 0x22ea33ec1410cf9) (w 0x50437a48bb8282 0x174e0a085d28deb 0x175a003c141000d 0x50439d45d78282)) (q (w 0x178e0a085e28e77 0x177a2ecc1410bb1 0x50430945df8282 0x18560a086148c27) (w 0x1772308c1410c21 0x5040e645dd8282 0x1c9e0a08726839b 0x1ffa4bfc14112fd))) (q (q (w 0x5044bb47ff8282 0x8e60a0823892ef 0x24f2190c1410641 0x50452a493d8282) (w 0x269e0a089a694ab 0x298a52bc14114ad 0x18240a141418282 0x177c3094a638bbe)) (q (w 0x24ec11487fe9573 0x2af62518ab71577 0x2afe0c884f109c9 0x2b063b681550d8d) (w 0x2b0e3ab83e90d1d 0x7be0f981ef0ad9 0x17fa0f9c5d30bcd 0x61a2f3c1610bbe)))) (q (q (q (w 0x16d2562c6110c0e 0xf9c2b04ac78902 0x2b2e23d85b49593 0x19b2566c06301dd) (w 0x1e0400b800d0026 0x2b462f18382959f 0x9c2569c0dd0881 0xac0de4ad582aa)) (q (w 0xd6421f402b8386 0x9bc01185e695af 0xedc2ae45e784da 0x131a56cc54b0b5e) (w 0x131e18a842504d6 0x2b6e24083350865 0x9b23f5c5d70fd5 0xd542744add82b6))) (q (q (w 0x7f420c41938326 0x27d615289f495bf 0xdc2570c30f15a1 0x2b8e196842b0052) (w 0x169422b80af084d 0xbbc3d383150a42 0x6442754ae585d2 0x256c3e1877295cf)) (q (w 0x176a574c52309fa 0x2ba657486d102aa 0x2bae22b85a50f4d 0x2bc177852115d2) (w 0x2b961748ae50ea2 0x1e9a574c0bd01dd 0x2bbe3c58aed8b16 0x14845754ae595ca))))) (q (q (q (q (w 0x2bc62c687a695d7 0x2b965728af38ec6 0x69407380a30fe1 0x96c13f8851017a) (w 0x5540d74af580a2 0x148c0db89f295ef 0x139402784e2836f 0x22dc27549f38a46)) (q (w 0x1e9a45bc523032e 0x2bee3768af98b1e 0x18bc1a34ae595ca 0x5fc13e4afd8c72) (w 0x5544b04aff84b6 0x1443d3858b035e 0x2bfc38280d301de 0xad41ca83910716))) (q (q (w 0x2c0e3e087049603 0x18c07780bd01a6 0xad410d8b010da2 0x1bb4572879505da) (w 0x1dc1ac4b0195f2 0x25e406580ef0886 0x163422b87631426 0xe541c8838b0b4a)) (q (w 0xbbc17687a70a42 0x2be43768ae505d2 0xa2a177cb010c42 0x2740784b058192) (w 0x2bfc3824b0781de 0xbbc368819d160a 0xad40eb8b010c42 0x2be43768ae50f2a)))) (q (q (q (w 0x2b96066862085df 0x2c0606480d30c41 0x235c05e82b504fd 0x1bb412d82ef05da) (w 0xbb6166870515f2 0x1292177c0c115a1 0x16f43d34b05824e 0x3bc06a86209613)) (q (w 0x261c26d4b0b960e 0x23361e988cc930f 0x6b2282c5050b31 0x29240ce4b0d82fe) (w 0x1445868705050a 0x1f3c36884cb03ae 0x25e406882ed0436 0x2c3e1c58391072a))) (q (q (w 0x275e14389d70511 0x3bc58389b315c9 0x1d445868051025e 0x2c3c577821b11fa) (w 0x275c368870502fe 0x2b9626582ed03ae 0x86c0d4817514b5 0x1b44577815505da)) (q (w 0x2a6a587cae50dda 0x5fc0d44a9b8172 0x1bb40aa8b0f0e0a 0x1b44577821b15ca) (w 0x2b3c1f6856095cb 0x168c2594b0f8b7e 0xfb43c0813d05f2 0x3c22d1c56107a6))))))) (q (q (q (q (q (q (w 0x86c2d14b118172 0xe441268aa505da 0x1e9c2a2838b072a 0x2c3c572824f0f3e) (w 0xe441268aa50436 0x1e7c2a2838b072a 0x168e3d38ae5049e 0x1322559c5e31565)) (q (w 0x2baa572c521036e 0x28c07882f305e2 0x2b9418684250842 0x1e542c8876300ee) (w 0x160c3d34aeb8b46 0x2bde02d8af6961f 0x13d4276875112c2 0x2c4e1ca83910716))) (q (q (w 0x6b458ac17509c9 0x94c552821b00b6 0x168c3ca824f0da2 0x148c1c58391072a) (w 0x1fc405180f0962f 0x148c2724b19834a 0xa2258dc5a30f2a 0x18840cc8b1d8192)) (q (w 0x1e2c264832f13e6 0x5d40d4814d02aa 0x14840eb821b1636 0x1e5412786d105da) (w 0xcbe58b87510b46 0x2bac3b9840f0ec5 0x1e54291895b0b22 0xccc2714aeb8b46)))) (q (q (q (w 0x2bac3a883eb06ca 0x1e542918ae5061a 0xe441268aa50b46 0x1d8a572c38b072a) (w 0x138c199887b0b1a 0x1e9c29185a30f2a 0x934552875107d6 0xcbc3cf8ae512c2)) (q (w 0x2bae1c8838b072a 0x7040b9802f153d 0x2a7e03b826703a6 0x4bc08c888f01cd) (w 0x1c1412d8281017a 0x21c54f81750322 0x2b9457580770aa6 0xbb40ec81d7049a))) (q (q (w 0xe441ca85a30f2a 0x466133832f0f3e 0x2f406b87ef0ee5 0x1d8c19981990512) (w 0x1e2c2c884e313e6 0x1b440eb817510b2 0x28c41741998a46 0x4640cc84e4865f)) (q (w 0x1e5417685230436 0x2a43b141198b46 0x94c5898aa48333 0xe541c8838b0436) (w 0x2ba2129c5a30f2a 0x96c0d6828100a2 0x154c0288b188aa7 0x75c0e982590272))))) (q (q (q (q (w 0x1b4410d811904a6 0x10d42d58580905f 0x51c0688773082e 0x2f413f82c10c22) (w 0x3cc08e4a9f8a2e 0x105c21a809b08e6 0x2a7c07740f3817e 0x168c2a9817704b6)) (q (w 0x86c0d7814f02aa 0x18e41878366953f 0x10bc22682650692 0x9fc2d9854b0b02) (w 0x18cc160896d0b3a 0x178c00387b90c7a 0x1882132c5d90bbe 0x24c54f805f00d2))) (q (q (w 0x1e2c277875104ca 0x6bc0aa814f02a6 0x86c2a9817d105e 0x168c3ca87350a2e) (w 0x96409c879f04b6 0x74c08c86d104a6 0x296c382425383ae 0x94e176825304b3)) (q (w 0x39a132cb010511 0x554577444d819e 0x5d436881a90aa7 0x127a129c2530436) (w 0x9fc56785ad0212 0x39c17c80bd0b7e 0x1fc413680a30536 0x2fc21a482f84b6)))) (q (q (q (w 0x2b9619984ea953f 0x148c41784bf06ca 0x1e541ca83910716 0x1292417c7a707d6) (w 0xbc456785a508ae 0x20bc091813d05e6 0x15840dc81b50a42 0x1d441f585630f4e)) (q (w 0x86c1268aa509fa 0x13c44b0824f0f3e 0xe2c1ca811904a6 0xbb42d187950722) (w 0x35c06983568373 0x6e4382828509d6 0x46412984fd036a 0x1e5417683910a46))) (q (q (w 0x12409041198b46 0x3aa090c00f009a 0x3aa0dcc0b3018e 0x11c42564253816a) (w 0x46608c8afa85db 0x95a025c04b1185 0x75c0e984f509fa 0x2d407642f38232)) (q (w 0x16543b145a38196 0x230e06b80ee905f 0x10242b485bb0f4d 0x95412b85230a42) (w 0x15a60eb81d30232 0x4824b0c52309c5 0x75c0ec82d5072a 0x148c58a88408243)))))) (q (q (q (q (q (w 0x1c1438e85690f02 0xd5451c45698232 0x75c29185690ee6 0x35c43f456992c2) (w 0x1b4410d81ad00a2 0x4640eb81d304aa 0x148c2b484e502ea 0x1cc067887e9083)) (q (w 0x75c08c81d304aa 0x15a44f9884106ae 0x2bea2b4c9610722 0x46438e821b1086) (w 0x1e042458a7a9083 0x159c12a88410252 0x75c0e982570ad2 0x1bb22b3c1190e3a))) (q (q (w 0xd9c0aa8315105e 0x20be3c586d1035e 0x2b42420c7eb086d 0x2541ce8449076e) (w 0x1084219843706ca 0x145c2078315084a 0x20bc02c8af30e6a 0xe4419983570066)) (q (w 0x1e2c3a886d10436 0x55457d482f8ee6 0x20bc27581750352 0x1b4410d85230ace) (w 0x15a4276878b05e6 0x75c08c81d304ae 0x117423286388acf 0x148c39745698bb2)))) (q (q (q (w 0x20be409827c8e5f 0x2f413a888f0239 0xb94141829b0246 0x6c416a82bd1456) (w 0xe540ec81d702ea 0x1c7413b85670436 0x76629184e50232 0x1c7410d82a505bd)) (q (w 0xaf40ec86ed0232 0xc2a0ecc1190e3a 0x9d405b80b30242 0x6dc27582a50dda) (w 0x6d413b86af0a46 0x159c0ec82df0536 0x46438e82bd0436 0x48406b87048243))) (q (q (w 0x22dc1ab41b78882 0x1cbc27582f3036e 0x148c09087050322 0x258a090c5670722) (w 0x1c120dbc12108e6 0x10cc2bb81b70fd2 0xccc23981190e3a 0x1dcc0278121134a)) (q (w 0xaf440041b786aa 0x79c0e641d98e0a 0x166c0a18aaf0c0a 0xec2a5854d0aea) (w 0x28ac4aa85b50fd2 0x145c15e882f107a 0x684265821b0e6a 0x13c43c5812108e6))))) (q (q (q (q (w 0x46438e84f70f3e 0x20fc38e42d58ace 0x5d409084730232 0x1abe16a852309ca) (w 0x1abc38288d50e5d 0xe444d281b706ae 0x2b9a0dbc1210ace 0xb5427346af8a46)) (q (w 0x159c35787050a46 0xb540ba883e85ab 0x46438e86af0e0a 0xb5609084730ace) (w 0xd3c39781d90ee5 0xb5419981b705e6 0x1c742b3812108e6 0x33c3e641218232))) (q (q (w 0x1a220ecc077036f 0x1514095879f04a2 0x26744cc87fe85ab 0x15d42cd839f03da) (w 0x231c2b0896d0af2 0x1cd428b85450f76 0xaf409087950436 0x1a22179c1190e3a)) (q (w 0xbcc3cf8251024a 0x86c15e8a2b05ca 0x1c72179c1190e3a 0x109a2b3c119054a) (w 0x28ac12c426b84d6 0x86c2b382df056a 0x1e2a12cc1190e3a 0x10c414148018b26)))) (q (q (q (w 0x96612c8afa907f 0x21fe0f381ed0985 0x1a22447c0d101cd 0x1ed43d748b780e2) (w 0x25860bf885891ab 0x22ea4b1c07306ed 0x3ba4d2c25d04be 0x250441949f380a2)) (q (w 0x175c3f6494182fe 0x22f619d88bc8fdb 0x18420f9c1f300b9 0x2f45134a398bfa) (w 0x289e20787b30846 0x29ee05e88f30f69 0x3a2552c0d1087d 0xa2a557c443136a))) (q (q (w 0x20fc4174acf819e 0x20fe0bf82bd1282 0x6ce02181b30339 0x66a506c04f1419) (w 0x48412c870505e6 0x1840ce419b83ae 0x23ec19986dd04aa 0x4641c581d30972)) (q (w 0x9640d981750f2a 0x100c57881d70242 0x109405786ec80c3 0xccc26c857b1002) (w 0x140451f8377061a 0x5d420180610f16 0x1e540eb82590366 0x18657887630242))))))))) (q (q (q (q (q (q (q (q (w 0x132212ac04f06b1 0x291a0d8c1b50362 0x75c09082590366 0x2bbc47e87730336) (w 0x4843ca80610ea2 0x1082030c25902ea 0xc3423985cb117e 0xf4c0d888ad0b16)) (q (w 0x15843c585750af6 0x95c2a288f109ae 0x75c0e980610f3e 0x9640ba821b0a42) (w 0x1d8c09087950b2e 0x1863c0811915e2 0x24dc0cdc5490ffd 0xb9a0d8c7350a2e))) (q (q (w 0x23c410d856705aa 0x5d408c871d00c2 0x2bb43c581210f2a 0x86c42c86d104b2) (w 0x2bb43c5825902ea 0x2c3c3d1406195f6 0x7fc3ff406180c2 0x48619d88c48233)) (q (w 0x26fc310805f1615 0x5120dac1391532 0x149c3ff414587ce 0x17c07741d38a52) (w 0x126024835884af 0x130212cc3150849 0x16ba16ac4c51346 0x10ca179c47d0a9e)))) (q (q (q (w 0xe2e19d841508fe 0x6ba2b3c5df12ed 0xfca3d1c151044a 0xedc2d748019272) (w 0xc7c26248bf8772 0xd0c47d493982ae 0xae44b649a38302 0xed44ec8432948f)) (q (w 0xedc2a5856095cf 0x2bae20284aa95d3 0x2bb6308817d0bb1 0x1aba577c22f05bd) (w 0x1842578c7950666 0xa6c2d24afb8a9a 0x108c1378b0188ae 0xa1402683569617))) (q (q (w 0x1cbc0c886af09fa 0x8ac16f43578722 0x15840f2855c8d5f 0x2c561118ab48e5f) (w 0x181258bc45f0949 0xeec1b24b19839a 0x2c640a14b1b876e 0xafc15c86129633)) (q (w 0x2c8616682fc963f 0x1eea023c047023d 0x1dca3ddc5451192 0x25743f74b239372) (w 0xda419d87948fdf 0x1a24116805b1626 0xf4c20184090ea2 0x148c2dd856b0ade))))) (q (q (q (q (w 0x204a4aec0610a42 0xad40ad82df162a 0x162c23282650f16 0x27d43e1827304ba) (w 0x28c05a8763054a 0x145c46b80eb0c42 0x2be4376871d0e6a 0x23f4269801e84cb)) (q (w 0x12d456d83151516 0x1e2c3a8840f0f2a 0x140c201876309ee 0x15ac2b7858d0da2) (w 0x145c29185bb12ba 0x1bb403087350a42 0x1e5200fc7a715f2 0x1b4411688ef09d6))) (q (q (w 0x11402f80630d12 0x290c077804b0ea2 0x33c38e852304ca 0x1c7400f879f0f4e) (w 0x22dc07442658f02 0x20ac51580a30466 0x96c15e827f017a 0x7c3cf8131054a)) (q (w 0x22de3c08af90dda 0xa740a981550f71 0x2bd451581af054e 0x2fc45b86d1045e) (w 0x96c15e827f0182 0x1e7c09882650e0a 0x1c7439a8517003e 0x7e3c08af90dda)))) (q (q (q (w 0x2c8a132c2a51455 0x6b200fc781003e 0x53c33e48b792de 0x40c170467d84e6) (w 0x25761de838291fb 0x16fc09e80611641 0x14842078b0a92df 0x1c140578b2304b6)) (q (w 0x16fc2c6876312de 0x7c3d38af90dda 0x5d426d401f8f02 0x4ac3444781850a) (w 0x7c1e984070946 0xb9a57ac56d12df 0x7c29084a11602 0x17443d3801f0252))) (q (q (w 0xb5c24a8559045e 0x1b4400f847b161e 0x97c01281f28ba3 0xb741368273035e) (w 0x7c39a812b05b6 0xb9c112893c83e7 0x255415f81f3054a 0x25241d189a306ba)) (q (w 0x14043c5885302aa 0x25bc2b684f50f2a 0x1484291806108f6 0x6c20f9c01f0f3e) (w 0x23043d8826d0546 0x7cc3da88130b6a 0x55442989490746 0x13d428087950f16)))))) (q (q (q (q (q (w 0x1484291896f0ada 0x7c23d895500c2 0x4a400f41b18f3e 0x10543d7887083e7) (w 0xb9c11287ff0b36 0x128c55b83d5054a 0x1cd428b82bf03e6 0x1d4400f847b12aa)) (q (w 0x1bb436885d10362 0xd8426242db95f2 0x5d43c5889102aa 0x1e5427184eb09da) (w 0x20e43d785750666 0x11ec29187b50b66 0x6c43a882db003e 0x1e7c3688af90dda))) (q (q (w 0x8b442141b18ba2 0xb762ba84d685b7 0x1e542e8c545115a 0x10b452d835702ea) (w 0x20e23d8c01f08f6 0xad43da880715e2 0x1ec600f847b0f62 0x1484291850d15e9)) (q (w 0x22f43ca487180c2 0x10b452d835702ea 0x20e43d78af086af 0x1d441ab82b50f6a) (w 0x11ec3d8879f10e2 0x5641364357803e 0x18140e685d70546 0x20e410184d30286)))) (q (q (q (w 0x2fc06087b50b6a 0x96c41e8835057a 0x11ec4aa87350a2e 0xd5c382483d803e) (w 0x1bb40d881a1107a 0xb3445141b195f2 0x5042c8819886af 0x8c0aa814f0f16)) (q (w 0x1cd428b882b04da 0x54c0a0419984b6 0x4043f88a8101e6 0xad412d87350a2e) (w 0x128a079c2c30582 0xaa430a80f31246 0x7c23d87350a2e 0xb0c1608af90dda))) (q (q (w 0x105c00d8ab881e7 0x10d431082a902fa 0x2f406380cd0502 0x11ec39a851701e6) (w 0x6c438e812f003e 0xb0457c86ed04b6 0xb040cc40f38586 0x2c243cf41998586)) (q (w 0x66414d80f305f6 0x2be43768061056a 0x3ce0d8871d025e 0x1e52081c1031055) (w 0x6660ba883915ca 0x3cc42887b515fe 0x11ec29183570e0a 0x1c7457c86ed003e))))) (q (q (q (q (w 0xbf2079c6d10362 0x21c6030883d9612 0x1e7a491cb090add 0x4bc16687b110e2) (w 0x20ac051889a8f63 0x21c603082f50536 0x5d43ca84fd0385 0x21c415a8851100e)) (q (w 0x11a438c07700c2 0xa0420382b5017a 0x14340ba856d10a2 0x1dc438879f104a) (w 0x18429083910a46 0x1722023c25b025e 0x18417a82fd0b3e 0x12540d8871d025e))) (q (q (w 0x167e2ac8b0f003e 0x21443da88070331 0x1c14291859f056a 0x6c438e80f30f62) (w 0x7c23d8af90dda 0x18415a883c8333 0x13dc2b5459f8f3e 0x1e9c3d785bd0f2a)) (q (w 0x6643cf859f0f6a 0x1ec438280470ea2 0x1842908523025e 0xe541c884950926) (w 0x1bb400f847b085a 0x6c438e80f315f2 0x3ce06085d8808f 0x6660ff820709ad)))) (q (q (q (w 0xad40d8c1f305c1 0x11c3b980d70512 0xe5606b82888723 0xad4249c0470ee6) (w 0x1ec605c80ec8b3f 0x6c21c8c3910e39 0x1c741c88705057a 0x21440d1826c8363)) (q (w 0x1c2f8439185be 0x49c00f45f19556 0xfb4491879e904b 0x148c41284a307a6) (w 0x148600f80610a42 0x1a2409c88b305e9 0x75e03081d70a42 0x7c41681270d11))) (q (q (w 0x16443b148258246 0xad40eb86ed015e 0x20ac13681550f16 0x1c140eb86ed04b6) (w 0x1b440d882b50926 0x14840da868883af 0x6c40dac0470ee6 0x148605188968927)) (q (w 0xfa434481391405 0x148425189f90ea2 0x6ea416c0a3003e 0xa04310817500d6) (w 0x18405e80d50196 0x20ac136814d105a 0x1dcc2cf870504b6 0x1bb40d881d7008e))))))) (q (q (q (q (q (q (w 0x13b43c541d78926 0xd9c43a83150f3e 0x1e5427584e50666 0x7c291817502fe) (w 0x188651e801e8b3f 0xec04a80230be1 0x20ac428827f04da 0x1cd448a870504b6)) (q (w 0x124c37681d7008e 0x35c58141b18362 0x11c3b981b1017a 0x6c624986ed03ae) (w 0x16543b181f31109 0x2bfa0ebc6ed003e 0xa940d841f3857a 0x6d40ebc71d03ae))) (q (q (w 0x184310892e836b 0x124e0eb81b10536 0x96c051855304e1 0x22122a9c1b50dda) (w 0x124c3828553104a 0xf9c4404553803e 0xbec3d385bd0f3e 0x6c414d8061056a)) (q (w 0x1c760eb801f0c42 0x243c20f8363093d 0x69427587f10666 0x2bfc0ba859f0f2a) (w 0x154c3a8871d10a2 0x1c1439a85170a46 0x6d4376801f0926 0x145e1f3849e86c7)))) (q (q (q (w 0x344368836315e5 0x22021b1c0470ee6 0x148e038868907d2 0x28c3f8814d0376) (w 0x39a2a9c01f00c2 0x292c3a885530a46 0xbd415a885102ea 0x1c1400f80610c42)) (q (w 0x1bb40d8829b0926 0x2bcc0eb8363036a 0xad431082f4803f 0x6c414d806104fe) (w 0x1c1412d80bd03ae 0x11c3b9801f01ae 0x7e57981b50dda 0x1f6a030c3151149))) (q (q (w 0x4ac50241b1862a 0x27d42bf885c836b 0xd8e09782f483af 0x11cc02384410ee5) (w 0x11c3b980d1003e 0x11e05885d8803f 0xb7a249c3bd0ac1 0x6b2291c2e5020e)) (q (w 0x154e1a38039007e 0x167e17382a7163d 0x157c4b485291569 0xae415f85ad0ac2) (w 0x153448f462191ee 0x25c2cd89930b02 0x18cc2eb861b0c16 0xf418085530c5a))))) (q (q (q (q (w 0x1a2457384928d13 0x124a368c43311ee 0x178c319855314ce 0x103c3d98433007a) (w 0xb9408082de8927 0x1ecc05f84928aa7 0x255c210449393d6 0x6242c046ed8636)) (q (w 0x1fba0c4c51f0396 0x167c17241cb8686 0x167e18d84208687 0x237c54a851b15a1) (w 0x7e40c5470582fe 0x6aa38ec1ab035e 0x71c0c54735807e 0x1c7454b8163035a))) (q (q (w 0x1d462ae879c82c7 0x58a3b1c2bd0b61 0x175c2ef86050bfe 0x1e2e1878ab28ee7) (w 0x146c0be87958706 0xaf441f8ab10506 0x10dc1dd89f108fe 0x2a5c0d5479f881e)) (q (w 0x6b23d3c17f161a 0x273a3edc1ab152e 0xd0a3f7c02106c2 0x1c72412c95512ee) (w 0xd043ff482d89a6 0x2aa4305882c907b 0x20b60d583030706 0x21c6151815b04e5)))) (q (q (q (w 0x16cc2da844b12b9 0x2c7a487c5df163e 0x41c02e82df0f46 0x17a44bb8825024a) (w 0x25544f583830c6a 0x26cc5218652922b 0x24c05f86f30262 0xa2415a8ac6923f)) (q (w 0x103c21983bd0de6 0x5444c281a89247 0x167413d82c30c26 0x248c2d78ac70aea) (w 0x177c2f18383077a 0x27ac38a870f123e 0x103c219803d017a 0x1fd2491c315063e))) (q (q (w 0x8bc368492f8b76 0x1c2c49787068da3 0x12e414488730262 0x24f414486fc927b) (w 0x2b1c15a82bd0da2 0x248c48a83bd0682 0xf41d08457017a 0xc7c3d9840f0866)) (q (w 0x4c4497493d862a 0x2b1c15e86d10dde 0x1bc448a83bd0682 0x24f4372886f0db2) (w 0x108c1d0845708ba 0x12e43d98433007a 0x103c2128315063e 0x13d4201836e8da3)))))) (q (q (q (q (q (w 0x15441308612922b 0x252446f858102a2 0x19432a48df896a 0x26cc07580ef0166) (w 0x24f609e858f121a 0x2f449e858f0f0d 0x1a224abc4b90f66 0x15841de85450926)) (q (w 0xc7c20784330f66 0x101433b8231062a 0x16fc37784b307a6 0x21bc378873f125e) (w 0xb5c25c89570dca 0x108c1d084570da2 0x2aca249c40f084a 0x25c00381890e0a))) (q (q (w 0xdfc1c0851d0b02 0xc7c18a84930a3e 0x108c21283a113d6 0x1ecc2078433007a) (w 0xd1c2668580800f 0x6261be844b1326 0x20940b1812500b9 0x17a40c4884d0682)) (q (w 0x189c301862b0c02 0xc8c04b86230c52 0xf41d089eb139e 0x181c0b1405d8866) (w 0xdfe30786390bf6 0x182c2f180bf02c5 0xcec1c0c3830c02 0x1c3a249c33506c2)))) (q (q (q (w 0x1f6a2f4c9cf123e 0xe02315c58104f2 0xcd41b0833b08ba 0xf41d086d90bd2) (w 0x17ec30581628703 0x1604183c3070c76 0x17404b83610676 0xf44f587e90fd6)) (q (w 0x2fc02e45e98866 0xf41d089eb139e 0x17a422584930866 0x10cc01e83a113d6) (w 0x1741c0871480bb 0x103c21987b313d6 0xe060ba828a80bb 0x13bc249c82109cd))) (q (q (w 0x1bcc13d817f0e32 0x2f438b870f0702 0x5d420784330666 0x62c0c4883c8703) (w 0x73430286110c1a 0x20fc4e885b48313 0x25dc3188189057a 0x7e41c08955044a)) (q (w 0x8401381af0356 0x27ac02e8003062e 0x103c219803d0742 0x112c1bf405d8f66) (w 0x1dcc04b83070b02 0x17fc225862a8313 0x18c431e43078c76 0xdf422583470b02))))) (q (q (q (q (w 0x5fc42489ce86fb 0x2b421bfc7ef0676 0x1092277c317066a 0x1c207842300ba) (w 0x180426887da80bb 0x25c22586290b02 0xe844e7884d0646 0x23e438545e9807a)) (q (w 0x183617f82b11166 0x18342df85c70f55 0x16f429a460d827a 0x1dec3c387830562) (w 0x8c41f745358c1a 0x1bba306c1af105a 0x1b7c378873f125e 0x183429ac5350dca))) (q (q (w 0x134c4c9860f0c82 0x9c0d781ab0436 0xe8422b80bd0bd2 0xcec16b87b3007a) (w 0x17a620784330682 0x112c2c084cd1325 0x843f7884d012e 0xe8419d83410bd2)) (q (w 0x1ecc2078433007a 0x180c30081628897 0x58e19186230c52 0x14d411385330ab9) (w 0x18c41a38a67077a 0x86c30286090c7e 0x58c01381af0e3a 0xcd40c4416385ae)))) (q (q (q (w 0x2f42078163062e 0x58e01e83a108ae 0x112c0b180510f9d 0x1ecc2078433017a) (w 0x2bf41de8ac682c7 0x6ac13d827906fa 0xdfc3f789cf004e 0x6261d0803d017e)) (q (w 0x13bc2f185df060d 0xdfc3f7840f062e 0x6241d0803d017e 0x1ecc207843302c6) (w 0x108c212805d13d6 0x23da003c007081e 0x2544003405d845e 0x58e2f1890e800f))) (q (q (w 0x5ee1a0817b0ffd 0x30a0c4ca4f0c21 0x2a0c42685f50006 0xc1e22c83a113d6) (w 0x103c2118461000d 0x174447a8806800f 0xb2c0a581da86fb 0x7c144828b058e)) (q (w 0x112e056856886ff 0x133600e8023035d 0xaf42da83bd0895 0x10cc01e809513d6) (w 0x14d64a887b3081e 0x30a2b4c58f0e45 0x25426689770bc2 0x14d42f0c7eb007a)))))))) (q (q (q (q (q (q (q (w 0x27ac2b4895112aa 0x10cc01e8007012a 0x16022f4c7b3081e 0x1c72301c51f0a3a) (w 0xef42ae460d8c0a 0x27fc3c3462b876a 0x1ecc2f480bd0b1e 0x17a613380070146)) (q (w 0x18fe219803d0fd5 0x2804484464193d6 0x4c425c8863125e 0x14451346898e2a) (w 0x16042cd84ee8da3 0xe0413c863b061e 0x1a2454b81ab02fe 0x17fc2f18421017a))) (q (q (w 0x103c219803d0bbe 0x4c4368871b0f66 0x248c19142798e2a 0x2542f1862909de) (w 0x27ac2f48421004a 0x1ecc2078433007a 0xe0638d8267000e 0x20441c0837b0f15)) (q (w 0x9e40d68b0d04f6 0x190438a81310da2 0x944f58433007a 0x1ecc04a85e90842) (w 0x103c13380070146 0xaf44bb855284f3 0x237a1c0c95112aa 0x12fc55983830b36)))) (q (q (q (w 0x1f6c0d5886b0636 0x177c2ff85e30842 0x1a2618783828c53 0x9ec0bf88110f29) (w 0x1b4449383b30c52 0x9e4098846f08d2 0x19041c0871b0e2a 0x9404a85df0bc6)) (q (w 0xf44f585e90842 0x1c3d9840f0866 0x103c31f427984ce 0x1c8a314c9eb0f66) (w 0x177c13c86290702 0x2542f48421004a 0xf44f58267000e 0x9e63d9840f0866))) (q (q (w 0x99c00380a313ed 0x9e613c87b3017a 0x1f6c277827b1021 0x177c2ff8315061e) (w 0x1ecc2078433007a 0x53c15182728703 0x6bc16c88128bd3 0x84013827104e6)) (q (w 0x10942f483a102c6 0xf44f585e082c7 0xe0216cc955012a 0x940738ab300a2) (w 0x16d42108131077a 0xb6415e883f0a6a 0x1b9436c80a3012a 0x9e44f580070dd6))))) (q (q (q (q (w 0x103c219803d017a 0x78413942d98f66 0x166c1c14535829e 0x17862da85b3077a) (w 0x1c5a31fc9eb0fd5 0x5544fa86418b16 0x1b46314825f04e2 0x1ee427782c11021)) (q (w 0x1fc40aa814f139e 0x10cc01e825b017e 0x108c21283a10f66 0x27ac3688773881e) (w 0x22b438e46d192a2 0x2914308871f0c0e 0x97414d81e103f2 0x6ac38a87170af2))) (q (q (w 0x1fc41388273035e 0x54c18f802102c6 0x109422b86d10006 0x10cc01e89eb0846) (w 0x2bc4a887b3081e 0x2f4075400385b2 0x1cfc3d980a30da3 0xe023c5c00705ae)) (q (w 0xd86207843306c2 0xe0613c878b0005 0x19c413981ed0a61 0x54c3b9453182aa) (w 0x23723c5c7f10ee7 0x7c37f878d0d52 0x1e562df813d0b16 0x1bfc3f7c2cd05f1)))) (q (q (q (w 0x9bc0aa829b0b16 0x16fc314825f04e2 0x22b40c54811827a 0x7e40e687950c0a) (w 0x15e412e829b03c2 0x9c413981af0356 0x20440a9831f0042 0x1ecc219803d12a2)) (q (w 0x1dca0c5c40f084a 0x62c12d87f10c06 0x1e320c5c9eb081e 0x7c37f86a90432) (w 0x1e562a685b48ee7 0x254a134c31504d1 0x53c3dc48118582 0x2bc0c5482184b6))) (q (q (w 0x18a2001c3810006 0x55418f827104be 0x1dea0c5c40f084a 0x1e2c0c588258b16) (w 0x20820c5c77f13d6 0x2bc0c5482182aa 0x2222001c3810006 0x1c37282d9027a)) (q (w 0x62e3d980bd04f2 0x18a412f89f50e45 0x58c391427982a6 0x254413c827104be) (w 0x1ecc219803d13d6 0x6b20b1c40f0846 0xa1410d817513e6 0x1c2c3e582cd05ea)))))) (q (q (q (q (q (w 0x97c137829b05ae 0x58e0b187b3017a 0x181c38e845d02f5 0x9740fc85350c22) (w 0x8413881ab035e 0x1ecc219803d02a6 0x103c21184250742 0x5ec0b1862882f7)) (q (w 0x1faa0b1c7a513d6 0x27ac01e80b10152 0x1ecc207843302c6 0x58c057878a82c7) (w 0x27ac001818b0f4a 0x27ac05687ea8007 0x103c219803d012a 0x91c1f841638f66))) (q (q (w 0xed41cd89cf14ce 0x108424f812706c2 0x118444286330c8e 0xf44a889eb0bc6) (w 0x1ecc04a840f0866 0x19a456f417b82c6 0x167430a8635044e 0x16d42d985e1077a)) (q (w 0x24d413d817f08be 0x13340d584211232 0x5ec00e80250046 0x1ecc4f5800702c6) (w 0xc4a8840f0866 0x167414785b2800f 0x103c42e800682f7 0x18d431e40038006)))) (q (q (q (w 0x62e31e8580800f 0x91e113821f0c21 0x9e605881530fe1 0x1602147c6890841) (w 0x1c5a14ac27d052a 0x9744bb42d98ee6 0xc3c19e84ee86c3 0xfc601c87348703)) (q (w 0x10dc01d80350355 0xd8416f43f187e2 0x18d458f82a513ea 0x13362c587a486c3) (w 0x17a41d083610f12 0x103c0578423084a 0xc240847f13d6 0xe0c4a6859e89df))) (q (q (w 0x2c405485e30a6b 0x554413893f07e2 0x103c23f848109de 0x1c5a277c00313d6) (w 0x162c16c877b027a 0xfdc52e811e8b3f 0x12bc16680cf0812 0x1eac3c387cb0b8e)) (q (w 0x115c2cf87230e16 0x103c23d80af0846 0x176432e459f88e6 0x253418f825f0a62) (w 0x554211842504e2 0x11fc24085348a63 0x24fc1f8853114ae 0x103c277859f02aa))))) (q (q (q (q (w 0xd82277c00313d6 0x10944f185e90742 0x8bc574805d0846 0xe0c1d1856280bb) (w 0x2bc02e436187b6 0x13bc00189eb081e 0x11cc4f4871480bb 0x52c482453188f6)) (q (w 0x33c17c88f9050a 0x14d600f812f059a 0x14c429a8a1f0df9 0x24b2298c47b08e6) (w 0x11cc4f58aa907a6 0x10941d0848108fe 0x1c54098840f0846 0xaa4139453588f6))) (q (q (w 0x9742c0459f829e 0x169c2a28ab5028e 0x1c6c31c85350a9a 0x108c21283a10b3e) (w 0x27ac23f8481081e 0x51c2df8824828f 0x103c21184570a62 0x13bc001847b00ba)) (q (w 0xd5c3854147815e 0x1740a384ef8e46 0x10a412f85e280bb 0x10943388271063e) (w 0x21020a3c1550846 0x51c18f825f0776 0x27ac207842504e2 0x5541f880af02aa)))) (q (q (q (w 0x176001840f00ba 0x3fc41080bf0135 0x299430182790542 0x103c211825b04de) (w 0x16ac423409b8fe2 0x3fe140827f02fe 0x27ac02e80af0135 0xcf402b836680bb)) (q (w 0x51e0bf84da8137 0x1e92298c47b0005 0x181e37585358b1e 0x163c314c58b0dcd) (w 0x1b942dd86ee8c7b 0x8b409283428c8f 0x18f602e863c8687 0x62e2d385450315))) (q (q (w 0x18f437885930f21 0x34c32a463d80ba 0x19a60678a4c8cbb 0x19c637e85bb0e0d) (w 0x1e1a225c0a70895 0x244a344c70b0cd2 0x741b5471d817e 0xa0c0be85e28e6b)) (q (w 0x1dce15e871d0f3e 0x76a3c5c10911f9 0x7c40141db803e 0xb2600f82c88f3f) (w 0x233a401c01f10cd 0x7c46e482d803e 0x207e00f881e907b 0x241241fc01f1205))))))) (q (q (q (q (q (q (w 0x7c0064841803e 0x8f600f823c801b 0x5a009c01f0025 0x7c0994017803e) (w 0x86600f82188267 0x4fa155c01f0555 0x7c11d413f803e 0x211e00f8a588477)) (q (w 0xa5200fc01f1431 0x2543f5429584c2 0xd1c21b484993d6 0x2226063865490cf) (w 0x19ba467c21b05e9 0x164c3bd466f801a 0x237e117856291bb 0x2bf247ac2bb0c25))) (q (q (w 0x163c27748fd88fe 0x13bc48586d689df 0x15a436c4903825e 0x28c02e8903120b) (w 0x219a481c40f0846 0x1c1600280bf0e0a 0x10dc0bf83bb11f9 0x103c00280bf152a)) (q (w 0xb0c55a400593d6 0xfc4130828302a2 0x219e0608a6502fa 0x11fc24086390bb2) (w 0x108418f831b000a 0xc207890310d6 0x1952002c63d13d6 0x287c37848fd9366)))) (q (q (q (w 0x52c42049038dca 0xb3447c82f9050a 0x1bc436b85bf019e 0x241409784ef0dca) (w 0x13be001805d08f6 0x23f2482c44b0849 0x24f448680c7019a 0x219e433844a91fb)) (q (w 0x1e1c23288fd084a 0x1425c89eb081e 0x4bc240863d09de 0x240c2c785310006) (w 0x1422b847300ba 0x6b247ec0030a62 0x178c118805302fa 0x1c7c20287050cf6))) (q (q (w 0xe0c497892d0c5e 0xc6c20f88630c72 0x27ac207831f062a 0x112422b84b908e6) (w 0x120431e84ef000a 0x1c5400181310e46 0x219a382c53111fa 0xc240800513d6)) (q (w 0x13bc2078705084a 0x1600284650c7a 0x28c277c58f0d11 0x1a26298840f0846) (w 0x33c50083430ced 0x18d434486d70dbe 0x28c18d847f0902 0x103c211886b0842))))) (q (q (q (q (w 0x18f44f5805d0006 0x1cc3e64689800a 0x243404d89048e0b 0xd0c34787050eae) (w 0x1e1c06784650c6a 0x12e44f5840f0e16 0x1a2422485310c7a 0x1c1600280030902)) (q (w 0xc11786210a45 0x1c12291c63d13d6 0x27bc33b46218b1e 0x148c31a86ef0686) (w 0x1884372813108ca 0x115c22484810e0a 0x11cc4f5805d0d12 0xd0e29880050006))) (q (q (w 0x34232c0170ca9 0x148e1fd83f5108e 0xc7c18d82ef0ee5 0x120423f863d13d6) (w 0x1415e871d0006 0x1e2c21240038686 0xd0c15e80030842 0x174303840f000a)) (q (w 0x161278b208007 0x20fa02ec25b14c9 0xabe2e3824f055e 0xbbe03b850d147d) (w 0xd0e00b80130cdd 0x140c0b485390991 0x3400b86368a63 0x181e11d82fc8a73)))) (q (q (q (w 0xbfc17c82c70475 0x210411d87328c43 0x47a31ec621055a 0x216066808501f6) (w 0x119207dc039086d 0xb7a232c00d0026 0x179e13685e703be 0x184a337c4d10285)) (q (w 0x1b72344c29d0546 0xcf421b470580ee 0x226c3ab47338182 0x298438647738daa) (w 0xcf4225470d8666 0x1e2e207842506ca 0x1b5439180df0ca9 0x211e525870e81bf))) (q (q (w 0x76a337c66f0b01 0x2122433c2d305a2 0x225c25048fd8162 0x1ecc05e87c30146) (w 0x24262a187d09207 0xdcc09584070ced 0x242e46e86e486e7 0x1c2a487c5931219)) (q (w 0xe04482465d8cba 0xcd622e840f066a 0x1e6a482c2a315b9 0x14e2489c90d14c2) (w 0x292c3ab45398026 0x244e489870a923f 0x2102163c2c703b5 0x210a310c62111f2)))))) (q (q (q (q (q (w 0x29fc3d949238466 0xc2c786d4924f 0x24fe00186b9127b 0xa1a4a6c14d14dd) (w 0x4dc37e49538322 0xdfc06c80de92af 0x5940b5858f0e16 0x268438540d984ea)) (q (w 0x36606c82b11166 0x47206fc58f0d6d 0xb0c33748b3813e 0x19be13f82810b56) (w 0x25762df81370c79 0x22924b7ca9d01d5 0x93434783eb0f16 0x1e44157801f0f56))) (q (q (w 0x226c2c78757121a 0x5240b2816b12de 0x12044f5827502da 0xa3a0b2c47b025e) (w 0x1ccc0b5c44b0bc6 0xac43b980ad014e 0x103c05180d902ca 0x120423f89eb0006)) (q (w 0x243c21240d9825e 0x103c0b282b11136 0x1f5a06cc0d9025e 0x163c32a8063019a) (w 0x36405b80b308f6 0x33407340d9927e 0x29c0b5416580c6 0x3642b4416b815a)))) (q (q (q (w 0xbfc12182c881b3 0x8ec41f427593f6 0x16fc13a82b3055a 0x1cfc36c86f10477) (w 0x11ec06c86950dca 0x118448140d9927e 0xabe16582c6851f 0x1952158c0d9124d)) (q (w 0x163c3d980bd159a 0x4bc15880b3016e 0xac62b480d9127e 0x15aa163c28f0e7d) (w 0x1bbc37387c70a06 0x36414786e48ad3 0xb1c378823b0562 0x36415886950db2))) (q (q (w 0xcd421040d9927e 0x175c318831d068e 0x50c30286090c36 0xa0c2698203007e) (w 0xa0e20784371562 0xc5c212801d06cd 0xac618b8ae0851f 0xb1e158816b0849)) (q (w 0x106421283df0e69 0x18c4335831d068e 0x1824305861b0bae 0x134c10181430c0a) (w 0x16d4417859b077a 0xc15e87e9017e 0x1ecc2078433007a 0x11fc0018282863b))))) (q (q (w 0xaf438e89eb0902 0x15ae2a685b08507 0xcf421b803506cd 0x13be23d84ee8cd7) (w 0xd742c9858f1219 0x1cce20780a3084a 0x1cd63c38131123d 0x193433680770f99)) (q (w 0x1dce2c787348e7f 0x1dc4e2478b819e 0x1bf437b86670262 0x2cc05b87330f16) (w 0x13be49e847b09de 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,5839167529),(2,9445818439364641104032),(3,262474119626695511910847709250),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(15,869298093988085922),(21,1044931881915957381),(22,1044949476249747589),(35,119989023840511190087385094),(36,1035941177416278159),(37,11208491143),(46,391858251249393671),(48,6936790978778857381961),(60,64080447947945132722143376),(66,8191336267255999774855),(77,391853304319385607),(108,477429394961858612),(109,118207835963539),(111,1482915),(121,119989097627488584571437060),(125,391858249034440711),(127,1010189298707611369461237751830),(129,418867754385711137),(135,698225990771489792647470661644),(140,2150158270771006118244577152696359),(144,508963389520404553),(153,1153027619626958993),(159,9335065917328345809041),(160,1182075622925584638699248678375628351238979588),(161,10847144907794660253702),(162,508960090381541449),(163,495452588557656105),(175,10773132750418941878276),(176,10773348923201055662084),(177,423386199433330709),(178,92919471177863),(179,8560081978854747472005),(181,2150158272886847717547756346318854),(182,1031427680908943508),(184,810742502202318980),(185,1026919682631049348),(189,6308732987),(195,10846928735012546469894),(196,262474118076966323544475885574),(197,122105677245192745599516722),(201,1044962121572753543),(204,56631426015279),(205,18777597050402363529304283675741339692),(206,1035923583082487942),(207,1035927981531652230),(216,454910297179234340),(217,1035925232752582793),(218,436884902143926289),(219,15100993672),(220,12148015251),(229,463926292795531271),(230,1769972931565568044),(233,2292182188181463838263381710028846),(235,53332018733109),(236,123708548505769),(237,102266259734690),(247,8892402627796626940069),(248,42540427909024748703890405990354649232),(249,463906499438485545),(256,30239925592079),(258,35737819283488),(262,131957436039345),(264,999899734335553686),(268,9335137974922383736992),(283,118478862613607843522478096),(284,277330607695589446404865884176),(285,9335065917327406284960),(286,869296994543485073),(291,14610330271413866733609),(297,117108727005331),(298,1035941177416278183),(299,87970997739655),(300,454910297112125460),(306,35737819324464),(308,633901768398830479986183807017),(309,3394583752918373408805),(314,9445602263832808669344),(316,382836208453361669),(321,32040039493021579132461078),(327,382851053202751493),(328,33539064520742),(330,441397847418920998),(341,65894390187793823386845316),(343,869299743725289634),(344,2150158272886700121074969509773318),(355,2150158272886847717547756346294278),(356,106115691282594),(362,88255311515560969450618884),(364,76472970526560426597548086),(365,292763115588943889),(366,67627347927078),(374,633901470742785174533928747168),(375,1085491218744901801),(377,67077122302031),(379,1153027620096827559),(387,144296340892049234050952926176816436273158),(388,887298196832829572),(389,896305396087570564),(398,32040002599533431780548663),(400,25390246441303524251942918),(401,11953940561512800755716),(402,11953940565911115702276),(407,10737590281),(408,125359158239381),(410,2150165701131656997582064937222150),(417,981897982156111924),(418,12027664488512367419398),(419,12027736546106405347334),(420,12027736550504854511622),(427,1581239),(428,1035941177416278150),(429,1035945575865442438),(432,8275502924778873322417430557376560),(433,106115624304816),(441,328070753400917055172556699297475245539361),(446,824241202765029470),(447,106115154411670),(448,2150158273491421285300415744196626),(449,15053020595190753755202),(451,923326993851793540),(453,56630956449865),(454,932334193106534532),(456,19647332235249081842548777),(457,986377388634980484),(458,14429962423),(459,119860593524899),(468,1044947826982305928),(470,9445872500153832145056),(479,62128246087753),(480,7933005284632488460420),(481,454917444139032612),(484,77379554490082365961142422),(486,70126220897290830721892486),(493,123314603042287727034376258),(504,391858250309730311),(508,9445746397715132317841),(524,13503521126143398363182),(532,15053034108739421585474),(549,32039965697034236815646726),(550,100616052572296),(552,1153045214363123867),(553,53330676514871),(562,138553096519884),(585,8560329690577946525758),(603,1035946125218201747),(611,32644723754748930249170997),(614,1876075),(622,1076488417469587590),(631,815203765195546678),(633,140754200436967),(639,140754200436965),(642,140754200338633),(643,8597047484457519939624),(644,136905372541121),(645,136905372475561),(649,9150634525732254580777),(651,508960090515800137),(656,10066599957),(657,1135030815786934473),(662,1639371844329701452),(663,1639371844329701420),(664,1085493417432424617),(665,1639370194458083372),(666,1482859),(668,981897982156013608),(672,1135037413527748780),(681,35738289045525),(682,131957436039342),(683,131407076245678),(691,2150098845719447346883892655210500),(692,633897237842002364170351968308),(693,67077793103919),(719,29140078370836),(721,118211795378312),(738,141303955062848),(744,62129319952422),(745,1751936540138848260),(746,1121506261599592465),(747,1769950938648330244),(748,1787965337157812228),(749,414377898519330836),(750,1751958533056086060),(751,1823994134176776196),(752,123314344733815953424924734),(753,1842008532686258180),(754,486444290798026772),(755,16616688747296235092697038377055305734),(756,292763115857453076),(757,3186967),(759,3252503),(760,212945636320753039272520499204),(761,16979525716),(762,3350807),(764,3350811),(766,3252517),(768,3350821),(769,7181320242),(771,77378373754334914192621728),(773,3350823),(774,118478493701241618152095750),(775,14352044320389790793794),(776,1783483730447679532),(777,1819512527466643500),(778,1842030525603495980),(781,14499618272979467206722),(782,14794766178158820032578),(784,633901771793472790146952986774),(786,3252549),(787,3318085),(788,139100301328436),(789,62129655373895),(791,3252551),(792,3318087),(794,14942340130748496445506),(795,756685010740740136),(796,14610298737421724516418),(797,224307217989731),(798,77380587377132908953485472),(799,243207025469734916),(800,139101106634816),(802,3318097),(803,9482765963555997745204),(804,1026900988382969956),(805,12950091770787864870978),(806,900800198816596040),(808,954843394345042004),(809,864771401797632064),(810,138548264091780),(811,1080944183911415920),(813,963850593599782998),(814,1134990129024237622),(818,14610325770565971460142),(819,819735405523927094),(820,15100993684),(821,391858252457476103),(822,1008886589873487968),(823,5963263656866654314376557530103814),(824,9482765964655509372982),(825,454900949786730537),(830,262463237818372264576912883718),(836,14905446628856040955950),(841,1153027620231053457),(844,1117015317564457080),(846,70125113953013925757911172),(847,1044962120432017577),(848,436896998047211552),(855,508942496182009901),(857,6752183933051121475678),(858,35737684967444),(864,46734747664437),(872,10738630679),(878,8892344063958369771656),(886,454917444139106381),(890,2048766033420227578026672261546020),(898,1085491218744918185),(902,567036991036003969187728384052),(910,47832917008403),(915,119989355976491107170304004),(917,1080990366486618164),(919,62129789599789),(920,454914145604149268),(921,815233452009496649),(922,1135000024897028168),(923,16040017982),(925,262468981064678267941168398340),(927,51082650559539417231130696),(929,508960089106317320),(936,1080924390957080656),(945,67077591801911),(953,815244451353722952),(960,7010586989212193316934),(970,62128715710511),(975,9445746390018014355616),(977,454899299512557576),(979,722988116472113698553806782468),(983,463922444504809545),(984,117108055801989),(985,51682885672982),(986,6308913214),(987,463909248217432086),(988,144296340263207871467024375518977994047492),(989,62129319755838),(990,67624126308374),(991,51682885394454),(992,34088551882774),(993,50583374045204),(994,10134519894),(996,1482872),(997,138549270413376),(998,15100723336),(999,12953239688),(1000,60480052568134),(1001,51682885673030),(1002,131407076188334),(1003,82472499675200),(1004,140754200109225),(1005,88255274414892394825711620),(1006,127008023060630),(1007,3800484172986658922532),(1008,15101255830),(1009,60479448473622),(1010,12282150975),(1011,47834460618805),(1013,2435213424755130548228),(1014,3173137230899041058820),(1015,1153027620096893088),(1016,30240126828564),(1017,30240126607365),(1018,9445818456959310438560),(1019,2039860),(1020,139100301197364),(1021,16979230772),(1022,62129319837744),(1023,262470492037476332793191841836),(1024,2271892347914856037619194541916176),(1025,633901471333153050184327495884),(1026,55529901023268),(1027,62129319952446),(1028,954851638131720256),(1029,127554691555464),(1030,33853944744784537621905452),(1031,123709488152726),(1032,6308716599),(1033,6308741171),(1034,7010483406423381401742),(1035,382843355748802580),(1036,633898146676441616215547707565),(1037,131957435981998),(1038,127005875314838),(1039,1153027620096721041),(1040,17613609726801645568886776846857846788),(1041,14429905059),(1042,139103254118496),(1043,454899300049428500),(1044,53330676473909),(1045,32989040254996),(1046,9445818439364976591008),(1047,51681207705638),(1048,110511657238673),(1049,35737819299878),(1050,35737819324454),(1051,454896551270432809),(1052,53332153090118),(1053,45633759518740),(1054,77380144655277889642840224),(1056,1139516821281816738),(1057,35737685065760),(1058,90716488089668),(1059,7084310920612490575936),(1060,243207025671061508),(1061,32989040255012),(1062,2150183033198643116711202311913476),(1063,53332018855968),(1064,34088551882790),(1065,463926291520200745),(1066,486444291267928132),(1067,53332153114689),(1068,454892702644117542),(1069,50583239802933),(1070,53332018872373),(1071,486444289657053225),(1072,1121523314164293729),(1073,8412616123095850721344),(1074,33551491928950896100589612),(1075,105015642783906),(1076,508960090515308561),(1077,454914145604223049),(1078,454910296508121096),(1079,8412616116498780954676),(1080,454899300049461268),(1081,8412616117598292582454),(1082,508960089106333704),(1083,508960089106333764),(1084,508960090381426720),(1085,454910296977907782),(1086,4169419059958408093734),(1087,55531914371117),(1088,53332622876752),(1089,900799097895395409),(1090,53332622876704),(1091,436895898602676292),(1092,138548599636100),(1093,53332018872340),(1094,30240126844950),(1095,118208238616712),(1096,454892702174330888),(1097,4868332964281059952614886513688712),(1098,83016819294246),(1099,10067542049),(1100,999887088206897294),(1101,110512261300372),(1102,292766963879641105),(1103,1013430876867526816),(1104,8302025743298712887456),(1105,1556663),(1107,495452589698629654),(1108,8560226111637156855941),(1109,7674638264415596716168),(1110,67077793439838),(1111,123709488226502),(1112,118210789040275),(1113,8191210140627239084179),(1114,68916151280401209981665300),(1115,7010586989208032059400),(1116,126458267099304),(1117,2150190453584585897409895756611588),(1118,463922444504735782),(1119,8187945039),(1120,6510305342),(1121,118209782218888),(1122,62129320009798),(1123,62129655570480),(1124,67627347927110),(1125,9445872500153832251552),(1126,1153045210403168337),(1127,869299194304921649),(1128,1153045214095081632),(1129,9445818456958974943392),(1130,463922444504735806),(1131,10738647173),(1132,508946894630821896),(1133,508946894631018513),(1134,123157449834592),(1135,508966136890007593),(1136,463922444504735766),(1137,508942496047636512),(1138,1080990368634101844),(1139,463918595878494230),(1140,1085494519158849702),(1141,360328106927792145),(1142,16040517807),(1143,508963387641036817),(1144,60480052568102),(1145,100616455241791),(1146,122105418783589787358388268),(1147,7584178224),(1148,9445602261084432236694),(1149,56631627399206),(1150,3136189716049103593478),(1151,1135039057156775977),(1152,8855391997672062066729),(1154,454899300049502253),(1155,106115154362518),(1156,131398552559686),(1157,123152013983796),(1158,1135032463845400645),(1160,32946918338680239438708780),(1161,623982233396484207614699806774),(1162,8892371098750475092164),(1163,14429986999),(1164,53332421550148),(1165,6510305312),(1166,53332421550112),(1167,1135000025568559176),(1168,75319768064036),(1169,508942495577800721),(1170,463924642386993193),(1172,3691388975),(1173,247725470047715335),(1174,68010268644528307246350356),(1175,9335137992517053128864),(1176,508960089911697440),(1177,8187682863),(1178,6308634671),(1179,33853944744784538091667500),(1180,454917444138770437),(1181,2271892346101135253292025345753104),(1182,99517077315669),(1184,463909248888660009),(1185,247725470584791078),(1186,56631425687559),(1187,3800484178484821090336),(1188,59380540940324),(1189,59380540940356),(1190,130303201681506),(1191,436899195325308951),(1192,876638),(1193,127006345191593),(1194,6308765755),(1195,869294794445946934),(1196,1482836),(1197,1071984270166909129),(1198,9335065917328345866402),(1199,127008023060627),(1200,3800484172986658979881),(1201,1044949476249747601),(1202,118210252169382),(1203,118207567093831),(1204,55531042119757),(1205,118203875909655),(1206,7382483003),(1208,14430101705),(1209,15053047628335000698926),(1210,2150187984959095415146879673450502),(1212,981902380337037398),(1213,118210789040263),(1214,118210990366855),(1215,2150168177918171692144604718940204),(1216,50583642480708),(1217,56631627382820),(1219,8191322725117680476198),(1220,14942340134597927993410),(1221,14610298741271156064322),(1222,70126110207819738898407560),(1223,9187518998432269648040),(1224,70126110207823587592184006),(1225,7382720599),(1226,12027664488512367419431),(1227,463904850171019311),(1228,463906499438460975),(1229,463901001544548359),(1230,56631426162767),(1231,727939875633203098366972854311),(1234,2150190453584401461496005454520324),(1235,230282539526695494737429979142),(1236,436900845800652817),(1237,53332622876737),(1238,9445746397715132653728),(1239,1153045213558153376),(1240,1035950524204638342),(1241,110513066606725),(1242,1035941177416278153),(1243,8486515702033475092617),(1244,1843415),(1245,14899929271),(1246,508960090515644448),(1247,99516540919941),(1248,14430027959),(1249,1035946125218201734),(1250,10738532487),(1251,1187975),(1252,82473305383045),(1253,10738630791),(1254,14429716628),(1255,247610980104290664207699984388),(1257,549707644132965457773498335366),(1258,1121527164670107745),(1259,1035932380182200488),(1260,62128715882575),(1261,33853944744784538091667493),(1262,77380144848956865694474416),(1263,9445818456959444656288),(1264,414377900129812485),(1265,52232909922324),(1266,35737819324438),(1267,1818839),(1268,140752589668572),(1269,67),(1270,1013431976714698897),(1271,76473450434700800018350225),(1274,46733606690866),(1275,12953239700),(1276,110512261218452),(1278,14430101654),(1279,123708011364500),(1280,110510986133649),(1283,549493036112338997),(1284,14899929223),(1285,454916894383292489),(1286,14429773959),(1287,53330676457520),(1288,16979230787),(1289,50583374045237),(1290,121501874036789),(1291,35737685082132),(1293,35738289045521),(1294,62126769553425),(1295,1139534415682830529),(1296,35737819324436),(1297,81917978796085),(1298,1153045213625311392),(1300,1013430876397756576),(1301,35738154885168),(1302,936859236700815493),(1303,1153045214564843713),(1304,508967235931734033),(1305,508967235931873297),(1306,508967236401635369),(1307,53330676531260),(1308,1319612968828518444),(1309,14698602646),(1311,8892375602350102446216),(1312,110511657238663),(1313,110513200824455),(1315,7382507579),(1316,118209782030471),(1317,110512261300374),(1318,15100723348),(1320,423386197419933718),(1321,981901280825409620),(1322,262470492037476332793527459884),(1326,927845989125062799),(1327,122060220711095),(1328,1040457421293019305),(1329,252559716987521837668862312452),(1332,463918596079820822),(1333,14429905062),(1334,905316444572663956),(1336,8892344050210917433480),(1337,62128917299217),(1338,35737685082148),(1339,1153045214430617760),(1340,127008022913193),(1341,824249997582819351),(1342,9445818460806795092077),(1344,454893802491289620),(1345,123314344747336099095494722),(1346,454892702778163205),(1347,454914145738465353),(1348,463901001544704022),(1349,495452590436966473),(1350,495452590638293065),(1351,54432000286740),(1352,116560313360519),(1353,508962288800735305),(1354,47832447107091),(1356,118209648001171),(1357,1013427027099844741),(1359,423386199232012307),(1360,1080973868241920017),(1361,13429734144349726933060),(1362,14899929286),(1363,62127776063527),(1364,279807698028289527123580387394),(1365,10256777048639016419346),(1366,122060220211335),(1367,69521167655644357792546964),(1368,60477300727830),(1369,252563344724350999821138575364),(1370,262472003526792244406432153644),(1371,53332622811168),(1373,1248986025796747394734326425294449235749904430),(1374,10231693532857021170336896545257272442292294500384),(1375,1071983720276615337),(1376,8412679160296561352741),(1377,1135017066924613713),(1378,262460819745340580137078677510),(1380,508967237542551600),(1381,60479649800254),(1383,1499302),(1384,262470492037476332790507159556),(1385,122060220588179),(1386,454892702778335252),(1387,69521425950597087591841926),(1388,67077793480783),(1389,47834259382345),(1390,454896551270432813),(1393,8117526773515532419205),(1395,508958440778506319),(1396,62128782958640),(1397,8302034753246343725201),(1398,17613609726801645310645872814238875652),(1399,508942496182009897),(1403,3726571094802407170065),(1405,14610330274165867102252),(1407,463904850171043881),(1410,53332488618001),(1411,10738622600),(1416,117108726890629),(1419,436895898468458528),(1420,262474118076930293647676858374),(1421,52232104517700),(1422,12752183443),(1423,1819512527936544812)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2549785,get4 s2549785 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2549785 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaf438e840f058d 0x1d2a163c0c101b2 0x225c170478b93f2 0xc6c3c5816d0536) (w 0x178c1c1844b0842 0x2f44f5840f015a 0x164c3c5416d8182 0xe841c185e3063e)) (q (w 0x103c0b687c3084a 0x2f415e871d127a 0x36414182c70182 0x11fc24089eb09de) (w 0x18c3e688dc82db 0xe0c2f1831f0e7e 0x2dc3e184250742 0xb1c0b680a30166))) (q (q (w 0xa0c38e80bd0182 0x12044f584ef057a 0x364207847b08fe 0x58e0b1816d927a) (w 0x59403585930c91 0x1fac049813101ce 0xf4181890b017a 0x59444b84a282cb)) (q (w 0x109418b831506be 0x2f4207843302c6 0x1ccc49e816d0f66 0x59605e877282c7) (w 0x219455e887f05c5 0xb8e25a85b50aa2 0xafc2d4818711e1 0xc7c40382e2863f)))) (q (q (q (w 0xc1c04b84b50b02 0x25e22c83a10186 0x5b43d9885702c9 0xc740b1893d01b2) (w 0x103c0b684330606 0x19ac0b5416381b2 0x58c240847f0db6 0x29b20b2c40f084a)) (q (w 0x59436f80cf0262 0x1ae420784250146 0x11ec37286d70006 0x162c378416582c6) (w 0x4c4525886f02d7 0x1b5c067847b0dca 0x5940b180030d72 0x298440d8abe82cb))) (q (q (w 0x58c36d833482db 0x2542108433007a 0x5943d9840f084a 0xb8c4fc86de85c7) (w 0x28c05e80030d72 0x59420787b3084a 0x1c3443742e382c6 0x1ae405189f8863f)) (q (w 0xcd63d980bd0006 0x1acc4c983d31551 0x1c14377872b06e2 0x207437480770db6) (w 0x14341b980968897 0xf44aa86b30dde 0x2a0c2fa860b00ee 0xd741d0844b0dca))))) (q (q (q (q (w 0x20743748341061a 0x1b6c3d980bd0666 0x10cc18f83350f86 0xc35c86d7081e) (w 0x3640b1816505c6 0xe8422586e5060e 0x1ba41a083350f86 0xf419980bd103a)) (q (w 0xc7c1ae830d0f66 0x1ae436b840f0866 0x59417181630006 0x1bbc50e8676812f) (w 0x28c4968403080a 0xb1c36f813114da 0x120414186e5017a 0xc74239847b08fe))) (q (q (w 0x1b6c35c8097057a 0xc20780d902c6 0x86206cc7e7012f 0xb643c84163825e) (w 0x1e6c355895c82cb 0x58c3c142838e32 0xb1e38a86a70f0e 0xa0a16cc23b0de5)) (q (w 0x8ea171c33b103a 0x52c483423b8262 0xfca183c84712ba 0x4942d683690abe) (w 0x10dc08582df006a 0x3d40f581df03d2 0x9740b082b10702 0xa944fa827304be)))) (q (q (q (w 0x11ec04b8003081e 0x17dc30d8643083e 0xe841c186010c3a 0xc5c180848108fe) (w 0x16ec391410b862a 0x219c4e941e98b8e 0x144073880b1522 0xf4c1fb840906d2)) (q (w 0x140c29881e9095e 0xc7609880cf0422 0x1eac358895d0e3d 0x4c41718165063a) (w 0x29841414165819e 0x16c2171c3330676 0x15d401d818703fe 0xa0c2a28a8b09b6))) (q (q (w 0x1564171843702da 0x2434354895c82db 0x11cc0b2418790c6 0xc54085818702da) (w 0x99c001840f0836 0x181422b830d012e 0x120423f83a10c36 0x84452580d90602)) (q (w 0x5962398131019e 0x21342ec81cb0e99 0x9cc12f8027103a 0x107c04b82a513ea) (w 0xc1c18083a10c72 0x33c52581650e6a 0x364240847b0262 0xad43c0416588fe)))))) (q (q (q (q (q (w 0x2ad449982de82db 0x25a0c3c871163e 0x2ea0b2c1651426 0x4bc166806b1166) (w 0x42c38a87d713ee 0x11cc04b82670836 0x1df2141c47b019e 0x20742f1884d0396)) (q (w 0x27d4139825f004e 0x72e1808383054a 0x1514478801b0645 0x64404f877d0cda) (w 0xb34483811d02ea 0x188c0e582c70e2a 0x3ac54883010c1e 0x25c133841b019e))) (q (q (w 0x4bc0e587148037 0x107c1d082830036 0x120423f8473012e 0x594509847b019e) (w 0x248a00dc0d9012e 0x2bac3838679024a 0x25c08586f705de 0x1bf4098830d08e6)) (q (w 0x11ec06c84570036 0x4c434b82d8813f 0x47404f8a12823b 0x25c00d86fd0e16) (w 0x15342af401b88f6 0x9c0c38322813f 0x27d4139857904ba 0x107c04b810b054a)))) (q (q (q (w 0xe8430786230c6a 0x42e180847f0902 0xb342df884105f1 0x4c434886bd0422) (w 0x216a0b2c6bb019e 0x1b2436a81650216 0x11cc23d80d90036 0x6e04b8003081e)) (q (w 0x1882085c81d0d55 0x118437e4165827a 0xc0415289a6830f 0x103c21981cb807a) (w 0x103c17188b48507 0x16fc0b242d986ba 0xcec489810b05b2 0xccc05e841f06ba))) (q (q (w 0x596183891e8217 0x1c7c38c86b30a0d 0x1dc382881d06ea 0x42c0b2813d0e1e) (w 0x2f421983330506 0x25c001840f0f66 0x42e06c830d0036 0x25c00d82830f65)) (q (w 0x1f2c0f4800482cb 0x6f2002c4950f56 0xb1a0b9c02b02e6 0x1df2141c40f10ba) (w 0xa0c1be885d103a 0x1ecc05e84330396 0x36400d8097081e 0x59408e410b8216))))) (q (q (q (q (w 0x61c085870b01b2 0x36604b8a130216 0x25c0b288fd0849 0x1ecc2078433007a) (w 0x21040f8410b8036 0x4fc2df821911f2 0x42c35e813d0daa 0x1ecc05e86bb0d22)) (q (w 0x115c00d800301b2 0x6e207809710b6 0x103c00d885d0d91 0x6e00180d9012e) (w 0x160431d84c715b9 0x16ac16081cd0852 0x9fc302860b03fe 0x10c419d866f0502))) (q (q (w 0x12044f5825b081e 0x42e1ce836481b3 0x2fc2f182b10706 0xc06c8437051e) (w 0x6c4f5840f00ba 0x366240847f012e 0x18c42c084d1068d 0xa0413f86090b56)) (q (w 0x47624084310cde 0x2b420b2c25b13e9 0x109413883a1004e 0x47421b80bf015e) (w 0xc23f848101b2 0x27ac207805d04b6 0x178206cc01b012e 0x178c2ec86110586)))) (q (q (q (w 0x9c40bd802703ce 0x1b0420f83a1134e 0x3643e987b3017e 0x27ac207805d04b6) (w 0x103c42d801b012e 0xad44a9401b812e 0x147c54585b10f26 0x6a02ec51d0a36)) (q (w 0x25e00d86eb0a6a 0x160412d805d0e05 0x25c28e840f0a3e 0x17600d80030d9e) (w 0x1dfc36781d90e05 0x160412d800308f6 0x103c04b851d0a3e 0x16bc00d805d0e9e))) (q (q (w 0xe00d851f0a36 0x6e27d83cd09d1 0x1761fd832b06e1 0x232204bc0a31115) (w 0x31c33340d98a8a 0x18c06687cc823b 0x61e05980b70caa 0x72e03580630ca9)) (q (w 0x60e2a4818309ad 0x16c20f8c13b0ced 0x2a9c53142838406 0x158c1dc855e851f) (w 0xb6611182e4858f 0xb8e29b83290991 0xc1e234846f0685 0xd6a18ec0cd1111))))))) (q (q (q (q (q (q (w 0xc7e1ba8379078a 0x6a19ac54309cd 0x33408e401b8322 0x704105819e819b) (w 0x1e7c177411d838a 0xa32177c4030e0a 0xffc25942d385a6 0xdce1fe8572868f)) (q (w 0x6f21c0c4fb0b31 0xcd20a4c1490296 0x166c45641bd8666 0x28e40b0433588fe) (w 0xf361198a2a873b 0x181a1f9c2b711e9 0x9d415982ad0592 0x4ac4344275825e))) (q (q (w 0x107e2ad87d0855b 0x1f7a225c1531041 0x2f41be44af82aa 0xfa447544c7886a) (w 0x130e0aa84c28993 0x14e2268c61501fd 0xc0415844ef88d2 0xa1c17b89d68563)) (q (w 0xbde0578258850f 0x23e2281c12f0fdd 0x49c2504507819e 0xabc58e453188c2) (w 0x14de0bf85d08a6b 0xf22283c12f0a0d 0x90445543c9891a 0x6f60ba81bc8a93)))) (q (q (q (w 0x2332277c8cb09dd 0x33c500455b8262 0xa2643382888ae7 0x24422c9c0cf01dd) (w 0xf442445a9873e 0x16ae12e87fe807b 0xb4a2f0c5a91469 0x88c3444195832a)) (q (w 0x66e2a3819a85a7 0x6ca303c81304dd 0x33c06641b38416 0x82e28082e2819b) (w 0x1cea171c13b15d5 0xc044e74621860a 0xc0e1818ab28c47 0x213229ac0150a69))) (q (q (w 0x3c04246438602 0x1616b8004810b 0x66a0e9c51903a5 0xedc573419b8a36) (w 0xc0618083608cd7 0xc02042c38f0109 0x4c44d7430191ee 0xf7c02c8ad086c3)) (q (w 0x6e069801a8cdb 0xd9a337c1ed0abd 0xdc2336c3650cda 0x3aa198c0f10662) (w 0x2bc36f4371825a 0x1e2418a84c08d53 0x16d2358c5190a3a 0x11ec41c882f037a))))) (q (q (q (q (w 0x11a424384ac837b 0x1b061fa8a288d67 0x2792181c4810605 0x52c1454705817a) (w 0x1a8635084a28e1b 0x2c7c17082d305c9 0x1efc181843685a7 0xa22181c57f04be)) (q (w 0x20c08f42898e1a 0x294a386c48d086f 0x23a399c46908de 0x1cd6041811f078e) (w 0x184a39dc22b163d 0xb9a39fc29f054e 0xe9a39dc2e10e76 0xe9e293831107be))) (q (q (w 0x1d3615082a90c25 0x57454283191009 0x1cec0e386888ee7 0x97413742d385a6) (w 0xccc2a184ea8d13 0xb9a39dc4390fc6 0x1e06151827303be 0x6f623d87b50379)) (q (w 0x304140803f0871 0x1e2e09a89ee807f 0x19923d9c22d035d 0x10e43f18727077a) (w 0x18362eb860c8ccb 0x1ed21b3c39b06cd 0x19943f18435040e 0x5540a781408ccb)))) (q (q (q (w 0x10d20a0c9eb04b6 0xf42194727882a 0x27ac23f84150cca 0x24a40d18142807b) (w 0x1814152855304da 0xaf412d89eb0bae 0x14ac57d447f906a 0x91c1ef85630ac2)) (q (w 0x105c54f42478c72 0xb0c0bb88508a57 0x1f0e1178a0e8aa7 0x199a3e3c4630ffd) (w 0x7fc30a47d39442 0x2a5438e852b01fe 0x2a042258417017e 0x1fc441581e704b6))) (q (q (w 0x1f7e060892a81ff 0x62a07fc25b01fe 0x1c740be842f0bbe 0xa444b6817b04fe) (w 0x2a040a980ff0582 0x62a07fc25b0fe2 0x25b413f85b3085e 0x112c2ef82c10b3a)) (q (w 0x2b420bdc25b0fbe 0xc4401e8adb07e2 0x9cc2bf825f004a 0x27ac0aa88370ce6) (w 0xfc431f8302807b 0x9cc2bf825f004a 0x55441b8673007a 0x62e30a8972807b)))))) (q (q (q (q (q (w 0x20ac136802308fd 0x1c7406082a504b6 0x177a148c2bd13ca 0x3ea181c0a50156) (w 0xa340ba81ad006a 0xd6137867d0afe 0x28c0748051116d 0xb7c15a82bf006a)) (q (w 0xa9440e86c5045e 0x33c3b089eb0eca 0xd6001858d0dc2 0xf407dc58b0eb9) (w 0x156440e86c5054a 0x132c13b80cf006a 0xc2c686e10ec2 0xd414886f8806b))) (q (q (w 0xc2c686e10996 0xa6c2df8502806b 0xa46181874c807b 0x3fc2a983038fbe) (w 0x1be412d82750d8a 0x1a8c3b089eb007a 0xc3b285bf0dc2 0xc351823a807b)) (q (w 0x9cc19781ae81ff 0xc440aa80fa8623 0x1d6c351813f1202 0x14ac16084d08623) (w 0x5ec20b80bf0e3a 0x20dc1368023029e 0x1be412d85531056 0x27ac3b2803d0622)))) (q (q (q (w 0x1d6c07f86c50ec2 0xa4201ec0030dc2 0x2a0407d414f8ec2 0x53c41b80fa82f7) (w 0x96c2a987df02f6 0x1b1401e82190df2 0x27ac01a871101fe 0x1634370875b0d46)) (q (w 0x16343ad81310006 0x96c41b40358006 0x3ee14d8836807b 0xc8207fc0ab1509) (w 0x195a0a7c27304be 0x15ec219417b816a 0xcbe15286f28623 0x96c2a983030fe1))) (q (q (w 0x55c18c84c48607 0x10be2ab856e82af 0x862219c3f71449 0x8fc4204219827a) (w 0x1ebc13d87b488ff 0xc0a262c8bd11c2 0x5d453d430393d6 0x11ec45e88e10f5e)) (q (w 0x140e23184a489a3 0x87417247e787ba 0x1ece02d87b28fd3 0xc0e12d8303106d) (w 0x21023f4c2bf0fd1 0x33c48345078a0e 0x22b42bb84c68fd7 0xb8411583f2898f))))) (q (q (q (q (w 0xf8c28147ef85ce 0x20dc0a78672900b 0xc643a1414f82aa 0xd043e8431980b2) (w 0x89417343418a8e 0x81c20c4225854e 0x16f436944198b5e 0x116c25045478d7a)) (q (w 0x16f413a481d88ea 0x40e08381029043 0x20fe4de83e7093e 0x27a3b9c0ab0ee5) (w 0x85442048479252 0x5ee05c817a842b 0xb62424c0cf0f9d 0x18d43f7873f0576))) (q (q (w 0x3ce05f80f285b3 0x1d4628c851b0ea1 0xda41b280210649 0x7341f282368fdf) (w 0x201416c42379576 0x140e1f2850285b3 0x266a402c1370d79 0xfcc30885df01e6)) (q (w 0x9ec26d42b7856e 0xafc16f43f3914e 0x17762ee8616909b 0x185e1f481270945) (w 0x6ba42bc12b1351 0x8bc3a188df097e 0xaf435d485b87ce 0x73414e826c90c7)))) (q (q (q (w 0x50c531860502ba 0x1c7413f80c1120a 0x1f720aec25b10a2 0x130c3c4460581ae) (w 0x1e741f387508987 0x1e260aa83c28ea3 0x16c23d8c06d0f61 0x146c28f8395056a)) (q (w 0x11cc2da43958e06 0xa1422082b510cf 0xe561ca877090d3 0x7ba41dc83b0845) (w 0x73c1c283fd0aae 0x21c60bb8aec83df 0x21fe3c385c10f55 0xc464ce83b70621))) (q (q (w 0x29c414c824b03b5 0x152438680830236 0x1da214cc13b07ee 0x12441ac43b78b06) (w 0x11a44f445498886 0x225e50483589113 0xb6a452c58d0e21 0x179437348a7824a)) (q (w 0x13c14645e590de 0x22ae2428888809f 0x22ce37080030dc5 0x22d62c680030ca1) (w 0x22de09e85bf0d65 0x232635280030d45 0x6b2466c3151295 0x5820bcc1791266)))))))) (q (q (q (q (q (q (q (w 0x12244d648dd8552 0x23d641186a491d7 0x12c41e589210661 0xfd456082310663) (w 0x25e437187750d06 0x5c05d48f78d8e 0x35c47580eb11ae 0xc47b48f9827a)) (q (w 0x55419848f79196 0x1b143ae890107ea 0x86409f88f714a6 0x22dc46588f91166) (w 0x16fc2c5858f08da 0x163c47c88c9027a 0x4f42df88cb116e 0x2c05d433188da))) (q (q (w 0x226c31e858f160e 0x16fc236833100ee 0x27044bc4331827a 0xc2c2c68a530006) (w 0x29dc1cb8017001a 0x16fc52188cb0662 0xeb2198c13d116e 0x29dc259840d0a0e)) (q (w 0x864198813d0b7e 0xc52943ad827e 0x208c464450792f2 0xeb62c683ad1137) (w 0x236418a858b0ed9 0x1dd4341874700b6 0x86419880030d8e 0x11b444d863d027e)))) (q (q (q (w 0x16e09e85bf075a 0x1a0401a88ef0ebd 0x1d143b286c51202 0x16c3ac48b78006) (w 0x18f409f858f116e 0x11b444d82190b7e 0x125409e8331075a 0x16c06b807880b7)) (q (w 0x226c31e813f0b1e 0x4f419883ad08da 0x4c1ac405b8b7e 0x8c42b04079878a) (w 0x866057882a827f 0x122c25642318536 0x279a198c5bf027a 0x4f446843ad894e))) (q (q (w 0xcc231ec5bf094f 0xfe2198c63d075a 0x152c2da43ad8912 0xacc16443f988fa) (w 0x884111893a8567 0x18f606e80a08443 0x226e37d80030df1 0x222245bc0030e25)) (q (w 0x198429948ef890e 0x16343ad45338c2a 0x96247bc0030cc3 0x13a23c4c7890af6) (w 0x23e6352834f0296 0x26ea47ec58d1165 0x150c2da890188e6 0x52c4b282b509ca))))) (q (q (q (q (w 0x13ae0a584ea9207 0x1a94483c8b50d6d 0x21c42ba81569217 0x241439b896d012a) (w 0xaf441a89e50fe2 0x554481866704b6 0x1a6c008800b002a 0x52c27285430d5a)) (q (w 0x1cdc2c786948e6f 0x196c2c586490c6e 0x440058015116a 0x86c50d80188e6f) (w 0x2c405814900e2 0x199c15e80150022 0x196c32687371046 0x5400586b7116a))) (q (q (w 0xaf433340198022 0x540a4c2b512ca 0x194a39bc0110016 0x4400586ab0032) (w 0xe840854019802a 0x44005890a8217 0x163435b480b802a 0x2c328c6511207)) (q (w 0x522487c011002a 0x2c40586530296 0x25fa0a4c0150022 0xb8417287e903c2) (w 0x2a8c435849d092e 0x18d427b865f0c6e 0xf9c1ea89690cae 0x162c324831506ca)))) (q (q (q (w 0x4400580151182 0x127635b86ad0d36 0xccc24e89b90d4d 0x19263258482893b) (w 0x13ac487849d0ca5 0x193400c880b0d56 0x52400a80110016 0x10b43e284448293)) (q (w 0x2c0a4801909ba 0x52c39b40198022 0x16d423980188297 0x52432985430296) (w 0x242c00a80110016 0x66008800b002a 0x54005814b0cb5 0x2ac433341498022))) (q (q (w 0xf4421f80bd01ae 0xd3c27a81490aaa 0x1adc45a865b11f2 0x5432981d50a86) (w 0x6435580110016 0x52e1a784ea8293 0x2c00a8011120d 0x1aac0a5880a83ab)) (q (w 0x26ea00cc0190292 0x1a520a4c0d70a92 0x2bc40b40df81be 0x2c42f8414b854a) (w 0x1f4a058c25b0152 0x127600a80110016 0xaf441a81850161 0x194c00c849d0d36)))))) (q (q (q (q (q (w 0x37c47a8667121e 0x54008800b03aa 0x11e05480468033 0x7560c2833f09b5) (w 0x2a419fc4130845 0x99c05d80ea8153 0x1f1400a8019025e 0x54328841b0016)) (q (w 0x1a8c00180110016 0x1ffa05dc0df1206 0x208c32d40df9636 0x177411a449d916a) (w 0x1376160896c89b7 0x135e26b899509a9 0x12b21d5c3ab0959 0x193c24144eb88ce))) (q (q (w 0x101444f44838c2a 0x1776068880e8a93 0xc2c325c0d10885 0x84c2aa464d8176) (w 0x135a109c4e909c6 0x160c32a464f8c5e 0x19542c685068ca3 0xe4c1c3838d0c9a)) (q (w 0x193428343938176 0x194e2a28a8a8c9b 0x1d0c315803912e9 0x117c22c83e710f6) (w 0x6644a3462b862a 0x4ac44e4657896a 0x6c60d884208257 0x10f232dc17f1119)))) (q (q (q (w 0xd1a1e8c4e307a2 0x794173465f88d6 0x170427f469b83da 0x1216242844089ff) (w 0x7060e08a0d0239 0x1aae0f081df04e5 0x184a356c2a515dd 0xdca39bc7e91312)) (q (w 0x32c22143738a7a 0xaac1a5800c8f8b 0x1f4e09786d88557 0x1742327c64f0c21) (w 0x163437847e988f6 0x21e2407c6e11017 0x24c44c5481788c2 0x1264172488d8946))) (q (q (w 0x15c1a4489d8b6a 0x22d61f3887b0e86 0x23d63ed85fd1315 0x234c18383470685) (w 0x23f437848f99156 0x1bc2483c42d1207 0x241c485c6e30662 0x231c0ef8948920f)) (q (w 0xd544bd490f8a52 0xd3c46286e89227 0xf9c2ae491f8666 0x13ce2e184f29243) (w 0x16620b9c1cf02e5 0x18943f744f989f2 0x248e2398aa48b87 0x249e378831b0ff1))))) (q (q (q (q (w 0x1bc447e813111f1 0x24b64a2899a9257 0xd0e24784910685 0x2802248c0d10f9d) (w 0x247c47e493b81a2 0x3a248fc58b0dce 0x192c47e4097812e 0x262248fc91f0c97)) (q (w 0x49437586db0a06 0x100c18384a88a07 0x247c37786e50c8e 0xb84281873e8953) (w 0x11cc25481270dd6 0x1ba42a885ad0696 0x1ae2281c8fd069e 0x58c13a86d702fe))) (q (q (w 0x1bbc26c85bd0d2a 0x1b9c25a8333123e 0x23f41a786e90b16 0x1f4428186d90e7f) (w 0x1ba4199858b0dce 0x1fe2281c8fd069e 0xd2c2548127110a 0x14c4370434b91fa)) (q (w 0xd2c245858d0dca 0xd2e33b88fd0a06 0x2592254c9bb11f9 0x90412581db05a2) (w 0x12a436b424b8d2a 0x1cfc36c86b91282 0x23f41a786e90666 0x15b44a681be85a3)))) (q (q (q (w 0xb44286825100ea 0x1f4426c854302ea 0xd3c37484b50666 0x101c2c586e711fa) (w 0xb4648f86ef0696 0x9442868845037d 0x5d447d44a980ea 0xde418684b50952)) (q (w 0x162c373850d00ea 0x101c1a786e90666 0x23f448f86ef0696 0x140e24586e48953) (w 0x13640bf824b0dad 0x247c3778241033a 0x1ba425a83510666 0x162c37388fd069e))) (q (q (w 0x90625486b90696 0x162c37389090ae1 0x23f41a786e90666 0x247c377834b080e) (w 0x111c432424b8482 0x252c1558151124e 0x15b4292853b1292 0x1b6426a89550a86)) (q (w 0x1b6c120824b0b7a 0x1ba425a83330d2a 0x162c37388fd069e 0x247c377834b080e) (w 0x12a435c82d108e6 0x23f41a182d082a3 0x188409680968483 0xe642c686e11272))))))) (q (q (q (q (q (q (w 0x13642a781810482 0x12d419986eb09aa 0x162c373834f0dd2 0x23f4168843b0696) (w 0x5441b684a90d72 0x25e47e82d10a06 0x34404b844311f9 0xc3c443409791fa)) (q (w 0x11f41ea888082a3 0x1b7c2ac86db126e 0x3145444181812e 0x17b436b834902be) (w 0x175c52f86330bfe 0xe419985e30bbe 0xdac1b2802308e6 0x15fc2098427093e))) (q (q (w 0xdec376845f12d2 0xf0c26081eb0302 0x246447e842d0db6 0x16ca062c0970dbe) (w 0xef41b2415f8832 0x60623e83d50b5e 0x21bc062857b1415 0x31604b86df0dce)) (q (w 0x191c49542418ff6 0x9062ac82410dca 0xd941b580390691 0x11f41ea849e8497) (w 0xd0e1aa844285a3 0x1bc21a5c0dd0515 0x241c36c4355812e 0x101e1aa86de8787)))) (q (q (q (w 0x16c206dc0f701b5 0x171c32f40f78332 0x6d615e81b48833 0xc4210bc2170aa9) (w 0x11ec3504311876a 0x110c1b689b4876b 0x28443a0436d93fa 0x85e10b84e48877)) (q (w 0x2152254c0030d8d 0x2e41c644e5862a 0xff41bc438d816a 0x1cca193c3270a07) (w 0x122c4dd453188da 0x123e24789e68a77 0x15222aac1350e19 0x16c0024135826a))) (q (q (w 0x14ce28c8532800b 0x62a1e8c35307a1 0xc540d8418b8a36 0xa6624682988363) (w 0x2aba0e4c1c90441 0x72455d422193fa 0x2c64f580b08393 0x277a16cc12905b1)) (q (w 0x1fd22a4c5c7027a 0x113e09e8549089e 0x16022b8c00d0725 0x199a003c603000e) (w 0x2c5a301c30b1382 0x22dc388463387ba 0x6a64a181a88c8f 0xeae24583ab11a1))))) (q (q (q (q (w 0x199e001858d0ebd 0x1a8636a858d0d89 0x171443f82a50799 0x121c27543cd892a) (w 0x1bb60518a1689d7 0x1c363b480030ef1 0x2a4407647338b0e 0x110c4fe836d06b2)) (q (w 0x161c2cb87c90e66 0x1de21b6c4fb0a1e 0x2f44dc873f94d2 0x13ec3ab879b06da) (w 0xdb62c387690a1e 0x1fda063c0c70395 0x143e2c38769015e 0x9c2063c0c701e1))) (q (q (w 0x9dc12d81c1029a 0x225c21e47c98996 0x1d5c39f87688ff3 0x1a3c1e6870a8e7f) (w 0x16643fb813b01ae 0xdb42c380c70e7e 0x1dc3e4870a818f 0x143c1b687f701ae)) (q (w 0x1b5406387330daa 0xc7c06b811c818f 0x13432a8031005e 0xc6072809d131a) (w 0x354328802f0381 0x394018873f01ae 0x1b541b685870b0a 0xbe063809d0996)))) (q (q (q (w 0x6444a985c1042d 0x17141c040318fb2 0x27438287f6813b 0xd3401840c7892a) (w 0x31c385869f0036 0x1c14385401b86da 0x1e6c04e801b01ae 0x1b543fb8495005e)) (q (w 0x1f8200dc7330fc2 0x6e00d8733017a 0x1772017c5870ed1 0x8b410240318666) (w 0x195204ec1250036 0x4ec4df89c70372 0x1e4204ec09d0d1e 0x1b444f240c78b0a))) (q (q (w 0x31c18a84250146 0x103c04e86f10262 0xf14232402f805e 0x177424783ab11a2) (w 0x1754347409d8262 0x6c1ff840111fe 0x115c54380c681cb 0x1da4072846514ee)) (q (w 0x4c429187570b0e 0x1e42063c09d0ef2 0x1d5c20684ff150e 0x207c11886f081cb) (w 0xbc39180e50266 0x2743bc86b70eae 0x13ac3b48389071e 0x31c24384ad08ae)))))) (q (q (q (q (q (w 0x25843fb402f8262 0x13e447f87910f36 0xbc20184050a0a 0x22c043402f8036) (w 0x164c108811b1522 0x1c2c06785890cd2 0x121c22884eb005e 0xbe09880c7071e)) (q (w 0x2743bc8a150ed1 0x121c246846508d6 0x4c401784b30962 0x994385402f8fee) (w 0x21fc11787f7019e 0x6c24a802f0b8a 0xaf4356801a810f 0x1254017887f0b8a))) (q (q (w 0x1c2c3f286ac8117 0xbc2e2887f0116 0x1fdc043801b092a 0xdbc1d88990805f) (w 0x22e3cf8a3e810f 0x6c204ec17f0f6d 0x1bc0b340c788c2 0x2dc059865481cb)) (q (w 0x4761cd86428237 0xada099c16f0389 0x32432e41679332 0x6e627a835a82df) (w 0x7063478ac31609 0x1fc20b7c16f0e15 0x1952102c84b0522 0x1eaa034c06900be)))) (q (q (q (w 0x32c32a42119592 0x3444fc421781aa 0x16543b480030ef2 0x1c8c156868e84cb) (w 0x4c409789c70f0e 0x10fc2398a4b0f56 0x85c059865506a2 0x1da40018779016e)) (q (w 0xf4c24f42ad8b2a 0x14343c3837708c2 0x11cc03b82ad0dba 0x2cc32a8351087e) (w 0xc3bc80b7042e 0x99613285950ed2 0x72c05081130881 0x1da4001877901da))) (q (q (w 0xc3bc80d10b2a 0x72a050c5950ed2 0x1de405080f11532 0x2862ca87690006) (w 0x48c252812d1585 0x16543b4846104ca 0x1e1c0c380a08227 0x104c15841138226)) (q (w 0x44c07741878822 0x2dc05982170396 0x1da400187790142 0x61c21140a18b2a) (w 0x1a40e040b3884e 0xb4405980a301ce 0x354019800f0f4a 0x1da43ab80030ef2))))) (q (q (q (q (w 0x122c55640b78b2a 0x35405b878701de 0x16543b480030ef2 0x44e06a8a40816f) (w 0x1e6c47488ff0421 0xd220c3c337077a 0x18e4300862f0f4e 0xc5418b81871506)) (q (w 0x2b0c2648369121a 0x1d043d2845908be 0x61e34787570006 0x1c2c0c385dd0f0d) (w 0x1a402280430516 0x44c05b80ef00a2 0x3c05086d504ce 0xc3bc80d50066))) (q (q (w 0x1de2007c5950ed2 0x3c08d8003139a 0x1da2007c5950ed2 0x23fc2b0404588c2) (w 0x46e2c487ac816f 0xa9c1f287371109 0x8b417384a5053e 0x4b43c3868f08c2)) (q (w 0x1b543a087a50262 0x16543b4800f0246 0x3c09780a10e46 0x286523864e801f) (w 0x109c12c83a50c41 0x17d45554187862a 0x1044209838314aa 0xd9c1b441c18afe)))) (q (q (q (w 0x84609c88308397 0x9640c385770301 0x4e407380a30bca 0x1d0c028805701ae) (w 0x202c37083150632 0x12e4375805b0dca 0x1bc447e80970dbe 0xef43108a0a842f)) (q (w 0x149c40586e110f6 0xc6446f8a3500ae 0x1b7c37583e710b6 0x61a116c6f1012e) (w 0x16402b80e90146 0x122c52f418780a2 0x1792132c6f111fa 0x1440c380e90146))) (q (q (w 0xccc1b2886d07ae 0xc5406b813b04ca 0x25c36f84b90dd6 0x8b437286f111fa) (w 0x61e40782170db2 0x202c370831511b5 0x25c36f81870cee 0x13a437441878de2)) (q (w 0x22d210bc17502fe 0x188431782950336 0x12ec56483bd0c72 0x149c29480c7034e) (w 0x246421686db0dd6 0xccc10b80570632 0x1b943a183e706ca 0x1b5c36f83150786))))))))) (q (q (q (q (q (q (q (q (w 0x25c28a88fd030e 0x1fdc2ac84b90de2 0x233431540c78342 0xf0c37280c710aa) (w 0x23f421686db0dd6 0x1bc404b86df062a 0x1b944dc88fc818f 0x203c37880c7045a)) (q (w 0x61e47689d6818f 0x1bba0cdc06f1151 0x4dc3fa41a7818e 0x9040d342178b8e) (w 0x69e378858b0dce 0x1ae43788a7911f9 0xf5425141a7834e 0x106c4dd88b2845b))) (q (q (w 0x122c4d586e48483 0x106c459824108e6 0x105c0614241901e 0x22f43d785f50076) (w 0x30e1ee849b0706 0x203a132c2410fa5 0x1fc56b429588c2 0x1b8c070811f0106)) (q (w 0x11cc1f4867708f6 0x69c14a84a1094a 0x99412086d9059a 0x245c36c426586ba) (w 0x105406142ad8482 0x127c3d788e10622 0x1ba413b86db0dd6 0xab43718265034e)))) (q (q (q (w 0xa5415686e308f6 0x1bc09940c3880e 0xbf40d9828480df 0x4ce16680cf0f9a) (w 0x30c372805b0de1 0x312061c2410db2 0x1b9437886e10b16 0x15fc2098aaa834f)) (q (w 0x5f402b88f48367 0x109c059830f062e 0x30c36b86db0dd6 0x5f402b87da8483) (w 0x1b5c36d85fd0bb2 0x98414b42658186 0x91c130c59d0582 0x29c05680fd04ca))) (q (q (w 0x127c23b82410202 0x1b6c375846105a2 0xf9c06180c70dae 0x1bbc37286b90dc2) (w 0xd2433640a7834e 0x98c1328001062e 0x16b42d381b3000e 0x17bc3178aa90a8a)) (q (w 0x2474319888d08fa 0x1bac1f380a7137a 0xc06386d70db6 0x1b940d386ef0dc2) (w 0x1e20380c30d72 0x860108027035d 0x702003c80b000d 0x1b9c293886b0a52))))) (q (q (q (q (w 0x30c36b86db0dd6 0x1bbc16886e1085a 0xd540b5880b0dbe 0x31437840a78dca) (w 0x19642f581b2818b 0x93c2b440c78a5e 0x7b451586d90b7a 0x16c42a180c703ca)) (q (w 0x1bc421680070aee 0x29c06284b90ab2 0x202c37080c30dae 0x196429640c78dca) (w 0x12e406381510c1e 0x1bac0538559018a 0x1b7c16886e10db6 0x1b9440588c106aa))) (q (q (w 0x29c2728628814f 0x1b7c40586e10de2 0x22411a40a786aa 0x73418786190e86) (w 0x15740f281d30a66 0x127c23b85ad1592 0x22616883e7094a 0x1a5404488210ddd)) (q (w 0x1c0d086db0dd6 0xb0c16083550dbe 0x30c36b82bd0db2 0x1b8405386e50de2) (w 0x202c37084611016 0x4c4003c9030dca 0x23f42dd88f88113 0x22604486f1000e)))) (q (q (q (w 0x15742b081e509b5 0x31632586f0814f 0xf4c1f581f10955 0x122c0628353060e) (w 0x25c36f80890dde 0x31e00386f111fa 0x31c1b2858b10dd 0x25c36f880b0dc2)) (q (w 0x25e06283330de2 0x1d8c1f9890b0db1 0x1cac26a85750b62 0x31419980970dd2) (w 0x30c36b80070112 0x1261e78048800f 0x16bc15483b914a9 0x10441cd882b0f6a))) (q (q (w 0x2bc42e84270aee 0x212044c461093e 0x2341d7840b078e 0x17e03f805f011e) (w 0x25e203fc1770351 0x25e2042c8cb0d66 0x1d72046c46908de 0x295204bc58d0006)) (q (w 0xe4a061c7b513b2 0x36445640c58686 0x36606a8342818f 0x2712080c5830ead) (w 0x160c3d5415180ca 0x67a080c1010a12 0x24a4104416b841e 0x69e1618996833f)))))) (q (q (q (q (q (w 0x16340d4c0030ec9 0x7b606887dc83cb 0x69c3a6892d0bbd 0x104c0f680270f2e) (w 0x1fc441584270af6 0x1e74057846110ba 0x7943ba825b0e72 0x7c42c6876483e3)) (q (w 0x1eaa0f8c7530f56 0x1eaa104c7830662 0x824107c77503ca 0x44c1c941f183e2) (w 0x82609789b31532 0x83c0f880070ea6 0xe4c4af88b883e3 0x35c0898a4b11ae))) (q (q (w 0x290c0bd80ea8227 0x44c06787750352 0x7c43a98707025e 0x38c06e839282f7) (w 0x66c07285408353 0x93c28689dd00de 0x1be20185c700b6 0x61a072c0d706fd)) (q (w 0xbc44ee856f09ea 0xb20c3c4030b8e 0x22ba016c4f5069e 0x20f20cdc5570faa) (w 0x7c600585c7027a 0xba40fa819b0add 0x100c2e382af0596 0x83e11f89d68337)))) (q (q (q (w 0x61e2e3818705f9 0x61a072c1f501c9 0xa1c072819b041e 0x1bc201802d0016) (w 0x66c0f8406f8b8e 0x100c016800b00de 0x28fc0dc805c805b 0xcac1c2800900da)) (q (w 0x11ac10b405d805a 0xa427a8a3e80df 0x119c571842b06b6 0xcb40048403001a) (w 0x3961a689148053 0x39400489b10a91 0xcb4516832d0052 0x171c22740298806))) (q (q (w 0x4f423884b281cb 0x16c20185c701ca 0xb402e8029030f 0x4f4099402982f6) (w 0xc2418589150b8e 0xb61cb8013002e 0x10602180410509 0x5bc521838d01d5)) (q (w 0x16c13b813d0d6e 0x5ec0728187005a 0x13d4217402d8052 0x73c12483730a7a) (w 0xe1420185c706fe 0x38c06e83868087 0x1d7a021c8230086 0x14d202ec76f0006))))) (q (q (q (q (w 0x290c17e83870492 0x232409b82cd0b8e 0xa4016804300de 0xa602d875702f6) (w 0x33c144824905e9 0x3c003402d859a 0x10e0b1817a801f 0x5400580110939)) (q (w 0x199c3b7400b8086 0x5647b876a8023 0xb12021c0970ed9 0x1e1a037c1cd0c3e) (w 0x26241694097805e 0x4ce2c1870a81cb 0xba0b7c58d0e15 0x6a4062402f8b06))) (q (q (w 0x1f14430834a818b 0x26ec08a88a2830f 0x35c0c380c511ae 0xa7441b40c58266) (w 0x161c1db413384ba 0x66e0578788830f 0x6a62c385830e19 0x160c3c340c5818a)) (q (w 0x316062802f805e 0x1c9a045c4030115 0xcf421c41b988ea 0x7e40ae41cf8182) (w 0x7d601d80b083e3 0xaf44f2883504e2 0x219c21e420f84b6 0x7d413e4217857a)))) (q (q (q (w 0x11120fac25b04fe 0x5ca11ac9e5017a 0x5ce40d820d09c2 0xb5c0d0801b0b9d) (w 0x6e27d85990b06 0x13ec2c189d5012d 0x32c4338440841b 0x85c270802b0616)) (q (w 0x6c10685430aca 0x3142cc8193057a 0xb5c00c81a909f6 0x160c27987228037) (w 0x5cc109401b8036 0x16142c489d50036 0x25c0d484fb07a2 0x96c1c8401b8b06))) (q (q (w 0x4c00b864c8057 0x36237846d001a 0xc0a065c5830e45 0x2d41c9417382aa) (w 0x3640c9c8d701d6 0x1d5a0d4c12f01a2 0x1da20cdc7910336 0x46c003819b0352)) (q (w 0x160c4c785850daa 0x6c06282770b2e 0x1e440b980068337 0x1de436a811b0f4a) (w 0x3142cb85830b0a 0x66e065819b0036 0x8362c285830f21 0x66a0dac1b50d01))))))) (q (q (q (q (q (q (w 0x554062825b14ea 0x8342cb811b000e 0x1b1200dc01b0daa 0x6a062c6c3062a) (w 0x4c2b8401b8b06 0x166c3244013802e 0x46e550868a802f 0x12ca0cdca930c41)) (q (w 0x4dc1d5420d8a62 0x84e1fd8012826f 0x85e42f839b0ac5 0x295211fc30f14a9) (w 0xc3a3424182b6 0x1dc24842498e8a 0x32c3ec85b90e1a 0x14a40ad894884c7))) (q (q (w 0xa1e196831e84cb 0x14e214ac5830da9 0x201427584190866 0x13bc36a429785ae) (w 0xabe06889f6855b 0x1b1c00182970d89 0xab425942978b8e 0xab609e85c70806)) (q (w 0x171c156813d11a5 0x2c36a4297852e 0x148421142ad8d76 0x1ef405e84610942) (w 0x1ed436a800b0d76 0x1b242ac835d0b66 0x11fc17c42b1852e 0x128409182b785fa)))) (q (q (q (w 0xb5c348854708c2 0xac415a86d50ab2 0x2782158c2970d92 0x17b430d85d7015a) (w 0x1a162c4130366 0xb1450382cb8b1e 0x2c23086bb030a 0x1b3c35f84cf0daa)) (q (w 0x153c216855906ba 0x16b414b86c908ee 0x18da162c2b10b4e 0x4bc4d981511532) (w 0xab442882d3800e 0x16b4162855906ba 0x13d44ad42ad8562 0xab62a182ad0d9a))) (q (q (w 0x162c52a831b0d95 0xbcc2d881e70d76 0x109c2ed826f0016 0x1b542bf85770822) (w 0x1b34169885d015e 0xd7436786bf03da 0x1b2423082ad0ab2 0x1b5214bc4a9052e)) (q (w 0x198c0af42ad8b1a 0x57e1ea84970c36 0xd1a158c0030d41 0xb16469853908de) (w 0x9ba169c4790459 0xb9c0fd87810b56 0x24cc2b042e985c2 0x16343b042f18a9a))))) (q (q (q (q (w 0x163c01a42f38f4a 0x19940ab875c85f3 0x55e265855909da 0xc4c01082270185) (w 0x91c2ec80590e86 0x5d427381570eca 0x15ec19983bd0a86 0x10e40dc87e314a2)) (q (w 0x10ec179858d086a 0x204429581cf0006 0x253c3ff415788f6 0x9c10f82270356) (w 0x1643a183130042 0x2044001843b05e6 0x91a010c3bf08f6 0x51401080f308b6))) (q (q (w 0xc21d82f3077e 0xada010c47b1022 0x843b280598b7a 0x1a8c17c8157025e) (w 0x62a079c0030b1a 0x1ed4010817715b6 0x55c5658811105e 0x77415a84cb08f6)) (q (w 0x163435180f30592 0x26f2010c2f90006 0x16f43b281450206 0x11ec351800704ea) (w 0x163401082b105f2 0x8600189590006 0x20e2079c58b0085 0x55e56587b509a6)))) (q (q (q (w 0x1f720bbc1eb118d 0x99c0b840d581aa 0x62e1338a9082e3 0xd20dcc2670d51) (w 0x824003403584ce 0x1e0308006839f 0xb2a030c18b1395 0x26bc04641dd815e)) (q (w 0x22541e442098b7e 0x6cc36382b502fa 0x15fc2df86a50476 0xc3c20883830bea) (w 0x1cb405984270846 0x2341d982090e8e 0x1d643b8889b08ae 0x5f63ac81dd00b6))) (q (q (w 0x16fc0be8a770109 0x12b42438978810b 0x6ce0be85bf14ee 0xc54260857b05ed) (w 0xb2c3a387590086 0x16fc2d28525010a 0x16940d9853f02fa 0xb2c118817d0b7e)) (q (w 0x4f402d889b0eb2 0x112a0bec70d010b 0xfd410941b38582 0x6600c860283bb) (w 0x826234846f0555 0x84e20185c7094d 0x1da2113c7af0e89 0x462118c131125e)))))) (q (q (q (q (q (w 0xd044aa88071326 0x1c4408cc2650ba2 0x11cc3ac870d0b7e 0xe6425984ab113e) (w 0x1ca43b0801303ba 0x23943b281310d82 0x1582118c4cb0462 0xf4c34087110466)) (q (w 0x4c425582e3143e 0x9963b284cb11ca 0x149c4a5839b0ab9 0x16fc3ac87110232) (w 0x1ca43b089af12e2 0x1da426588e50262 0x121c13241198eca 0x1da408c85310462))) (q (q (w 0x14440ec889a8233 0xccc218808713ca 0x16fc3ac87110fa2 0xfd44d789710b6e) (w 0x239409882650a62 0x1d7408c84730996 0x15f449240878ed2 0x774106411984fa)) (q (w 0x76609788ef06c2 0x232c47783610025 0x1d6401087451012 0x16fc16b875f092a) (w 0x8c64c1875c841b 0x99609788a50f95 0x8ee47b823b1149 0x226c133c05b1149)))) (q (q (q (w 0x9d621688f70b1a 0x27fc0cb80b50ca9 0x67438580cd050a 0x33c14288d70096) (w 0x1da43c387230e16 0x1c2a025c26504ea 0x3363c387790a76 0x99c0cbc58d0df1)) (q (w 0x1e6a0cec0cd0cc2 0x19ac2d4426592a6 0x21644c9855f0ac2 0x9d421d86a1001e) (w 0x23c41324267833a 0x1584335839f1222 0x10ec13389930abe 0x9960ce82750e16))) (q (q (w 0x1e1c13280050095 0x67413a870b0e46 0x1e1c4dc870c800b 0xcc4042404b8836) (w 0x144424419d8836 0x67437e86c9035a 0x90c1b1419d8006 0x1bf442080e106fe)) (q (w 0x4a132c6a70ed6 0x99e47588cb1112 0x19e41338a310ded 0xbec127824d0e0e) (w 0x1a5c4ab848b1082 0x994042805b0b7e 0x12c001841b033a 0x14ec38a404b800a))))) (q (q (q (q (w 0x106c02586f30c8e 0x7ec0ff8207000a 0x7dc0e382bf0586 0x24b43f64005856a) (w 0x12e2bf84130502 0x702042c17f0231 0x46621184270746 0x16f415b82b31059)) (q (w 0x71e2c18778833b 0x1dda0b2c1650eb1 0x15ec02541c7838e 0x80c10388508097) (w 0x7ee22d87c683ef 0x13a0ffc3ed1609 0x724173404d809a 0x11ec2a287e2809f))) (q (q (w 0x99601c85e28393 0x218a13ac3db0ab9 0x16d40ba82b512ca 0x157a13ec5450ba2) (w 0xa8c115826d03d6 0xa0614e86888457 0x1e52155c58b0da9 0x77c42542b3857e)) (q (w 0xafe316824a856f 0x15141788aa705b9 0xc3c1ee83648593 0xbde057883a85e3) (w 0x135a17cc8cf0ac1 0x16c40e685750c5a 0x7e416e41cd92da 0xcc436341f99266)))) (q (q (q (w 0xb7615686c50006 0x1f0206ec0dd0889 0x2ca17dc8510076 0x24a411b4047808e) (w 0xb6417282a7053e 0x1b3c35d886308a6 0x221423e891b0d7e 0x8de09482ad0d8a)) (q (w 0x16ba14fc61b057d 0x74c2cd89810892 0x291c2ae85610446 0x151427186cc8447) (w 0xd9419982230a86 0x1b2c15686c50d7e 0xe42e942238556 0x25a417885fb06d6))) (q (q (w 0x9ae13581b0854f 0x8c20982a705a9 0x109c43584bb126e 0x8e48c885505a2) (w 0x117c0c0815f053d 0x233426084e50aea 0x22ac162415f9232 0xac436386d50262)) (q (w 0x6c448c89da8303 0x139425283d507ba 0x1b2c35f86c3018a 0xab436284610556) (w 0x22e411b429f8252 0x1b1c06887dd094a 0xab436284610562 0x156414f835d0252)))))))) (q (q (q (q (q (q (q (w 0x8a14fc1810d92 0x6c439881eb015e 0xa5c36180c502be 0x1b24230829f0d7a) (w 0x1b1435f86cf0302 0xac415586cb055a 0x151c36a40238ab2 0x1b520afc0230ab2)) (q (w 0x17320c0c0230b76 0x75c16b80230596 0x1b140c086c9052a 0x2152011c15f055a) (w 0x258c1868333083e 0x1b14366851106f2 0x1b4c15586cb055a 0x1cc011829507a6))) (q (q (w 0x10fc06b823682bf 0x26ac239815f069e 0xf9c1f686c30cea 0x1b142308129094a) (w 0x1b4c15886c7055a 0xeec050415f8046 0x243c32b88c50a8a 0x1b2c36784b504fa)) (q (w 0x1b4c15886c70556 0xd3c2ee40a18046 0x1b241ae80a10d9a 0x28615886c702be) (w 0x19d42ee82090269 0x1b1c34880a1024a 0x1b540af86c90562 0x115c2d080068143)))) (q (q (q (w 0x19d409d89ed075a 0x122411183d307d6 0x1b5428a86d30766 0x1b0c01180c50296) (w 0x1b1415586cb0142 0x1b1c0af86c9055a 0x32003c2950562 0x152c111400d88d2)) (q (w 0x31436983eb1466 0x1b0c15585150d96 0xa5401182ad0142 0x1b1c0188364826b) (w 0x3140af86c90562 0xaac36580a10d86 0x122c4f64031855a 0x4d433a803107a6))) (q (q (w 0x1b2436a8007001a 0x1e15886c702be 0x1b541f382dd0d91 0x8c36980070d7a) (w 0x1084056819a8063 0x1b2423082d10e62 0xd941b580390662 0x1b1c15686c50062)) (q (w 0xaac36586d50562 0x1b4c00386bd0d9e 0x2bc0e740318046 0xcc43648461084e) (w 0xac436382ad0d8a 0x1b0c00386bd0daa 0x6642b540318062 0x2b643ee87ff0d9a))))) (q (q (q (q (w 0x12f425f85770822 0x176c42e82a10552 0x73c06880af1076 0x1b1c19886c908c2) (w 0x1b3c35f86d50562 0x8c36980070d7a 0xc406286c50636 0x1e15586cb055a)) (q (w 0x8e20d800302f9 0xcc401185bf03b1 0xb5c24a823a8063 0xcc401186a302fa) (w 0x286358874e8073 0x2fc06081b30409 0x51c042809d040e 0x1d1401c833b000e))) (q (q (w 0x8c0be820d0ec2 0x163401889eb0662 0xbec53140238596 0xe6096805e8063) (w 0x17e161828310a1 0x21631c88010b85 0xdac1b2801d04c9 0x27623086f8803b)) (q (w 0x2b634080030d05 0x1bea05fc23d0d25 0x1d1a060c02300b6 0x15fc56082ef04b2) (w 0x1db415289f504e6 0x16ec2c68759015e 0x31609882cb0b16 0x1a09ac12d086d)))) (q (q (q (w 0xb2c007415f838a 0x46e441811a801f 0x1d120c0c12f111d 0x2394564419988c2) (w 0x18c1c9419b8eca 0x4e412b41b191ae 0x54609781508367 0xe4a031c063000d)) (q (w 0x6c25b88d70366 0x12dc0d841b38272 0x6c09780d10922 0x6cc05b80068363) (w 0x15641ae83e70362 0x6c3cd8545012e 0xc0e3858301a2 0x2a0400340978b2e))) (q (q (w 0x44c13187910e16 0x71c20d87570b0a 0x28c04b85970006 0x160c00782d7055e) (w 0x4bc2cb8003038e 0x1c4298790812f 0xd742858585121a 0x1e6c04b81010f56)) (q (w 0x61c00d800f0b06 0x25e2c886fe8037 0xe4a05bc17510a1 0x7c4428410192be) (w 0x107413586728227 0x6c613483150f12 0x226a0d9c0050ad5 0xbec05941c58b1a)))))) (q (q (q (q (q (w 0x143400341cf83ea 0x7ae00182f283b3 0x7e2016c12f0059 0x54c0a041f183fa) (w 0x7e629382168283 0x1a061c3050185 0x91400341fd8486 0x85e1268006841b)) (q (w 0x1a111c24f000d 0x13dc003423789e2 0x8f627e80068477 0x1a121c251000d) (w 0x1d4003407180e2 0x1de03b800680eb 0x1a035c06b000d 0x634003406780ce))) (q (q (w 0x6460c88006831b 0x1a0b4c169000d 0x6ec003418f831e 0x70e0e180068377) (w 0x5c2003c1bf000d 0x88c0e141718342 0x6fe03b83748343 0x1c4207bc55101ed)) (q (w 0x159a122c7170b22 0x15fc1f8424d80ae 0x1d0a127c26d029e 0xd2c1c942518602) (w 0x87c04f425780d6 0x22441268858813f 0x260048286843f 0x93603b81d906ed)))) (q (q (q (w 0xe4a131c06b1535 0x34e58380ef01a6 0xe4a129c0c904a5 0xa2a020c0d30082) (w 0x9960c8873b017a 0x94c06980630725 0x714385426984c6 0x46008879a838b)) (q (w 0x270a135c58d0e89 0x9f606b8285141a 0x38e0c780e30509 0x29aa141c2a30d5d) (w 0x18c3eb42858322 0x11cc0ba8986850f 0xa562a2837d10d2 0x47e21f8049023d))) (q (q (w 0x140a0b8c1ef02e1 0x1eea0f7c3290a02 0x34a14bc80712ce 0xf2c12a40d39622) (w 0xa9e0c88256853f 0x5b62a2816d0f75 0x10b4155c0150f0d 0x266408985e6855b)) (q (w 0xac17d82df0e3a 0x70a089c2bb04b6 0x1fc2158c1910476 0x522012c027004a) (w 0x35c145818f0322 0x6ac0298238804f 0x814052887110b2 0x2b5403f82a90542))))) (q (q (q (q (w 0x96c07f803d02aa 0x2bc23085da807b 0xdec1a2405382aa 0x22ec311862d09b2) (w 0x109c19f85d70af6 0xa842ed815310ba 0x1fe057883b0552 0x19c0ec818f0341)) (q (w 0x22c414f8ad280cf 0x18c03582570726 0x2c1ae80268293 0x8c02d86f6804f) (w 0x8c02d86f882a7 0xa9417b405b8e22 0xfdc2338012831f 0x4f4517865f095a))) (q (q (w 0x8e609e82688343 0x197c275848d0025 0xe4a12bc13d0342 0x1d3a031c06300d6) (w 0x1fcc3a1406b8ea2 0x77444f4269804a 0xa2e199890883bb 0x203214fc1291039)) (q (w 0x1ca44a482310d36 0x85c03a815e8463 0x9a41f3828e80eb 0xce41b4428f93d6) (w 0xfba15dc3d700ae 0x3444e442bf858e 0x10646b8040858b 0xf02127c155049d)))) (q (q (q (w 0x1dc3d884430b46 0x2e41c942c781ae 0x76403b83268173 0xb564c489bc8597) (w 0x231447884dd133d 0x10a448887ff0c16 0x7c4490872f08c6 0x11840cd875f11ca)) (q (w 0xf9c4de84a508fa 0x297c383419b8ea2 0xcc26c8359030a 0x2cc547847306be) (w 0x221425282d1084e 0x1d943cb8461015e 0x111c0cd8751071e 0x64416689648067))) (q (q (w 0x1d342a68920830b 0x1be43f8882b097e 0x1c440c080a3030a 0x189423087ef01ca) (w 0x21dc085898b1312 0x3e422280630666 0x115c22a875101a2 0xf9c4de84a508e6)) (q (w 0x162c3c640338066 0x118405787ab0e62 0xce4f580330eca 0x18c1b4833301b9) (w 0x248c4de40dd80a2 0x1294224819b06a6 0x3e64f583e7137a 0x20c38f8217011d))))))) (q (q (q (q (w 0x46c50b8071025a 0x2174252857f07a6 0x3e43b28461015e 0x3d2019c0330026) (w 0x1ec08681110526 0x4b42fc82170122 0xf4c1ed870f00e2 0x129405480e50cfe)) (q (w 0x6640dc888503fe 0x1d3c3a98931123a 0xce4f580330e8a 0x211a03dc2cd01c5) (w 0x20ac3f8874d097e 0x2aac120826c8107 0xc9404180a50212 0x61404e825b04d2))) (q (q (w 0x132c12588170e22 0x17bc312862f0336 0x3944c5898908ee 0xf9c4de84a508fa) (w 0x7a041c9eb085a 0x1f603e80811082 0x1c7c10b8091011e 0x46c50b8071025a)) (q (w 0x12943d5857f07a6 0x1d9423080af10ba 0xcc1cc806b0106 0x1f4048406b8176) (w 0x39438782171126 0xf4c08d8071025a 0x66444284a50eae 0x1d14392874f0ea6)))) (w 0xcc1c2839900d6 0x19c0bb092a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(2,6442967087),(3,8560081975006121230376),(4,70126184003809830262341765),(5,1139516820878655560),(6,139103322218702),(7,52),(8,15436791910),(9,14631420108),(10,139103255052384),(11,304565289740626086699383488578),(12,7932964723096904826934),(13,2040001),(14,123615616863447787264712722),(15,869298093988085922),(16,9335092938919666851895),(17,139103321989175),(18,37936842579973),(19,9335020881332071694376),(20,1013416031312281672),(21,2398355985748178935849),(22,132504104698039),(23,2039904),(24,16948995738812707946740435164724346884),(25,594276206442107078777915113504),(26,1139537705760907317),(28,8855446071660090892423),(30,277330609060684544903332929577),(31,423386197420032007),(32,855784545252982930),(33,139103523487844),(34,138552692973661),(35,8052379083746471807875246555832326),(36,126457260597391),(37,255041643134230378743746314244),(38,109414159147143),(39,1248986025796747394734326425294449235884195872),(41,454916894383054889),(44,9335137974922853499040),(45,1139534415010627648),(46,126458200227942),(47,67073900716079),(48,116558971068469),(49,9799016488),(51,8892235973168259457064),(52,138548264181897),(55,32038895686787773938122796),(56,9731907624),(58,8560194579840212541480),(59,13490004008),(60,8486484173537817460935),(61,968380035038765096),(63,1182079708474612021998304872019809285129445382),(66,1248986027458586655322505057374892405438300176),(67,594280135930690272612670144565),(68,32040113311523071429369909),(69,633898146455049152787792527496),(70,9335065932723589333078),(75,117110202990646),(77,391853304319385607),(78,954863183070994486),(79,62129655111721),(80,125357748215893),(83,2292184664060767528668248936874000),(84,50583239565331),(86,117661972430864),(88,25995041347460474903633926),(89,32039928803546089866297350),(91,91813382119477),(92,117107988775046),(93,163),(95,9445602264933461147793),(96,1139534415145738326),(97,279806488881108985259024113708),(98,9335137992516649533505),(99,62129319952454),(101,16711680064),(102,138544908255286),(105,117110270591112),(106,127008023060615),(108,15503908999),(109,118210050556051),(110,67103315912797668027998248),(111,17614197995914661580137761797780652076),(121,16980295780),(123,67077122310191),(125,851235858467405865),(127,55528894382085),(128,1040449724912550020),(129,51130982113313),(135,698225990771489792647470661644),(137,262469584900340221157644345391),(140,18112881605794428115308804302784790548),(142,262473514794769751731304177668),(143,69521425950593788385951894),(144,508963389520404553),(149,436884902009708561),(153,454899300452180009),(154,999912929481638033),(155,1153045214095057089),(159,508967236401438737),(160,2150150837085366486082543937691666),(161,10847144907794660253702),(162,508960090381541449),(163,495452588557656105),(164,8486470657789723222056),(165,46733808115765),(167,250089278182088114108220383238),(168,13490462855),(169,1139534414206214216),(171,3800466180030908055591),(174,144296673280162957671179105701973771796520),(175,1044931881580167208),(176,10773348923201055662084),(177,1139543209829392546),(178,7896161273952053157941),(179,144296839149656702550584573363150118862852),(180,125905692565544),(181,1035932929870848134),(182,824241202765029446),(183,14295679030),(184,4888635188179079686844482884902953),(185,3911164655021236592681),(187,508963385963290661),(188,549464995813982215),(189,131954348261448),(190,1013427578131193942),(192,118210453209224),(193,508963389318815791),(194,1040449724376080424),(195,2039892),(196,262474118076966323544475885574),(197,116558232870965),(198,100617059360808),(199,50583239663669),(200,127005875298344),(201,117108727005318),(202,127005875363990),(203,139100435415094),(206,1139543209829220512),(207,4058562949632722518030),(208,9445818456959444754625),(211,56628540227631),(212,127008023158977),(216,77380586962747860722294825),(217,67077793382447),(218,64078381538763922316124201),(219,15100993672),(220,900766659550552085),(221,792724804889280552),(222,8560329635047307460663),(223,1044945627757707304),(224,2150148369366570327995353840148524),(225,1044931881714384936),(226,14362787894),(227,14362280022),(228,508963389251969046),(229,42336097189896),(230,2231327530823025293630213061984300),(231,2150163224949346994436955225645109),(233,279807395833728110513388732462),(234,495452588758982663),(235,53332018733109),(236,132506789158952),(237,102266259734690),(238,8302025744948517216416),(242,139104327958615),(244,141303419248704),(245,876631),(246,15503909065),(247,1085493418036633736),(249,463906499438485545),(250,3173222820734921252885),(251,61026586763311),(252,4169419066555477917737),(253,262472608211071987804788867116),(254,106114751766568),(255,62128917282833),(256,30239925592079),(258,32038969437732522441342982),(260,76472860120872193237770402),(261,1085493418036633764),(262,132503030833192),(263,3173222822384188694564),(264,110513871831185),(265,1085491219684466881),(266,9334921801041160978575),(267,106114751537192),(268,46733271162933),(271,144296506558704021870308485023238975537156),(272,8486470657788179824788),(273,132504104607784),(274,35737148137504),(275,64080447601127274584899666),(277,4169459592355054501933),(278,436900846203641888),(280,310372745445669100735007206231499797200928),(282,8191322751502939250741),(283,128108608659496),(284,1013427027100229672),(285,132506789404712),(286,128108608430120),(287,17614096571487847391846150227083321388),(289,132503030603816),(290,105559827841088),(291,8032114009534794968867087099314217),(292,117661972889672),(293,98531217821736868141146180),(294,1085481872896081960),(295,250090185171618751255503347753),(296,1010193227790348134743839997960),(297,117110270591123),(298,1035941177416278183),(299,1153054010859233473),(300,454910297112125460),(304,32989308706842),(305,1013427027099820072),(306,1040432125545472040),(307,77380587521269540593410208),(308,4169401049958079438853),(309,139101643374664),(314,1010193228270044560848354754626),(316,382836208453361669),(318,1035946125218529463),(320,35738087759892),(321,508942496181952557),(322,127008022913064),(323,675614167583424552),(324,12282331286),(325,131404995027045),(327,18777414486423941722101818540110790662),(328,32038969464754120205443078),(330,968374535265853543),(331,968356390840885310),(332,72846082598948770449334408),(335,53332421566529),(339,8523364136588206456872),(341,15034138720),(342,15033172055),(343,14429986964),(344,8892371075659052679208),(345,62128715735087),(347,270246217769164845),(349,508950193501446151),(351,6815169433920379027678899676250128),(354,118207433285765),(355,7933059328928937951272),(356,62129319837743),(357,1085484621943611432),(360,53332488609865),(361,436896997912944672),(362,1002765587886708770519097294880),(365,292763115588943889),(369,1013431976714641553),(372,17614096554156082120668584334258864148),(374,633901470742785174533928747168),(380,58337681405918565769265232),(381,34088551882759),(398,16912670852),(400,25390246441303524251942918),(401,11953940561512800755716),(402,11953940565911115702276),(407,864791188107345973),(408,139103322169537),(410,62129319927895),(427,1581239),(428,1035941177416278150),(433,106115624304816),(440,10067542161),(446,824241202765029470),(447,106115154411670),(449,15053020595190753755202),(453,56630956449865),(457,9798992004),(458,7181353014),(462,262473513614020486333089488900),(467,4169419074803425943564),(468,1044947826982305928),(469,1153045214095057056),(474,53332153065504),(479,62128246087753),(504,391858250309730311),(508,62128917176382),(550,100616052572296),(553,53330676514871),(577,2150173131189928875084352686768172),(578,123709756727446),(584,14429986952),(585,8560329690577946525758),(599,463926290647785513),(609,8412201745201760739369),(610,463922444504735799),(611,824220861128753239),(614,1876075),(616,824215363167903817),(622,7382458423),(643,981902380739707084),(649,9150634525732254580777),(651,508960090515800137),(661,51682885427219),(664,1139534415615606868),(665,4021840609816753848364),(667,508963389050380329),(681,30240126918697),(682,1013423728363749521),(683,131407076245678),(685,140752588628049),(697,110513200726161),(719,29140078370836),(747,1769950938648330244),(749,414377898519330836),(750,15101255878),(752,18777576775419493418981424908378406953),(753,1842008532686258180),(756,292763115857453076),(760,212945636320753039272520499204),(761,16979525716),(766,3252517),(770,127008023060663),(771,423372453860253716),(773,3350823),(774,2068969203979667413389927084244996),(776,1783483730447679532),(777,1819512527466643500),(778,1842030525603495980),(779,53332622778385),(782,14794766178158820032578),(786,3252549),(787,3318085),(791,3252551),(792,3318087),(793,436895898267099168),(794,14942340130748496445506),(796,14610298737421724516418),(797,224307217989731),(798,968374535534575763),(799,243207025469734916),(800,139101106634816),(801,262473514794756239832910438404),(802,3318097),(803,117661972824128),(804,262472306053458114634320543810),(807,18279035132505850278052481566780014636),(809,508963389319077961),(813,463901001746030614),(820,15100993684),(823,508967235126427693),(824,9482765964655509372982),(825,454900949786730537),(830,262463237818372264576912883718),(844,1117015317564457080),(846,70125113953013925757911172),(853,29140346839060),(858,35737684967444),(872,10738630679),(886,81917978779698),(890,2048766033420227578026672261546020),(898,83017490423861),(902,16913187028),(910,47832917008403),(919,62129789599789),(920,454914145604149268),(922,62568921720526574835605640),(934,1819512527668027438),(936,131948576776265),(945,67077591801911),(953,55530236583941),(960,292763115857379348),(965,9335137992517187502225),(977,454899299512557576),(985,328798509677707281),(986,6308913214),(988,144296340263207871467024375518977994047492),(991,51682885394454),(993,508960088569323561),(998,15100723336),(999,12953239688),(1003,82472499675200),(1006,127008023060630),(1007,391843407506776071),(1010,12282150975),(1011,53331481927712),(1012,508963389251969062),(1013,12953510054),(1016,30240126828564),(1020,1035949974515990728),(1022,62129319837744),(1023,262470492037476332793191841836),(1025,633901471333153050184327495884),(1027,62129319952446),(1032,6308716599),(1033,6308741171),(1034,7010483406423381401742),(1036,633898146676441616215547707565),(1042,139103254118496),(1043,454899300049428500),(1044,53330676473909),(1045,32989040254996),(1047,51681207705638),(1049,35737819299878),(1050,35737819324454),(1051,454896551270432809),(1053,414377898989232148),(1054,77380144655277889642840224),(1055,4169401061504159506485),(1056,1139516821281816738),(1057,35737685065760),(1060,12953510024),(1061,32989040255012),(1062,35738154827823),(1063,53332018855968),(1064,34088551882790),(1067,436900845800923153),(1070,53332018872373),(1081,8412616117598292582454),(1082,508960089106333704),(1084,508960090381426720),(1086,4169419059958408093734),(1090,53332622876704),(1093,53332018872340),(1097,4868332964281059952614886513688712),(1100,999887088206897294),(1101,117661972742198),(1102,4058720596511609569328),(1104,8302025743298712887456),(1106,139101106503744),(1107,35737685008401),(1109,1153060607929049303),(1119,8187945039),(1120,6510305342),(1121,118209782218888),(1123,62129655570480),(1128,1153045214095081632),(1130,463922444504735806),(1131,10738647173),(1132,508946894630821896),(1134,88255274455431388676268036),(1136,463922444504735766),(1137,508942496047636512),(1138,1080990368634101844),(1139,463918595878494230),(1145,100616455241791),(1151,1135039057156775977),(1152,14429904991),(1154,454899300049502253),(1160,32946918338680239438708780),(1161,127008022913159),(1163,14429986999),(1165,6510305312),(1166,53332421550112),(1168,508967238280945737),(1172,3691388975),(1174,463924641380319239),(1178,6308634671),(1181,118210990080145),(1186,56631425687559),(1188,59380540940324),(1192,876638),(1194,6308765755),(1199,127008023060627),(1202,118210252169382),(1205,118203875909655),(1208,14430101705),(1214,118210990366855),(1215,2150168177918171692144604718940204),(1220,14942340134597927993410),(1221,14610298741271156064322),(1234,2150190453584401461496005454520324),(1243,8486515702033475092617),(1244,1843415),(1245,14899929271),(1249,1035946125218201734),(1265,52232909922324),(1266,35737819324438),(1269,67),(1274,46733606690866),(1278,14430101654),(1280,110510986133649),(1291,35737685082132),(1297,81917978796085),(1301,35738154885168),(1307,53330676531260),(1309,14698602646),(1313,110513200824455),(1315,7382507579),(1316,118209782030471),(1318,15100723348),(1326,927845989125062799),(1327,122060220711095),(1333,14429905062),(1337,62128917299217),(1342,9445818460806795092077),(1349,495452590436966473),(1350,495452590638293065),(1351,54432000286740),(1353,508962288800735305),(1362,14899929286),(1363,62127776063527),(1365,10256777048639016419346),(1371,53332622811168),(1378,262460819745340580137078677510),(1383,1499302),(1386,454892702778335252),(1396,62128782958640),(1399,508942496182009897),(1403,3726571094802407170065),(1407,463904850171043881),(1420,262474118076930293647676858374),(1423,1819512527936544812)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2549785 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xb92035c0d701cd 0x18d44bf8b1f126a 0x20e1ac8a5e80fb 0x20ea048c12f0339) (w 0x2bc39885db11ba 0x213c24b80470002 0x27ac31a898b0bfe 0x11e23b847d0c66)) (q (w 0xad43d2812f00b1 0xe543b185b10e36 0x10b4023851f0a36 0xbfa023c0bb0066) (w 0x16f40478059042a 0x11c44240598272 0x12e4118875e808f 0x77c19280dd0562))) (q (q (w 0x294055801d013a 0xba4229821b163e 0x1564152884305c2 0x262c312898908e6) (w 0x1d84394847d0706 0x7625287e71236 0x43a047c0bb0121 0xae458f80a503c6)) (q (w 0x7417082e9092e 0x23c38882a51086 0x262423e861d0bee 0x246c3f387290ec2) (w 0x1ac04e401d8ed2 0x1e04229812d0146 0x1ca43b0807d054a 0x1f603884a11236)))) (q (q (q (w 0x90c03e80590e21 0xfa41ea868100e2 0x1f9c00e84a307a6 0xcc02380bb0ed2) (w 0x285c047870e803b 0x6e43ab885d0afe 0x76019801d0e8a 0x147c28d87630729)) (q (w 0xb0c0fb85b48067 0x16606e806a808f 0x1f615a85ad05f1 0x17b421380250bad) (w 0x27ac17d8aab03ea 0x92a048c0a904b6 0x9c4318863b097a 0x254304860b0b02))) (q (q (w 0x151414781430132 0x2a9c12d859d09ba 0xbd40c68840812b 0x162c439409992ca) (w 0x2a605784270e16 0xd6206ec2850e31 0x6141668687026a 0x15401b84d901ba)) (q (w 0x2cc52f833306d2 0x164051818b151e 0x11f4239812301c2 0x4a424c849b0152) (w 0x1562168395003a 0x1ec33f81350105 0x49c0688185059a 0x126405480550e1e))))) (q (q (q (q (w 0x15600e812908e6 0x1c2c1f3808f0e0d 0x1bdc04e86f3093e 0x108c3f287b480b3) (w 0x35c038806b0146 0xfa448b867b00d7 0x1640918461093e 0x1ee00e812900aa)) (q (w 0x1ec093806b0cfd 0x48c02a805908c2 0x7202ac01d0252 0x40c02a40598252) (w 0xaa411f406b803a 0x8640e784270822 0xb4403dc0af10ba 0x20e4f5870f0e36))) (q (q (w 0x1ea054c30f0381 0x1ee23e89eb085a 0x1ec3a8808f0f49 0x23c053875280f7) (w 0x1ec3a78757024e 0x24416182c10b5a 0x16403580830936 0x166216801d00aa)) (q (w 0x27ac02c89510111 0xb3404c405580aa 0x2dc0dd40598176 0x127c14d814d00fa) (w 0x1be4081882b0fe2 0x23c3b283e700b2 0x1c40c080a30ed2 0x49c3888681042e)))) (q (q (q (w 0x48c02a87450252 0x23cc409401d803a 0x15c0bc87fe80ab 0x2cc2bb830f0542) (w 0x167c42e84271076 0x1ba035c477015e 0x1ed415085af040e 0x167c42e883b0aee)) (q (w 0xe54168806b015e 0x27ac23081d7085a 0x162c3ab406b803a 0x1ac03dc0530e96) (w 0x2a4213406b803a 0xb44057859f10ba 0x1f426680a080fb 0x1ac4f5842d08c2))) (q (q (w 0x1ae00e807b003a 0x1eb403dc4610be5 0x1f42c3804480fb 0x1c1414b404580f6) (w 0x114017407b857a 0xbc4dc8784805f 0x17cc3d6402f808a 0x804553819e808b)) (q (w 0x60c327407d8586 0x2662c687ac8107 0x76a009ca3b0025 0x2ec41e40a18176) (w 0x2a605d8840814f 0x7a059c0bb0d39 0x2ec0b1401f8176 0x37605d8298816f)))))) (q (q (q (q (q (w 0x2fa070c0bb0411 0x2ec16340bf8176 0xaa4150839c8177 0x2bc10c827100be) (w 0x8dc0b540e384b6 0x7c0b481bb02be 0x1cd4449401f85ea 0x7c05482cf0102)) (q (w 0x1c410b80d10072 0x21e409181270d1a 0x1d543c287a9005e 0x1640fe837e803f) (w 0x1c8400f80d7025e 0x2bc0178730803f 0x17cc00f87550f1e 0x1ffc1878426803f))) (q (q (w 0x11f415082a9015e 0x86424f803988ee 0x1e84017855307ce 0x1c2202cc7550e7a) (w 0x1e142f98059122e 0x7e390801f0f52 0xabc02cc0b500c5 0x1eb2040c0d10f9e)) (q (w 0x1dc248401f803e 0x3d600f872101cb 0x1514108813f0d19 0x84434640f981a2) (w 0x1e6406880f907da 0x1c8400f80f50f52 0x235c1c940f58f0a 0x1c84068812f02a2)))) (q (q (q (w 0x7e00f80f512be 0x34403d82950e11 0x1ee3d4801f0f32 0x4a43d4802f10f1) (w 0x3d63aa8785003e 0x8f41d486991549 0x1ec471834f00ee 0x7c09482a501ea)) (q (w 0x23c4dc87a90f0a 0x204a00fc7ad0e42 0x28ec176407b8fca 0xcc424580d1026e) (w 0x2ac2f840f5827a 0x1d9a07cc25b014a 0xbc00f8099031e 0x14f4106856c803f))) (q (q (w 0x29ac0c682890aae 0x2664b880d103b2 0x7bc105806d02e1 0xad408f41038a02) (w 0xeac03c41098916 0x1e609885dd11a2 0x1da200dc01b0195 0x161c00d8583031e)) (q (w 0x94a00dc02f003e 0x1b40328393025e 0x2d405c401f9092 0x1ddc0018044805f) (w 0xbc07840458036 0x2e61438192816b 0x4c4334805901a5 0x32606480628197))))) (q (q (q (q (w 0x3ac52e88150081 0x9c2078c0cf059a 0x71a085c26d0522 0x9ec403401b8036) (w 0x42a086c1c90fd2 0x16443c8410b8282 0x27e488809e821f 0x6c0228003030d)) (q (w 0x2940b38a368037 0xcd42f088c6808b 0xdda088c22f0a8a 0x269441b408b8116) (w 0x1f9c16a411b8f46 0x145c1d38988824f 0x4160938107020a 0x1f612d81f700f9))) (q (q (w 0x4164f581050e99 0x19ba083c2fb1631 0x4140b0412783c2 0x17f4134825b04e2) (w 0xe8c12541058c22 0x1d8c011871a826b 0x147c28d83950f4a 0x30606087128047)) (q (w 0x201a04fc09f0ffd 0x6cc1eb83df002e 0x9ca002c2c9000a 0x1da200bc6ab02ee) (w 0x3043bc405b80b6 0x151409380168183 0x19f42bc81b2802f 0x15dc12c412784de)))) (q (q (q (w 0x166c1ef8648826f 0x6cc03e804715d2 0x3f417041399252 0x2c6414e82611056) (w 0xaf414182fb0272 0x1d6207ec25b1066 0x1d7a09cc75b003a 0x1474261413f80d6)) (q (w 0x1ac3b441418a32 0x58603586f88287 0x18d20b1c8a50e45 0x1f9c48d8989045a) (w 0x20ac0f387f082cf 0x59e094816682d3 0x5ae15182b71455 0xa940b38b1f05c1))) (q (q (w 0xafc2b141678252 0xc442841718a66 0x974150826e8063 0x306060876a82ef) (w 0x20d20bcc05b0eb5 0x124a083c2bd020e 0x20d411a817508e6 0x1ac3a24181857a)) (q (w 0x6160f587708307 0x54e38781530e91 0x16a011c0230efd 0x5406080030b1a) (w 0x7341bd832280b7 0x1be309806f0c4e 0x51a0bec17d0e25 0x51e29b865b12d6))))))) (q (q (q (q (q (q (w 0xaac3bc80c50181 0x61e2e38256818b 0x285a0c5c0c50ee9 0xbec12d89eb01f2) (w 0xcc4379418f857a 0x26e40c541938e16 0xa140c786fc8333 0x23c3c3419b8efa)) (q (w 0x6643c1819b0e2a 0x64456741998316 0x6440c786fa8323 0x26e40cdc76f0182) (w 0xd3c11e8180833b 0xa1437e80fd0e92 0x1dfc0cd819913d6 0x37a07ec19d0efa))) (q (q (w 0x2a4c20880c30366 0x5a40bb82590aee 0x30e18a89eb015e 0x14403888d90d09) (w 0x394061874881bf 0xa1437e81a90eb6 0x1df43bd80fd0e2a 0x6640cd819d0efe)) (q (w 0x6742c5878681fb 0x32c38540fd81fa 0x60607e858d055a 0x10b40c081911135) (w 0xa94089419981fa 0xaf43c881eb02ba 0x44e07e858d13d6 0xab408981870e45)))) (q (q (q (w 0x1eac07e858d0332 0xd438641138b1a 0x66607e842d030f 0x156c15941138226) (w 0x7ac0ae8835154e 0x172c0c082bd0f22 0x15644f5859705ae 0x3f4156801b0b1a)) (q (w 0x98c18e80b882bb 0xab42c681310e46 0x664089815d01fa 0x16407740b98b22) (w 0x2e40c3405981d6 0x10b400880fd085a 0x64437d40b981fa 0x6fc19681008227))) (q (q (w 0x44c11e834f01aa 0x35c15380ec81ab 0x215c1b886788203 0x1bdc068844108e6) (w 0x44c06c802f0202 0x35626580b901aa 0x10b423d82650389 0x35606a84cb0172)) (q (w 0x35426588290171 0x1c410b815e81ab 0x44e2c687228203 0x6f40a682c30409) (w 0x96c01f89eb0202 0x132c05c847b12a2 0x5140ad81fa8203 0x1e443d58205077e))))) (q (q (q (q (w 0x40411b823b008e 0xfc4f586170d1e 0x11ec408895104b6 0x2d201fc4cb0172) (w 0x1d5c03b804782a2 0x354089812f007e 0x994385403f8b1a 0x2e42c6847b007e)) (q (w 0x354089403f8996 0x3562c68778816b 0xfe05a8081007e 0x1db2023c12f008d) (w 0x41c2c5805f026e 0xbec09c80b10502 0x191c15e816b037a 0x8ec3868249030a))) (q (q (w 0xfc26580b9092a 0x9a4159803080bf 0x27ac0f2847b0e3a 0x1ffa018c2bd0172) (w 0xfe404a845f00fa 0x4e43ba809107ce 0x20cc17d88c10062 0x61415e816b13ca)) (q (w 0x17c323870d0492 0x2e424a825b13d6 0x2272018c03f0996 0x1c083821b0406) (w 0x7d4048814d0502 0x6f40ba8759041e 0x191c15e816b1066 0xc403b823d030a)))) (q (q (q (w 0x96c01f84cb0172 0xc60f6801c800f 0x132c05c803f000e 0x1c047870c800f) (w 0x118401c405f807e 0x1f44f580890432 0x8409c877507ce 0x17c3868249030a)) (q (w 0x132c05c8495000e 0xad41b14021807e 0x5d442588510536 0x88c0af81c3029a) (w 0x40453980ac8073 0x8f401c817b08f6 0x1c26580b900ee 0x17e01f802106ba))) (q (q (w 0x7fc0a680750159 0x96c057846104e2 0x1dc11e803902f6 0xd7400384cb0172) (w 0xfc02f87590042 0x84072801c8043 0xfc26580b9000e 0x1c0c881c4800f)) (q (w 0x3444b88012800f 0xfc01880068027 0x9fa003c4cb0172 0x112010c25b0da2) (w 0x27ac1528a1701fe 0xc6391825b120a 0xe606980c900b1 0x1a3a01fc02f01d9)))))) (q (q (q (q (q (w 0x210c1198045825a 0x17e2c687ab0246 0x11ec15581310041 0x1d5c51182bd11aa) (w 0x1c00881c50e46 0x11ec26240218b1a 0x98c18e805880eb 0x1d5c09780750556)) (q (w 0x1c0108011038a 0x293415540218b1a 0x288c4f28031017a 0x71408781850e46) (w 0x1dc00880470b1a 0xfa010c0070042 0x76403380090166 0xc606582aa8013))) (q (q (w 0x1c008802109a2 0x9341458802807f 0x17341e981d90596 0x125423d84a300be) (w 0x164400380110b2e 0x1d5c01c8123021e 0x6c2c68723007e 0xc601080310042)) (q (w 0x13443ab80770011 0xaac23d84c70f56 0x8400880310472 0x2606a80070b1a) (w 0xaf423d8157105d 0x2f437680ea8043 0x54098825b13ca 0x440e286470042)))) (q (q (q (w 0x8600480070e1a 0x11ec047810d0ec9 0x4400181c502f2 0x1c01082d70e1a) (w 0x2adc02740218012 0x246c15283b50946 0x131c4aa84d10252 0x4401089eb08f6)) (q (w 0x243238185000e 0xb841148b1e8063 0x18d4152812505ce 0xda405683e107b2) (w 0x6144f5805100e2 0xc3a2833b0716 0x2432380070022 0x18fc0ac8ac48073))) (q (q (w 0x136447385510076 0x15f42bf825f1516 0xa0419d86b5142e 0x4c401c80e70146) (w 0x8413b8745019e 0xc0c280070022 0x1c3401880150c8e 0x1dc0db40398012)) (q (w 0xc400a80390077 0x5601080090e1a 0x11ec26384d10015 0x1c34008800302f2) (w 0x24010801505ae 0x240b2800b800e 0x2c0eb87588023 0x5c24140158012))))) (q (q (q (q (w 0xdf405783bb13c6 0x27ac00280cf02da 0x151452387710eb2 0x440e280c50eea) (w 0x24005876f002a 0xec1244005800e 0x2c00a876b000a 0x1600881c50012)) (q (w 0x86426e872f0209 0x1dd42a283e7015e 0x3043b88759011e 0x96c0d3870d0c8e) (w 0x143a380070ede 0x20a008c0090016 0x222c0b4847d0af6 0x151426e80af0112))) (q (q (w 0x1d644f5808f0eea 0x191c003876f0ee2 0x2c00280c10e1a 0x46008835d0012) (w 0x85c2b083ed0159 0x2a42a282f50436 0xb34097818d0eea 0x3043b787eb016e)) (q (w 0x440e2870d0c8e 0x240058005000e 0x10b40c78112800b 0x63a004c16f000a) (w 0x46002800b885a 0x2400881d70df1 0x9418d80e2802b 0x11f421385770382)))) (q (q (q (w 0x224230885d02d2 0x1c6c21689eb015e 0x5438886f3000a 0x8cc3fe40158012) (w 0x12ac33c867107a6 0x122c07082e304ce 0x10b407e85dd0262 0x1e2010c0050dfa)) (q (w 0xad414b86711156 0x344098848b023e 0x4438586fd0042 0x10b400a80fd000e) (w 0x12140ee4011800a 0x177409880d101c2 0x115c45087f88043 0x8408f82b50122))) (q (q (w 0x177406881310916 0x1c4437987150e46 0x5400480070022 0x12004c005085a) (w 0x20400e401181ca 0x2400ac0050022 0x7a411182fe8043 0xb5c3c387ab027a)) (q (w 0xe604080048063 0x1f34024889900c5 0x177415780d10916 0x4bc00280070f0e) (w 0xc5c0ea87b88077 0x37c2a280c30126 0x124446b87830726 0xcc43bf80d1011e)))))))) (q (q (q (q (q (q (q (w 0xaa4138803b02a6 0x18410c80af0542 0x27ac097803902f2 0x10b407e825b05ae) (w 0x240108011000a 0x840c986fc8023 0x1400482d70022 0x4c1fe80988013)) (q (w 0x460028009000e 0x1c3af82950ec9 0x1400480bb01ae 0x8448088848043) (w 0x1dc46181230022 0xb82008c0050012 0x1f5c15280218fca 0x1dc46181230022))) (q (q (w 0x46002800901ae 0x16413e81151375 0x2406b8007003a 0x1c4db401d800a) (w 0xe6002800901ae 0x35c46181230041 0x270a010c0050012 0x1c5415280211492)) (q (w 0x1400480d7000e 0x8201dc011003a 0xec01c87d7054a 0x74002800901ae) (w 0x5600a80118022 0x230c17580270061 0x1400380e504fa 0x3940a480110012)))) (q (q (q (w 0x10b400a80fd052a 0x1400480d7000e 0xf412240058022 0x144f582a5065e) (w 0x9cc0aa8096800f 0x16440a080071056 0x1e05180050836 0x2637c81b50e21)) (q (w 0x4637c88290e21 0x1c6c37980250239 0x2474252842708fa 0x14c230888503ae) (w 0xd742ac80070022 0x3b405180ef0246 0x1f0c0894015800a 0x1e00280ed000e))) (q (q (w 0x1c7c1f180250c85 0x109c23e871b0de6 0x22140eb891d094a 0x1c008805308c2) (w 0x3bc091835d002a 0x34400280ed0146 0xa940958678800f 0x5608980051052)) (q (w 0x15fc2bd892d00fd 0x14c38c871b0de6 0x2bc0eb888b08c2 0x10b44f580150012) (w 0x257c039835d000a 0x1c03680650726 0x3443ee877c800f 0x1c37e871503e6))))) (q (q (q (q (w 0x8940b34007800a 0x2c37b80098252 0x1421689eb0066 0x42005c0070226) (w 0x1e003800b00d6 0x10b437e818f0e29 0x4ac3474007800e 0xbc2c6893b054a)) (q (w 0x132005c00512fa 0x110c4dd8221022a 0x15437680d71386 0x35c4fe844304aa) (w 0x2e00589bb08e6 0x86c11788190f19 0x13840d581ad02aa 0x45c146817509be))) (q (q (w 0x1406d863d0142 0x1a3a008c0d7032a 0x1440088019058a 0xa94095804501d2) (w 0x28ec2c685910b9a 0x165c0058913005e 0x26ec00d800504ee 0x44c00380d70886)) (q (w 0x1416d86808017 0x35c500812903ae 0x1d94081875c8023 0x143af80c7104e) (w 0x110c239833303ae 0x4405180d71376 0x181400580070026 0x19043914011800e)))) (q (q (q (w 0x14008871100a6 0x27ac00440118016 0x1ac0c18711000a 0x9dc1ca800b0022) (w 0x332004c42d000e 0x2e13b842d0b1a 0x1450088a70d09 0x20943c3401181ae)) (q (w 0x1c00880a3104e 0x460048715000a 0x56002821d1099 0x15c19c88bf06d1) (w 0x117400a867d0ffe 0xa042f4830f0af2 0x2bc0a589f51076 0x27ac152800b0eb6))) (q (q (w 0x10b40038277072a 0x443a48715000a 0x229c00240078012 0x1e4dc80068013) (w 0x2e2a281470009 0x143cd84af0f21 0x662c8858d0023 0x44009c1030025)) (q (w 0x23c0034011800a 0x222c13c804a803b 0x5fc257875d015e 0x12010c00513d6) (w 0x7400840138026 0x1402981968023 0x4c00886ff0e16 0x1df4257877a8023)))))) (q (q (q (q (q (w 0x1400980110dfa 0x4642d682748023 0x11f423b80910c2a 0x224230816902ee) (w 0x142a989eb015e 0x1df400c875f0f26 0x1c0bd842d0016 0x3dc037401386ba)) (q (w 0x109c2bb857b0002 0x222c03f801702ee 0x27ac25c809d015e 0x151438182d7085a) (w 0x1be41ae800702f6 0x1bfa000c0050b1a 0x163437c800100a6 0x1c0437e80050e16))) (q (q (w 0x3443ee80110026 0x1e6c00581928003 0x1774109834f02f6 0xd7416b80010662) (w 0x8440784001800e 0x34409789710002 0x42457f4001800e 0x140a1879b0f0e)) (q (w 0x1c09780d10002 0x10b42c580208017 0x2c19884af104a 0x4600380050032) (w 0xcc4008813f0ef9 0x400380190016 0x68c30a82508017 0x8140b48177034a)))) (q (q (q (w 0x214417d88c101f2 0x142a989eb07f2 0x163400081608023 0xb5c0c9870b0dfa) (w 0x2e003800b0027 0x1d5c3c888750079 0x1444a8858d0b22 0x110c07484730666)) (q (w 0x27ac068812f0882 0x14000800705ae 0x5e00580d9005e 0x5c4dc858d0f0d) (w 0x162c01e875c802f 0xb5c3b0800513d6 0x5c000806b000e 0x74c09a85328033))) (q (q (w 0x91c490872f0c5e 0xb0423e84770b5a 0x641f38011107e 0x132c21689eb0ed2) (w 0x142a981830016 0x400b806b0ec2 0x4619888248017 0x443c185bd0361)) (q (w 0x1c16b833102a6 0x4600580050002 0x1e1c3d585c701e9 0x5c00581790022) (w 0x1e1a008c00705ae 0x209200cc00b1372 0x6419881530186 0x10b40bc80230022))))) (q (q (q (q (w 0x5c000800705ae 0x4c00340018016 0x245c00340018002 0xa9401540018002) (w 0x58c0028007857a 0x2e00081c50836 0x11ec408852b0215 0x40c289eb0fbe)) (q (w 0x46002855304b6 0x40e2800101aa 0x6140b9810e8027 0x416b80c100b6) (w 0x7140058013000a 0x162c386400b8002 0x14c02140138002 0x1c3400287590026))) (q (q (w 0x226c008800b0002 0x46000800b0556 0x5f2009c0010315 0x2c44d8011031e) (w 0x1c0bc40178002 0x5c0018495000a 0x4005889b0022 0x406a8758800f)) (q (w 0xaac02980f28017 0x14000800b0ef2 0x121c1cc85068023 0x12541ae82e302e2) (w 0x27a00bc001015a 0x20ec15d83a108ba 0x23400b82490296 0x2c7c06785550c8a)))) (q (q (q (w 0x5409380ad056a 0x97441385e915de 0x27d405782a50012 0x12540be8013045e) (w 0x1de4005841b0022 0x1dc4003800513d6 0x2bdc3c8400b8002 0x4600288ff0d1e)) (q (w 0x34c521806d0725 0x97437a401384a6 0x93c41b837b0afa 0x210c087821d02aa) (w 0x27ac14f82a50252 0x2c2c680050006 0x1c8c00f87568033 0xaac00c858d000e))) (q (q (w 0xc9404d40198002 0x29412e85e3106e 0xba43ff86250156 0xb4c10e83830c72) (w 0x1e9442187e7044a 0x27ac14f82a50252 0xaac2c680050006 0x44c00c800b0002)) (q (w 0xaac23d800a803b 0x1ec07d401f8002 0x16443c880cf005a 0x163400287ab003e) (w 0x4200fc007003a 0x642c680118b22 0xdfa00cc01f0ab2 0xb3406780bf03a2))))))) (q (q (q (q (q (w 0x1c00d85970b92 0x163400f80190ab2 0x1cc2264019803a 0x209c34780a30276) (w 0x1c8c08787570012 0x1c014858d000a 0x294190401d8032 0x19cc0fc81af006e)) (q (w 0xa94117887d104e 0x140aa800b0006 0x1c8c09e8012803f 0x1c0878757003e) (w 0x4e00e80190b1a 0xfc4028811b0c19 0x15fc12e80e9043e 0x209c41b80a3014a))) (q (q (w 0x16443c881550ee6 0xa94347813b019e 0x1c13b89eb0012 0x4c00c858d000a) (w 0x7600081850016 0x10405182b50c0d 0x4f4129800701d6 0x1e4200fc019000e)) (q (w 0x2f43df8591106e 0x29c239829b003e 0x1c8c0f4813d0342 0x1400387ab003a) (w 0x7e00580190b1a 0x34c12980690021 0x1c00e8723027a 0x156400980190b1a)))) (q (q (q (w 0x7ec2504011803e 0x4a400a8225076a 0x25543b089eb054a 0x1400082ab08f6) (w 0x4e00580030022 0x2b409880730115 0x9ac28084030012 0x443b285bb0002)) (q (w 0x18fa00cc00b0006 0x105c50b89450156 0x89c470857f0af6 0x441ae800704ee) (w 0x72a00ec00b0006 0x21429880dd00a2 0x7423984810f16 0xe2c0678009015a))) (q (q (w 0x6401a805d0676 0x1c00089eb0972 0x443b287690ec2 0x4c24a800b0006) (w 0x2b405185728033 0x41358009104e 0xc0088005000e 0x102453e401d8016)) (q (w 0x144c0568a8d1292 0xd7401a87b300ba 0x643ae8155003a 0x1d9400984950b76) (w 0x1da400280010b2e 0x6c00580030022 0x184c32280168033 0x1554051800d0bd2))))) (q (q (q (w 0xad415c80cf1402 0xa94056801515de 0x1c000826b0012 0xc00887690ec2) (w 0x1400c822f0016 0x8aa004c4b90026 0x239432981110afa 0x2401a83bf00ba)) (q (w 0x1400089eb0972 0x2c00180110ed2 0x4c24a80190ab2 0x6cc2bc8ad48013) (w 0x21c07481890146 0x140038277019e 0x1d7424a85590ec2 0xa8c008800b0006))) (q (q (w 0x4cc0fc826b029e 0x5540d7803700a2 0x243ae887d045e 0x1da409880050032) (w 0x4c00580030022 0xd4090805c800b 0x1254004875d000a 0x43b480190026)) (q (w 0xe00580030022 0x1c00183570c8d 0x780010022 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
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
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2549785 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1141 21),Z2052,Z3496⟩,⟨(R u79 Z334 79),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u63 Z2399 63),Z3907⟩,⟨(R u14 Z683 14),(R u37 (R u1 Z1666 1) 37),Z2685,Z4058⟩,⟨Z946,(R u37 Z1885 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4136⟩⟩,⟨⟨(R u1 Z39 1),Z1190,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3613⟩,⟨(R (R Z455 u89 89) u105 105),(R u14 Z1506 14),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3995⟩,⟨(R u79 Z776 79),Z1734,(R u101 (R u85 Z2736 85) 101),Z4076⟩,⟨Z989,(R u37 Z1910 37),Z3200,Z4156⟩⟩,⟨⟨(R u65 Z116 65),Z1218,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3689⟩,⟨Z532,(R u63 Z1566 63),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4021⟩,⟨(R u21 (R u1 Z836 1) 21),Z1782,Z2804,(R Z4099 u62 62)⟩,⟨(R Z1039 u92 92),(R u37 Z1974 37),Z3307,(R Z1039 u92 92)⟩⟩,⟨⟨Z174,(R u57 Z1248 57),(R u14 Z2342 14),Z3817⟩,⟨(R u79 Z557 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2639,Z4039⟩,⟨Z906,Z1822,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4118⟩,⟨(R u21 Z1078 21),Z2024,Z3326,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1154 u151 151),Z2057,Z3505⟩,⟨Z370,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2413,Z3913⟩,⟨(R u14 Z690 14),(R u101 (R u65 Z1692 65) 101),Z2690,Z4062⟩,⟨Z959,(R u101 Z1891 101),(R u122 (R u121 Z2976 121) 122),Z4142⟩⟩,⟨⟨(R u65 Z63 65),Z1196,Z2161,Z3641⟩,⟨Z469,(R u14 Z1517 14),(R Z2482 u108 108),Z4002⟩,⟨(R u14 Z793 14),Z1750,Z2766,Z4081⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1932 101),(R u63 Z3226 63),Z4162⟩⟩,⟨⟨(R u65 Z127 65),Z1223,(R u37 Z2278 37),Z3703⟩,⟨(R u76 Z541 76),(R u79 Z1582 79),(R Z2590 u113 113),Z4025⟩,⟨(R u85 (R u65 Z862 65) 85),Z1791,Z2813,Z4105⟩,⟨(R u21 Z1052 21),(R u101 Z1988 101),(R Z3311 u127 127),(R u21 Z1052 21)⟩⟩,⟨⟨(R u76 Z178 76),Z1296,Z2358,Z3824⟩,⟨(R (R u76 Z613 76) u108 108),Z1634,(R (R Z2644 u113 113) u123 123),Z4043⟩,⟨Z922,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2906,(R Z4122 u62 62)⟩,⟨(R u21 Z1082 21),Z2029,Z3359,(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1167 85),(R u57 Z2070 57),Z3521⟩,⟨Z405,(R u21 Z1452 21),(R u79 Z2426 79),Z3982⟩,⟨(R (R u14 Z697 14) u142 142),Z1724,Z2695,Z4068⟩,⟨Z971,(R u101 Z1896 101),(R u122 (R u121 Z2980 121) 122),(R Z4146 u62 62)⟩⟩,⟨⟨(R u65 Z70 65),Z1201,Z2188,Z3649⟩,⟨Z479,Z1539,(R Z2486 u108 108),Z4010⟩,⟨(R u79 (R u76 Z810 76) 79),Z1763,(R Z2777 u62 62),Z4086⟩,⟨Z1016,(R u101 Z1936 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z1016⟩⟩,⟨⟨Z141,Z1227,(R u101 Z2311 101),Z3765⟩,⟨(R u79 (R u76 Z545 76) 79),(R u79 Z1591 79),Z2610,Z4029⟩,⟨Z896,Z1800,(R u63 Z2824 63),Z4109⟩,⟨(R u85 Z1062 85),(R u101 Z1998 101),(R Z3315 u127 127),(R u85 Z1062 85)⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2380 u78 78),Z3868⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z1646,Z2677,(R Z4048 u62 62)⟩,⟨Z930,(R Z1866 u108 108),Z2910,Z4127⟩,⟨(R u85 Z1106 85),Z2034,Z3427,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1180,Z2086,Z3546⟩,⟨(R u1 Z421 1),(R u85 Z1487 85),Z2439,Z3988⟩,⟨(R u79 Z771 79),Z1728,(R u37 (R u21 Z2710 21) 37),Z4072⟩,⟨Z983,Z1905,(R (R (R Z3103 u92 92) u108 108) u123 123),Z4151⟩⟩,⟨⟨(R u1 Z92 1),Z1206,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3665⟩,⟨(R u76 Z500 76),(R u63 Z1557 63),Z2541,Z4017⟩,⟨(R u76 Z820 76),Z1772,Z2792,Z4095⟩,⟨Z1034,(R u37 Z1961 37),Z3303,Z1034⟩⟩,⟨⟨Z157,Z1231,Z2330,Z3810⟩,⟨(R u79 Z550 79),Z1608,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4035⟩,⟨Z900,Z1814,Z2859,Z4114⟩,⟨(R u85 Z1073 85),Z2018,Z3321,(R u85 Z1073 85)⟩⟩,⟨⟨Z190,Z1355,Z2387,Z3902⟩,⟨(R u79 Z657 79),(R Z1655 u92 92),Z2681,Z4054⟩,⟨Z942,(R Z1870 u108 108),(R u57 Z2925 57),(R Z4131 u62 62)⟩,⟨(R u21 Z1130 21),Z2046,Z3449,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1142 21),Z2054,Z3498⟩,⟨(R u79 Z335 79),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2404 u15 15),Z3908⟩,⟨(R u14 Z684 14),(R u37 (R u1 Z1672 1) 37),Z2686,Z4059⟩,⟨Z954,(R u37 (R Z1888 u5 5) 37),(R u122 (R u121 Z2973 121) 122),Z4137⟩⟩,⟨⟨(R u1 Z43 1),Z1191,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3632⟩,⟨Z459,Z1511,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3996⟩,⟨Z777,Z1735,(R u101 (R u85 Z2742 85) 101),(R Z4077 u62 62)⟩,⟨Z990,(R u37 Z1911 37),(R u122 Z3203 122),Z4157⟩⟩,⟨⟨(R u65 Z117 65),Z1219,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3690⟩,⟨(R (R Z533 u12 12) u15 15),(R u63 Z1571 63),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4022⟩,⟨(R u21 (R u1 Z842 1) 21),Z1785,Z2806,(R Z4100 u62 62)⟩,⟨(R Z1040 u92 92),(R Z1983 u167 167),Z3308,(R Z1040 u92 92)⟩⟩,⟨⟨(R u76 Z175 76),(R u57 Z1251 57),(R u14 Z2344 14),Z3820⟩,⟨Z558,(R (R Z1630 u64 64) u160 160),(R (R Z2641 u113 113) u123 123),Z4040⟩,⟨Z908,Z1831,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4119⟩,⟨(R u21 Z1079 21),Z2025,Z3327,(R u21 Z1079 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1156 85),Z2058,Z3506⟩,⟨Z386,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u79 Z2415 79),Z3914⟩,⟨(R (R u14 Z692 14) u142 142),(R u101 (R u65 Z1698 65) 101),Z2691,(R Z4063 u62 62)⟩,⟨Z962,(R u101 Z1892 101),(R u122 (R u121 Z2977 121) 122),Z4143⟩⟩,⟨⟨(R u65 Z64 65),Z1197,(R (R Z2165 u105 105) u108 108),Z3642⟩,⟨(R u14 Z476 14),Z1527,(R Z2483 u108 108),Z4004⟩,⟨Z797,Z1751,Z2769,Z4082⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1933 101),(R u63 Z3227 63),(R Z4163 u62 62)⟩⟩,⟨⟨(R u65 Z128 65),Z1224,(R u37 Z2284 37),Z3752⟩,⟨(R u76 Z542 76),Z1584,Z2594,Z4026⟩,⟨(R u85 (R u65 Z868 65) 85),Z1796,(R u63 Z2814 63),Z4106⟩,⟨(R u21 Z1057 21),(R u101 Z1995 101),(R Z3312 u127 127),(R u21 Z1057 21)⟩⟩,⟨⟨(R u76 Z181 76),Z1305,Z2366,Z3825⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z1635,(R (R Z2646 u113 113) u123 123),Z4044⟩,⟨Z923,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2907,Z4124⟩,⟨(R u21 Z1083 21),Z2030,Z3422,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1168 85),(R u57 Z2074 57),Z3524⟩,⟨Z406,(R u21 Z1455 21),(R Z2429 u127 127),Z3983⟩,⟨(R u79 Z754 79),Z1725,Z2697,Z4069⟩,⟨Z972,(R u101 Z1898 101),(R u122 (R u121 Z2981 121) 122),Z4148⟩⟩,⟨⟨Z88,Z1202,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3651⟩,⟨(R u76 Z488 76),Z1541,(R Z2487 u108 108),Z4012⟩,⟨(R u79 Z811 79),Z1765,(R Z2778 u62 62),Z4088⟩,⟨Z1021,Z1958,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z1021⟩⟩,⟨⟨Z147,Z1228,(R u101 Z2317 101),Z3769⟩,⟨(R u76 Z546 76),(R u79 Z1596 79),Z2613,Z4030⟩,⟨Z897,Z1808,Z2829,Z4110⟩,⟨(R u85 Z1064 85),Z2011,Z3317,(R u85 Z1064 85)⟩⟩,⟨⟨(R u76 Z185 76),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2382,Z3899⟩,⟨Z618,Z1652,Z2678,Z4050⟩,⟨Z934,Z1867,Z2911,Z4128⟩,⟨(R u85 Z1109 85),Z2035,Z3428,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨Z35,Z1182,Z2117,Z3557⟩,⟨(R Z429 u137 137),Z1500,Z2444,Z3991⟩,⟨(R u79 Z772 79),Z1729,(R u37 (R u21 Z2716 21) 37),Z4073⟩,⟨Z984,(R u37 Z1906 37),(R u63 (R u57 Z3117 57) 63),(R Z4152 u62 62)⟩⟩,⟨⟨(R u1 Z102 1),Z1213,Z2214,Z3666⟩,⟨(R Z510 u78 78),Z1558,Z2548,Z4018⟩,⟨(R u76 Z821 76),Z1773,Z2793,Z4096⟩,⟨(R Z1036 u92 92),(R u37 Z1969 37),Z3304,(R Z1036 u92 92)⟩⟩,⟨⟨Z160,(R u57 Z1239 57),(R u14 Z2333 14),Z3811⟩,⟨(R u79 Z551 79),Z1609,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4036⟩,⟨Z901,Z1817,Z2862,Z4115⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2019,Z3322,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z247,Z1358,(R u63 Z2388 63),Z3903⟩,⟨(R (R Z669 u69 69) u78 78),Z1656,Z2682,Z4055⟩,⟨Z943,(R u37 Z1873 37),(R u57 Z2926 57),Z4133⟩,⟨(R u21 Z1131 21),Z2048,Z3488,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1143 21),Z2055,Z3500⟩,⟨(R u79 Z344 79),(R (R Z1388 u89 89) u92 92),Z2409,Z3909⟩,⟨(R u14 Z685 14),(R u37 (R u1 Z1677 1) 37),Z2687,Z4060⟩,⟨Z956,(R u101 Z1889 101),(R u122 (R u121 Z2974 121) 122),Z4138⟩⟩,⟨⟨(R u1 Z44 1),Z1193,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3635⟩,⟨(R u14 Z465 14),(R u14 Z1512 14),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3998⟩,⟨(R u14 Z791 14),Z1737,Z2753,Z4079⟩,⟨Z992,(R u37 Z1913 37),(R Z3208 u125 125),(R Z4158 u62 62)⟩⟩,⟨⟨(R u65 Z118 65),Z1221,(R (R Z2222 u105 105) u123 123),Z3694⟩,⟨(R (R Z534 u12 12) u15 15),(R Z1574 u15 15),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4023⟩,⟨(R u21 (R u1 Z847 1) 21),Z1787,(R u63 Z2811 63),Z4103⟩,⟨(R Z1041 u92 92),(R u101 Z1985 101),Z3309,(R Z1041 u92 92)⟩⟩,⟨⟨(R u76 Z176 76),Z1256,(R u14 Z2347 14),Z3821⟩,⟨(R u76 Z593 76),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2642 u113 113) u123 123),Z4041⟩,⟨Z920,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2894,Z4120⟩,⟨(R u21 Z1080 21),Z2026,Z3328,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1159 85),Z2060,Z3517⟩,⟨Z400,(R (R Z1393 u89 89) u123 123),(R u79 Z2417 79),Z3915⟩,⟨(R (R u14 Z693 14) u142 142),Z1712,Z2692,Z4066⟩,⟨Z967,(R u101 Z1894 101),(R u122 (R u121 Z2978 121) 122),Z4144⟩⟩,⟨⟨(R u65 Z65 65),Z1199,Z2170,Z3644⟩,⟨(R u14 Z477 14),Z1530,(R Z2484 u108 108),Z4007⟩,⟨(R u79 (R u76 Z808 76) 79),Z1753,(R Z2774 u62 62),Z4083⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1934 101),(R u63 Z3231 63),(R Z4165 u62 62)⟩⟩,⟨⟨(R u65 Z129 65),Z1225,(R u37 Z2287 37),Z3756⟩,⟨(R u79 (R u76 Z543 76) 79),(R u79 Z1585 79),Z2606,Z4027⟩,⟨Z883,Z1797,(R u63 Z2815 63),Z4107⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1996 101),(R Z3313 u127 127),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u76 Z182 76),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2367,Z3854⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z1640,Z2674,Z4045⟩,⟨Z924,Z1854,Z2908,Z4125⟩,⟨(R u21 Z1085 21),Z2031,Z3424,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1169 85),(R u57 Z2076 57),Z3525⟩,⟨(R u1 Z408 1),(R u21 Z1462 21),Z2435,Z3984⟩,⟨(R u79 Z760 79),Z1726,Z2699,Z4070⟩,⟨Z980,(R u101 Z1901 101),(R u122 (R u121 Z2982 121) 122),Z4149⟩⟩,⟨⟨(R u1 Z90 1),Z1203,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3661⟩,⟨(R u76 Z489 76),Z1553,(R u57 Z2490 57),(R Z4013 u62 62)⟩,⟨(R u79 Z812 79),Z1770,Z2790,Z4092⟩,⟨Z1022,(R u37 Z1959 37),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z1022⟩⟩,⟨⟨Z148,Z1229,(R (R Z2325 u105 105) u125 125),Z3773⟩,⟨(R u76 Z547 76),(R Z1601 u127 127),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z4032 u62 62)⟩,⟨Z898,Z1811,(R Z2856 u127 127),Z4111⟩,⟨(R u85 Z1065 85),Z2016,Z3318,(R u85 Z1065 85)⟩⟩,⟨⟨Z186,(R (R Z1335 u89 89) u92 92),Z2383,Z3900⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1653 u92 92),Z2679,Z4052⟩,⟨Z936,(R Z1868 u108 108),(R u57 Z2923 57),Z4129⟩,⟨(R u85 Z1111 85),Z2042,Z3430,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1187,Z2124,Z3559⟩,⟨(R u65 Z434 65),Z1501,Z2450,Z3992⟩,⟨(R u79 Z773 79),Z1730,(R u37 (R u21 Z2719 21) 37),Z4074⟩,⟨Z985,(R u37 Z1907 37),(R u63 (R u57 Z3118 57) 63),Z4154⟩⟩,⟨⟨(R u1 Z103 1),Z1216,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3668⟩,⟨Z512,(R u63 Z1560 63),Z2551,Z4019⟩,⟨(R u76 Z822 76),Z1774,Z2795,Z4097⟩,⟨(R Z1037 u92 92),(R u37 Z1970 37),Z3305,(R Z1037 u92 92)⟩⟩,⟨⟨(R Z163 u12 12),(R u57 Z1242 57),(R u14 Z2336 14),Z3813⟩,⟨Z554,Z1614,Z2626,Z4037⟩,⟨Z903,Z1818,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4116⟩,⟨Z1076,Z2022,Z3323,Z1076⟩⟩,⟨⟨Z289,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u63 Z2390 63),Z3905⟩,⟨(R u14 Z672 14),(R Z1657 u92 92),Z2683,Z4056⟩,⟨Z944,(R u37 Z1879 37),(R u57 Z2927 57),Z4134⟩,⟨(R u21 Z1133 21),Z2049,Z3491,(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1144 21),Z2056,Z3501⟩,⟨(R Z349 u69 69),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u79 Z2412 79),Z3911⟩,⟨(R u14 Z687 14),(R u37 (R u1 Z1678 1) 37),Z2689,Z4061⟩,⟨Z957,(R u101 Z1890 101),(R u122 (R u121 Z2975 121) 122),(R Z4139 u62 62)⟩⟩,⟨⟨(R u1 Z45 1),Z1195,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3639⟩,⟨(R u14 Z466 14),(R u14 Z1514 14),Z2463,Z4000⟩,⟨(R u14 Z792 14),Z1749,Z2765,Z4080⟩,⟨Z1001,(R Z1931 u166 166),(R u63 Z3225 63),(R Z4159 u62 62)⟩⟩,⟨⟨(R u65 Z126 65),Z1222,Z2276,Z3696⟩,⟨(R u79 (R u76 Z539 76) 79),Z1580,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4024⟩,⟨(R u21 (R u1 Z849 1) 21),Z1788,Z2812,Z4104⟩,⟨(R u21 Z1044 21),(R u101 Z1986 101),Z3310,(R u21 Z1044 21)⟩⟩,⟨⟨Z177,Z1288,Z2356,Z3823⟩,⟨(R (R u76 Z612 76) u92 92),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2643 u113 113),Z4042⟩,⟨Z921,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2903,Z4121⟩,⟨(R u21 Z1081 21),Z2028,Z3351,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1166 85),(R u57 Z2067 57),Z3519⟩,⟨Z404,(R u21 Z1449 21),(R u79 Z2421 79),(R Z3916 u62 62)⟩,⟨(R (R u14 Z695 14) u142 142),Z1723,Z2693,Z4067⟩,⟨Z970,(R u101 Z1895 101),(R u122 (R u121 Z2979 121) 122),Z4145⟩⟩,⟨⟨(R u65 Z69 65),Z1200,Z2183,Z3645⟩,⟨(R u14 Z478 14),Z1537,Z2485,Z4008⟩,⟨(R u79 (R u76 Z809 76) 79),Z1754,(R Z2775 u62 62),Z4084⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1935 101),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z130 65),Z1226,(R u101 Z2304 101),Z3757⟩,⟨(R u79 (R u76 Z544 76) 79),(R u79 Z1587 79),Z2607,Z4028⟩,⟨Z894,Z1799,(R u63 Z2823 63),Z4108⟩,⟨(R u85 Z1060 85),(R u101 Z1997 101),(R Z3314 u127 127),(R u85 Z1060 85)⟩⟩,⟨⟨Z183,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2369,Z3866⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z1641,Z2676,Z4046⟩,⟨Z925,(R Z1865 u108 108),Z2909,Z4126⟩,⟨(R u85 Z1103 85),Z2033,Z3425,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1170 85),(R u57 Z2080 57),Z3545⟩,⟨(R u1 Z420 1),(R Z1470 u157 157),Z2437,Z3986⟩,⟨(R u79 Z766 79),Z1727,Z2700,Z4071⟩,⟨Z982,(R u101 (R Z1904 u69 69) 101),Z3052,Z4150⟩⟩,⟨⟨(R u1 Z91 1),Z1205,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3663⟩,⟨(R u76 Z499 76),Z1554,Z2511,(R Z4014 u62 62)⟩,⟨(R u79 Z813 79),Z1771,Z2791,Z4094⟩,⟨Z1028,(R u37 Z1960 37),Z3302,Z1028⟩⟩,⟨⟨Z151,Z1230,Z2329,Z3774⟩,⟨(R u76 Z548 76),Z1606,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4034⟩,⟨Z899,Z1813,(R Z2858 u127 127),(R Z4112 u62 62)⟩,⟨(R u85 Z1068 85),Z2017,Z3319,(R u85 Z1068 85)⟩⟩,⟨⟨(R u76 Z187 76),Z1341,(R u63 Z2385 63),Z3901⟩,⟨(R u79 Z656 79),(R Z1654 u92 92),Z2680,Z4053⟩,⟨Z941,(R Z1869 u108 108),(R u57 Z2924 57),Z4130⟩,⟨Z1129,Z2045,Z3446,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1189,Z2135,Z3608⟩,⟨(R u65 Z437 65),(R u14 Z1503 14),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3994⟩,⟨(R u79 Z775 79),Z1732,(R u37 (R u21 Z2720 21) 37),Z4075⟩,⟨Z988,(R u37 Z1908 37),(R u122 Z3197 122),Z4155⟩⟩,⟨⟨(R u1 Z104 1),Z1217,(R (R Z2218 u105 105) u108 108),Z3670⟩,⟨Z528,(R u63 Z1562 63),Z2560,Z4020⟩,⟨Z823,Z1775,Z2796,Z4098⟩,⟨Z1038,(R u37 Z1971 37),Z3306,Z1038⟩⟩,⟨⟨(R u76 Z172 76),(R u57 Z1245 57),Z2340,Z3816⟩,⟨(R u79 Z555 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2630,Z4038⟩,⟨Z904,Z1819,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4117⟩,⟨(R u21 Z1077 21),Z2023,Z3325,(R u21 Z1077 21)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u63 Z2394 63),Z3906⟩,⟨(R u14 Z681 14),(R Z1658 u92 92),Z2684,Z4057⟩,⟨Z945,(R u37 Z1880 37),(R u57 Z2928 57),Z4135⟩,⟨(R u21 Z1140 21),Z2051,Z3495,(R u21 Z1140 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
