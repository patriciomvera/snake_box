import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2493626 : Store4 := (node (node (node (node (node (lf 57349) (lf 132506252353737) (lf 1753174) (lf 57349)) (node (lf 152833727062022) (lf 123710025162959) (lf 152833727062022) (lf 152833727062022)) (node (lf 1450127) (lf 1957999) (lf 1450127) (lf 1450127)) (node (lf 1035945575462789254) (lf 3318163) (lf 1035945575462789254) (lf 1035945575462789254))) (node (node (lf 2617434119) (lf 117112082825364) (lf 123159530176596) (lf 2617434119)) (node (lf 101715094446217) (lf 1153045214564909264) (lf 101715094446217) (lf 101715094446217)) (node (lf 132503030800529) (lf 1974385) (lf 132503030800529) (lf 132503030800529)) (node (lf 745551) (lf 3178821) (lf 745551) (lf 745551))) (node (node (lf 40134926082057) (lf 119311441764553) (lf 139654083887216) (lf 40134926082057)) (node (lf 6509830169) (lf 61029808136231) (lf 6509830169) (lf 6509830169)) (node (lf 55530505183301) (lf 1859795) (lf 55530505183301) (lf 55530505183301)) (node (lf 6376005711) (lf 3277149) (lf 6376005711) (lf 6376005711))) (node (node (lf 1187857) (lf 1126021967331868826) (lf 1187857) (lf 1187857)) (node (lf 161635054706694) (lf 132506789388489) (lf 161635054706694) (lf 161635054706694)) (node (lf 1630279) (lf 9445881521099734106334) (lf 1630279) (lf 1630279)) (node (lf 62128917192783) (lf 109960827043856) (lf 62128917192783) (lf 62128917192783)))) (node (node (node (lf 1089541) (lf 14430150867) (lf 1966192) (lf 1089541)) (node (lf 10268893319) (lf 140202699579599) (lf 10268893319) (lf 10268893319)) (node (lf 1958079) (lf 69826438291535) (lf 1958079) (lf 1958079)) (node (lf 40136939708425) (lf 3211543) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 11208302727) (lf 6308945990) (lf 123159664394326) (lf 11208302727)) (node (lf 7969822190145161576596) (lf 9445746397715736690848) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 135252279607446) (lf 62129789599792) (lf 135252279607446) (lf 135252279607446)) (node (lf 1794255) (lf 3293511) (lf 1794255) (lf 1794255))) (node (node (lf 110511187370119) (lf 119311441666201) (lf 110511187370119) (lf 110511187370119)) (node (lf 15100813465) (lf 60480052314150) (lf 15100813465) (lf 15100813465)) (node (lf 55531042021381) (lf 16577781975) (lf 55531042021381) (lf 55531042021381)) (node (lf 5302181903) (lf 3342687) (lf 5302181903) (lf 5302181903))) (node (node (lf 7674638256168252833928) (lf 1567303803656110156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1892519) (lf 1080992019110461608) (lf 1892519) (lf 1892519)) (node (lf 47833655336967) (lf 9445881518900173848766) (lf 47833655336967) (lf 47833655336967)) (node (lf 62128917192777) (lf 131951059927056) (lf 62128917192777) (lf 62128917192777)))) (node (node (node (lf 13221568645) (lf 14430134419) (lf 131952670539816) (lf 13221568645)) (node (lf 14429642887) (lf 53332690051153) (lf 14429642887) (lf 14429642887)) (node (lf 3288702993) (lf 140203907735783) (lf 3288702993) (lf 3288702993)) (node (lf 43985364615176) (lf 3211559) (lf 43985364615176) (lf 43985364615176))) (node (node (lf 1122313) (lf 122610110881943) (lf 139652339056726) (lf 1122313)) (node (lf 14698111123) (lf 7315693637) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 8892402629997261095088) (lf 1564735) (lf 1564735)) (node (lf 7315529805) (lf 3260747) (lf 7315529805) (lf 7315529805))) (node (node (lf 110511187370117) (lf 123709622395033) (lf 110511187370117) (lf 110511187370117)) (node (lf 335877) (lf 9076843046387410583718) (lf 335877) (lf 335877)) (node (lf 125907840344261) (lf 2056411) (lf 125907840344261) (lf 125907840344261)) (node (lf 14966989007) (lf 3211631) (lf 14966989007) (lf 14966989007))) (node (node (lf 117108257235091) (lf 53332690001999) (lf 117108257235091) (lf 117108257235091)) (node (lf 26391030841352) (lf 62129722662989) (lf 26391030841352) (lf 26391030841352)) (node (lf 12027664488512367419398) (lf 17248952545) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 101553310987325458780586000) (lf 123155503644696) (lf 101553310987325458780586000) (lf 101553310987325458780586000)))) (node (node (node (lf 1105927) (lf 696388) (lf 123158724870216) (lf 1105927)) (node (lf 17593863946248) (lf 53332622934096) (lf 17593863946248) (lf 17593863946248)) (node (lf 7583703057) (lf 140203773452495) (lf 7583703057) (lf 7583703057)) (node (lf 8560262142083443769480) (lf 3260715) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 22541666164741) (lf 9076770979996205891734) (lf 139653010145376) (lf 22541666164741)) (node (lf 87971266199692) (lf 127558718603460) (lf 87971266199692) (lf 87971266199692)) (node (lf 507936) (lf 2023651) (lf 507936) (lf 507936)) (node (lf 15906513101) (lf 3293521) (lf 15906513101) (lf 15906513101))) (node (node (lf 110512261177481) (lf 1794139) (lf 110512261177481) (lf 110512261177481)) (node (lf 827397) (lf 128108608659657) (lf 827397) (lf 827397)) (node (lf 117111747289221) (lf 69826438225983) (lf 117111747289221) (lf 117111747289221)) (node (lf 8781650092566125265038) (lf 3252619) (lf 8781650092566125265038) (lf 8781650092566125265038))) (node (node (lf 117108257235077) (lf 69825364418639) (lf 117108257235077) (lf 117108257235077)) (node (lf 8560118009301034123400) (lf 16175177957) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 127008023060679) (lf 3227907) (lf 127008023060679) (lf 127008023060679)) (node (lf 132505178595473) (lf 139648178307096) (lf 132505178595473) (lf 132505178595473))))) (node (node (node (node (lf 17314136068) (lf 132506252353681) (lf 1835104) (lf 17314136068)) (node (lf 152837887811590) (lf 140202833862871) (lf 152837887811590) (lf 152837887811590)) (node (lf 1958065) (lf 69826572574823) (lf 1958065) (lf 1958065)) (node (lf 1035945575865442438) (lf 3326211) (lf 1035945575865442438) (lf 1035945575865442438))) (node (node (lf 4764917767) (lf 118761551593620) (lf 125358553464916) (lf 4764917767)) (node (lf 119307817394313) (lf 1013431976446263456) (lf 119307817394313) (lf 119307817394313)) (node (lf 104465954029718) (lf 62129856716849) (lf 104465954029718) (lf 104465954029718)) (node (lf 181425459019852) (lf 3227973) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 79791760605864921497911300) (lf 119311441764505) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6509830161) (lf 7382818886) (lf 6509830161) (lf 6509830161)) (node (lf 55531042054213) (lf 17114783975) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449747535) (lf 3342685) (lf 7449747535) (lf 7449747535))) (node (node (lf 6493974569610265067656) (lf 53332555817045) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 15503532199) (lf 132506789388457) (lf 15503532199) (lf 15503532199)) (node (lf 47834058006599) (lf 9445881521099734106302) (lf 47834058006599) (lf 47834058006599)) (node (lf 53331750395977) (lf 117657408552976) (lf 53331750395977) (lf 53331750395977)))) (node (node (node (lf 73733) (lf 14698586323) (lf 2080894) (lf 73733)) (node (lf 118207768879239) (lf 1144037465621479630) (lf 118207768879239) (lf 118207768879239)) (node (lf 1958031) (lf 1648379043718676558) (lf 1958031) (lf 1958031)) (node (lf 43985364631620) (lf 3277079) (lf 43985364631620) (lf 43985364631620))) (node (node (lf 13355786375) (lf 6308945942) (lf 125358687682646) (lf 13355786375)) (node (lf 7969822186296669536392) (lf 1153045214162190496) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 135252682260630) (lf 62129655382064) (lf 135252682260630) (lf 135252682260630)) (node (lf 14631420108) (lf 3162443) (lf 14631420108) (lf 14631420108))) (node (node (lf 110512261111943) (lf 123709622493385) (lf 110512261111943) (lf 110512261111943)) (node (lf 15100813457) (lf 9076870068535266394310) (lf 15100813457) (lf 15100813457)) (node (lf 11953940561512800755716) (lf 2023655) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7449862223) (lf 3195245) (lf 7449862223) (lf 7449862223))) (node (node (lf 10403094675) (lf 1826911) (lf 10403094675) (lf 10403094675)) (node (lf 15503515783) (lf 1080992019110232232) (lf 15503515783) (lf 15503515783)) (node (lf 56629748359175) (lf 9408965512754617893054) (lf 56629748359175) (lf 56629748359175)) (node (lf 53331750363153) (lf 139647641436176) (lf 53331750363153) (lf 53331750363153)))) (node (node (node (lf 13221601413) (lf 14698569875) (lf 139649252048936) (lf 13221601413)) (node (lf 1253401) (lf 53332690051105) (lf 1253401) (lf 1253401)) (node (lf 7583703085) (lf 140203907735759) (lf 7583703085) (lf 7583703085)) (node (lf 8560262142083443769540) (lf 3227943) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 22541666164743) (lf 9076798002144061571270) (lf 125359358771296) (lf 22541666164743)) (node (lf 14631002258) (lf 7248584772) (lf 14631002258) (lf 14631002258)) (node (lf 2089151) (lf 9445818464107209818288) (lf 2089151) (lf 2089151)) (node (lf 6241755205) (lf 3293515) (lf 6241755205) (lf 6241755205))) (node (node (lf 110512261111941) (lf 1008925627905638600) (lf 110512261111941) (lf 110512261111941)) (node (lf 827433) (lf 9076870068535266164902) (lf 827433) (lf 827433)) (node (lf 125908377215173) (lf 17114816731) (lf 125908377215173) (lf 125908377215173)) (node (lf 14966972615) (lf 3285391) (lf 14966972615) (lf 14966972615))) (node (node (lf 14295408787) (lf 69825498701911) (lf 14295408787) (lf 14295408787)) (node (lf 828759099802173576) (lf 62129722662957) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12027736550504854511622) (lf 141304291786976) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 101553901283135817486237712) (lf 125354526933016) (lf 101553901283135817486237712) (lf 101553901283135817486237712)))) (node (node (node (lf 1543577607) (lf 118761551708356) (lf 125357748158536) (lf 1543577607)) (node (lf 2147688456) (lf 53332622934048) (lf 2147688456) (lf 2147688456)) (node (lf 11879653521) (lf 17114718439) (lf 11879653521) (lf 11879653521)) (node (lf 8560262142083443753096) (lf 3309867) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 40133852209157) (lf 9076798002144061472918) (lf 131956697071716) (lf 40133852209157)) (node (lf 1318945) (lf 129757741859012) (lf 1318945) (lf 1318945)) (node (lf 393248) (lf 2023635) (lf 393248) (lf 393248)) (node (lf 15906480325) (lf 3342673) (lf 15906480325) (lf 15906480325))) (node (node (lf 110512261243017) (lf 6376104027) (lf 110512261243017) (lf 110512261243017)) (node (lf 1368103) (lf 128108608659625) (lf 1368103) (lf 1368103)) (node (lf 125908377182341) (lf 8523726942) (lf 125908377182341) (lf 125908377182341)) (node (lf 1712209) (lf 3187075) (lf 1712209) (lf 1712209))) (node (node (lf 14295408773) (lf 12913153249393756520526) (lf 14295408773) (lf 14295408773)) (node (lf 2441260) (lf 16175177933) (lf 2441260) (lf 2441260)) (node (lf 118210990497927) (lf 3252619) (lf 118210990497927) (lf 118210990497927)) (node (lf 123709085556937) (lf 1376296) (lf 123709085556937) (lf 123709085556937))))) (node (node (node (node (lf 1106053) (lf 8855446076609906966728) (lf 1867876) (lf 1106053)) (node (lf 10268893331) (lf 140202833862863) (lf 10268893331) (lf 10268893331)) (node (lf 1564839) (lf 62129856897103) (lf 1564839) (lf 1564839)) (node (lf 1646665) (lf 3350935) (lf 1646665) (lf 1646665))) (node (node (lf 4765048839) (lf 1761367) (lf 126458065109076) (lf 4765048839)) (node (lf 6789122479188201341064) (lf 1153045214564909216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 135252682408102) (lf 62129789829200) (lf 135252682408102) (lf 135252682408102)) (node (lf 1695949) (lf 3260741) (lf 1695949) (lf 1695949))) (node (node (lf 92918464454791) (lf 123709622509769) (lf 92918464454791) (lf 92918464454791)) (node (lf 1297089471455625232) (lf 7382818854) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 46734143692805) (lf 17114783959) (lf 46734143692805) (lf 46734143692805)) (node (lf 6375989319) (lf 3211615) (lf 6375989319) (lf 6375989319))) (node (node (lf 7674566190327676371080) (lf 53332555767885) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11342766215) (lf 128108474212521) (lf 11342766215) (lf 11342766215)) (node (lf 56630151028807) (lf 9445881521099733975230) (lf 56630151028807) (lf 56630151028807)) (node (lf 62127843418185) (lf 125353990062096) (lf 62127843418185) (lf 62127843418185)))) (node (node (node (lf 4630585349) (lf 14295916691) (lf 109962437656616) (lf 4630585349)) (node (lf 14429659287) (lf 1144036915530088654) (lf 14429659287) (lf 14429659287)) (node (lf 1450033) (lf 1648386740367253582) (lf 1450033) (lf 1450033)) (node (lf 40136872591368) (lf 3293463) (lf 40136872591368) (lf 40136872591368))) (node (node (lf 13355901063) (lf 5839044630) (lf 126458199326806) (lf 13355901063)) (node (lf 7969822190145161576584) (lf 15504023779) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416524441) (lf 9445818464107210014928) (lf 12416524441) (lf 12416524441)) (node (lf 5436448837) (lf 3195211) (lf 5436448837) (lf 5436448837))) (node (node (lf 84122371432581) (lf 123709622493337) (lf 84122371432581) (lf 84122371432581)) (node (lf 123705863905425) (lf 9076870068535266394278) (lf 123705863905425) (lf 123705863905425)) (node (lf 11953940565911115702276) (lf 2023639) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 4058707078566841466894) (lf 3309933) (lf 4058707078566841466894) (lf 4058707078566841466894))) (node (node (lf 945840594210685075) (lf 53332690034775) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1384489) (lf 1080992018976014504) (lf 1384489) (lf 1384489)) (node (lf 56630687948871) (lf 17249067249) (lf 56630687948871) (lf 56630687948871)) (node (lf 62127843385361) (lf 1245208) (lf 62127843385361) (lf 62127843385361)))) (node (node (node (lf 13221666949) (lf 1744981) (lf 116561655005256) (lf 13221666949)) (node (lf 2147688470) (lf 53332689952801) (lf 2147688470) (lf 2147688470)) (node (lf 3288670225) (lf 17114734831) (lf 3288670225) (lf 3288670225)) (node (lf 7969930299079227113608) (lf 3195179) (lf 7969930299079227113608) (lf 7969930299079227113608))) (node (node (lf 40133852209159) (lf 8191327264458147414166) (lf 126458870415456) (lf 40133852209159)) (node (lf 1319067) (lf 1062977070778040516) (lf 1319067) (lf 1319067)) (node (lf 4228259873) (lf 9445818464106941382832) (lf 4228259873) (lf 4228259873)) (node (lf 7315628109) (lf 3342667) (lf 7315628109) (lf 7315628109))) (node (node (lf 92919001391241) (lf 1008925627905638552) (lf 92919001391241) (lf 92919001391241)) (node (lf 368645) (lf 9076870067985174806694) (lf 368645) (lf 368645)) (node (lf 117111478853765) (lf 17181917420) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040714439) (lf 3309935) (lf 16040714439) (lf 16040714439))) (node (node (lf 10268876933) (lf 69825498701903) (lf 10268876933) (lf 10268876933)) (node (lf 1044931881915957384) (lf 62129722466349) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 118211393167559) (lf 3162371) (lf 118211393167559) (lf 118211393167559)) (node (lf 123709085573321) (lf 126454038577176) (lf 123709085573321) (lf 123709085573321)))) (node (node (node (lf 2617319431) (lf 118761551708308) (lf 131954818023496) (lf 2617319431)) (node (lf 88520954929289) (lf 53332622835744) (lf 88520954929289) (lf 88520954929289)) (node (lf 16174686377) (lf 16040911055) (lf 16174686377) (lf 16174686377)) (node (lf 647245) (lf 3326251) (lf 647245) (lf 647245))) (node (node (lf 22541666230281) (lf 9076798001593970114710) (lf 139653278580836) (lf 22541666230281)) (node (lf 2214797329) (lf 129757943210180) (lf 2214797329) (lf 2214797329)) (node (lf 1613893) (lf 2056419) (lf 1613893) (lf 1613893)) (node (lf 1062963875027648652) (lf 3178845) (lf 1062963875027648652) (lf 1062963875027648652))) (node (node (lf 9731940485) (lf 14967070931) (lf 9731940485) (lf 9731940485)) (node (lf 56627600613383) (lf 132506789404841) (lf 56627600613383) (lf 56627600613383)) (node (lf 1026932878649892996) (lf 8523595838) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53331750412361) (lf 3219847) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 1237015) (lf 123710025195735) (lf 1237015) (lf 1237015)) (node (lf 401453) (lf 15906676941) (lf 401453) (lf 401453)) (node (lf 127008023044231) (lf 3260675) (lf 127008023044231) (lf 127008023044231)) (node (lf 114912724066449) (lf 1638472) (lf 114912724066449) (lf 114912724066449))))) (node (node (node (node (lf 9798992004) (lf 8855378520966094717072) (lf 1884262) (lf 9798992004)) (node (lf 118207768879251) (lf 140202699612375) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564815) (lf 69826572574799) (lf 1564815) (lf 1564815)) (node (lf 44535120453701) (lf 3178761) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 10134560903) (lf 52232641372183) (lf 139652204838996) (lf 10134560903)) (node (lf 7969714099905612644488) (lf 1153045214564843680) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 135252682408086) (lf 62129789829168) (lf 135252682408086) (lf 135252682408086)) (node (lf 1794253) (lf 3342661) (lf 1794253) (lf 1794253))) (node (node (lf 92919001325703) (lf 123709622509721) (lf 92919001325703) (lf 92919001325703)) (node (lf 10805780625) (lf 6912786470) (lf 10805780625) (lf 10805780625)) (node (lf 55531042086981) (lf 2089207) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449731143) (lf 3318163) (lf 7449731143) (lf 7449731143))) (node (node (lf 7674638256168252850312) (lf 1567305453124927564) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 15503532199) (lf 132506789159081) (lf 15503532199) (lf 15503532199)) (node (lf 56630687899719) (lf 9445881521099197104318) (lf 56630687899719) (lf 56630687899719)) (node (lf 62128917192781) (lf 126453501706256) (lf 62128917192781) (lf 62128917192781)))) (node (node (node (lf 565253) (lf 14698602707) (lf 126455112319016) (lf 565253)) (node (lf 14429642899) (lf 1843297) (lf 14429642899) (lf 14429642899)) (node (lf 3288703017) (lf 1648386740300070990) (lf 3288703017) (lf 3288703017)) (node (lf 43985364631560) (lf 3326241) (lf 43985364631560) (lf 43985364631560))) (node (node (lf 13356032135) (lf 51682885550102) (lf 131955757547606) (lf 13356032135)) (node (lf 7969822190145161560200) (lf 1876069) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416516248) (lf 9445818464107210014896) (lf 12416516248) (lf 12416516248)) (node (lf 6241787981) (lf 3244363) (lf 6241787981) (lf 6241787981))) (node (node (lf 92919001325701) (lf 119311307448473) (lf 92919001325701) (lf 92919001325701)) (node (lf 368681) (lf 8781695141208057757862) (lf 368681) (lf 368681)) (node (lf 117111747322053) (lf 2089211) (lf 117111747322053) (lf 117111747322053)) (node (lf 14027448519) (lf 3342701) (lf 14027448519) (lf 14027448519))) (node (node (lf 10268876947) (lf 69825498701915) (lf 10268876947) (lf 10268876947)) (node (lf 3288670217) (lf 1941613) (lf 3288670217) (lf 3288670217)) (node (lf 56630687883271) (lf 17249067233) (lf 56630687883271) (lf 56630687883271)) (node (lf 62128917192721) (lf 109961363914776) (lf 62128917192721) (lf 62128917192721)))) (node (node (node (lf 882786900221427845) (lf 753749) (lf 117661166649416) (lf 882786900221427845)) (node (lf 1677901832) (lf 53332555735073) (lf 1677901832) (lf 1677901832)) (node (lf 7583703081) (lf 16175194319) (lf 7583703081) (lf 7583703081)) (node (lf 8560262138234951729288) (lf 3244331) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 40134925950983) (lf 9076798002144061571222) (lf 131956428636256) (lf 40134925950983)) (node (lf 1319061) (lf 129757943210210) (lf 1319061) (lf 1319061)) (node (lf 507952) (lf 2056439) (lf 507952) (lf 507952)) (node (lf 14027432133) (lf 3260753) (lf 14027432133) (lf 14027432133))) (node (node (lf 110511187435657) (lf 1008925627905540248) (lf 110511187435657) (lf 110511187435657)) (node (lf 827437) (lf 132506789404901) (lf 827437) (lf 827437)) (node (lf 125908377247941) (lf 2089087) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040845519) (lf 3342703) (lf 16040845519) (lf 16040845519))) (node (node (lf 14295441557) (lf 69825364451415) (lf 14295441557) (lf 14295441557)) (node (lf 1044936279962468488) (lf 1639370194458083372) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 113812943986823) (lf 3187075) (lf 113812943986823) (lf 113812943986823)) (node (lf 132506252353743) (lf 131951596797976) (lf 132506252353743) (lf 132506252353743)))) (node (node (node (lf 4764803079) (lf 972894631594852500) (lf 139651399532616) (lf 4764803079)) (node (lf 101715631349909) (lf 53332488618016) (lf 101715631349909) (lf 101715631349909)) (node (lf 16174686353) (lf 17114718415) (lf 16174686353) (lf 16174686353)) (node (lf 745549) (lf 3350935) (lf 745549) (lf 745549))) (node (node (lf 40133852274697) (lf 123709622509781) (lf 139653412798566) (lf 40133852274697)) (node (lf 53328528744465) (lf 1892455) (lf 53328528744465) (lf 53328528744465)) (node (lf 46734412161093) (lf 2056403) (lf 46734412161093) (lf 46734412161093)) (node (lf 5436465223) (lf 3244381) (lf 5436465223) (lf 5436465223))) (node (node (lf 13758505101) (lf 14967070875) (lf 13758505101) (lf 13758505101)) (node (lf 161630893957126) (lf 128108608430249) (lf 161630893957126) (lf 161630893957126)) (node (lf 1026937276964839556) (lf 69826371108926) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62127843434569) (lf 1179664) (lf 62127843434569) (lf 62127843434569))) (node (node (lf 47830433718279) (lf 140202833862875) (lf 47830433718279) (lf 47830433718279)) (node (lf 892973) (lf 131957302001868) (lf 892973) (lf 892973)) (node (lf 1035941177416278150) (lf 3293443) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 132506252353741) (lf 1736788) (lf 132506252353741) (lf 132506252353741))))))
set_option maxRecDepth 65536 in
private def p2493626 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6aa221c1670451 0x540ae4445850e 0xd5410d821d05f2 0x2e2223c20b06a2) (w 0xcfc10e40b38166 0xd3c1aa40b986aa 0x8d419d823a8893 0x8ee1408175046b)) (q (w 0xeb2225c155043d 0x93c210444d87ba 0x93420a444f8832 0xfca227c44f04a2) (w 0x5e411c445185ca 0x11560a7821a88a7 0xaaa22bc14f0445 0xe041c644598402))) (q (q (w 0xe6c1e383b28703 0x8a21c6c0fb0346 0x5ec00341c98392 0x3ec1c2839c88b7) (w 0x1176104821c873b 0x3da22fc347024d 0x3940914461805e 0x65c0db81988247)) (q (w 0x53c039822288c7 0x119e064840288cb 0x4a2234c0c9014d 0xd44130446b8676) (w 0xe6e1cd80fa88db 0x2c610980b104c1 0x1a109c3030585 0x29a237c089010a)))) (q (q (q (w 0x2ec09d447180ae 0x11d603a80ae88e7 0xd8223bc1530571 0xf641bc4479869e) (w 0x11f6001839708f7 0x68c001847b075d 0x11fe1ec83ae88f7 0xad2240c2730451)) (q (w 0xe141c1448385fa 0xe160f4829e8707 0xa242c11701e1 0x6321bcc37b06f2) (w 0xe741eb418d8082 0x121e03e809486f7 0x122602081e9031d 0x3ea23ec47d01f5))) (q (q (w 0xebc0d14397872e 0xddc1ba8002875f 0xdde1a7836286eb 0xdee1ad837b0615) (w 0x812245c15b0445 0x31c031806700be 0x19e104823680c7 0xf160d1844d0789)) (q (w 0x4ea226c07d0459 0x104078448d822a 0x1246181835a891f 0x124e107827d0465) (w 0xd3404782110471 0x125e184838c892b 0x49a24cc2ad0599 0x2340948105820a))))) (q (q (q (q (w 0x126e0fd82aa824f 0x12760fb82810551 0xb1a24fc27d0549 0x8fc03344a182ce) (w 0x12960b3822c8947 0xa253c02b05a1 0xc0c19343838706 0x45c08a83e88953)) (q (w 0x49609881248957 0x52c0d1847f0745 0xd5419e82ba88ff 0xd9c19b8368895b) (w 0x8ee122823a866f 0xa0e4c2790391 0xdf4001436786fe 0xda61ca80fa8007))) (q (q (w 0x68a07dc39901f5 0xeb40d1437d8756 0xe561d881a286ff 0x68a1ccc3b30345) (w 0xf6c1be41a3876a 0xeae1ee83ca86fb 0xdfa1b4c3dd06d1 0xf641c9437f87ba)) (q (w 0xe8e1ec83a28727 0xeda1d2c3d30749 0xf4c00143ad87a6 0x3ee1e980fa8007) (w 0xea21cac3d30729 0xf1c1dc43a9878e 0xd9e1e383668763 0xe3a1ccc3c70731)))) (q (q (q (w 0x69c223438f873e 0x49e1a68126873f 0x11f21d9c2850355 0xd2c16843b581a2) (w 0xeca1dbc0e705a3 0x6ec17f43b384fe 0x117a05cc0b90446 0xb9c0cc43b98266)) (q (w 0xbfc1aa43c78402 0xf2e106800685ff 0xd921e9c0c10709 0x79c0d143d9869e) (w 0xe2c04141e183c2 0x45c09d41e78006 0xe641e682f687b7 0x98c137829a879b))) (q (q (w 0xac6158832a87bb 0x8ca223c0410135 0x6aa22fc34902f2 0x90411b44af82ea) (w 0xe404d44b18412 0x24404780068073 0x8401182c68967 0x6840cf81f2896b)) (q (w 0x12e60da82b2896f 0x1022165c1790595 0x82411044bb86da 0x12fe020818e897b) (w 0x9d414e81c306b5 0x7ae0f581908983 0x130e104824108a5 0xc2a262c31308f1)))))) (q (q (q (q (q (w 0x24411c43d787ae 0x8f2263c34d02f6 0x82422f44c98412 0x5e40cc445f8482) (w 0x9d413783988333 0x118c0af819684df 0x118e013819482bf 0x7aa17dc2fb0891)) (q (w 0x71414e403f807e 0xc320f5c1dd0316 0x44409d430d87a2 0x132e14382328223) (w 0xe001838b0101 0x60a154c1f50551 0x12400344cd83a6 0x13461a38376899f))) (q (q (w 0x5fa269c2f906a9 0x8dc11c82810056 0xa601484a68503 0x8aa253c08d046d) (w 0x7a414e44d580fa 0x234235823889af 0x13660e9817e88d7 0x59618281650585)) (q (w 0xe861ba83a10295 0x136e0378075000d 0x29226ec2ad056d 0x8e2026c075009a) (w 0x1fc1c144df8412 0x138e0d1822b09c3 0xc1c0b181c90399 0x92c0a9821a8393)))) (q (q (q (w 0x117611f845c839b 0x85a048c09109bd 0x5410e44e584b6 0x13c23a44e78436) (w 0x1ec0aa822288eb 0xdc410182a689d3 0xd0c18883608407 0xd861a484528623)) (q (w 0x8e210fc153043d 0x8da229c23703a6 0xa82016c233005a 0x1152275c1db04d6) (w 0x872276c2090482 0x82412184ef80ee 0x13ce0fd82a289e3 0x87227ac1530445))) (q (q (w 0x9f423644f7841a 0x86c19f835488db 0xca20dbc1b70372 0xca227cc11903da) (w 0x8441b044fb822e 0xc5e18b832e86c3 0x8d402481d10329 0x124053408b8116)) (q (w 0xcbe0bf8232832b 0x8da27ec1310255 0xd0415a44ff841e 0x22402480ac8a03) (w 0x14161a6812a8a07 0xd3c17c836d06a9 0x14261b784488a0f 0x19a285c0e70251))))) (q (q (q (q (w 0xa142624067869a 0x3861c980e0898b 0x66c0ea802b0305 0xd24261450d8326) (w 0x143e06f82c68987 0xf7a1dbc2ad076d 0x3041f645118186 0x11b6107846c8a27)) (q (w 0x7d60fa81fb0355 0x132a0fdc13309a1 0x2ba107c345041e 0x94a057c05b049e) (w 0x94e05280a900ae 0xeda265c00f0005 0x3a424c43b785b6 0x464061813a8933))) (q (q (w 0xb2e15682ca8a2b 0x292002c00502b9 0x116228bc089008e 0x744155445984a2) (w 0x14660d7826883a3 0x4ea24cc34b0931 0x21c1b0451b8182 0xd3404840878492)) (q (w 0xd8609685168123 0x722235c34d08d5 0xce416941c984f2 0x77c0e442cf859e) (w 0x65c00a815e8393 0x98c13281a282bf 0xb4e1b7847883bf 0xa8223cc1670585)))) (q (q (q (w 0x37a28bc2010496 0x39407b451d803a 0xbc415940f7808e 0x147e139840a8567) (w 0x135c20445218802 0x7460e882a48a47 0x442292c23f0435 0x5e42494527817a)) (q (w 0x9dc1ad44938692 0xa740d7829a8a53 0x14b603980068a57 0x14641cac3950781) (w 0xb2e16c82ca8a33 0xab407382db0599 0x10c1ba83868a5f 0xe5c1c980de8087))) (q (q (w 0xe1e0f4832886eb 0x8441a6808f046d 0x19e0468066846f 0x8a2298c1430431) (w 0x14d613c853382c6 0xeba238c24908e1 0xdaa29bc27104da 0xd2c28545398266)) (q (w 0x1e412782228a17 0xd2c297453b82aa 0x14f604681288a5f 0x1a29fc08d0159) (w 0x1a00ac01500d6 0x136c053406b80de 0x82429244db818e 0x150610484e68a4b))))))) (q (q (q (q (q (q (w 0x135a017c02f02fd 0xbc41c6417f84e6 0xe9c0a642f385e6 0x12e414f45438706) (w 0x8a225cc1e30282 0x10404b4545837e 0x152608b81368a8f 0x62a2a5c1b105ed)) (q (w 0x99414f41418282 0x122e03d848a8a9b 0x2aa057c077015d 0x1fc04b407980f2) (w 0x704194454f8066 0xdbc1ec41cb8396 0x154e1ca82668aa3 0xeba2aac1a104cd))) (q (q (w 0x14ac14d81bf04c6 0x77a2abc29d0452 0xa4c138809509c2 0x7040d14559842e) (w 0x89c27083a1097e 0x340c4847e8ab7 0x7161168097038a 0xa4c2aec00d0135)) (q (w 0x156610c82170ab2 0x6cc11584e50389 0x11f20e2c2170432 0x3c115807f019e) (w 0x153c2ad455f8432 0x85c10c81b309ca 0x7162af80d3038a 0x7160e2800f0431)))) (q (q (q (w 0x1fc0a480d708f9 0x7160e283fa8ab7 0x6cc2a9455f87da 0x11622b0c219042e) (w 0x9fc0d545638192 0x5140b1847a8acb 0x386070839688f7 0x8ac11480230005)) (q (w 0x52a001c1c501a2 0xf041be83a502c6 0x58e0d98267077a 0xbda1bec3470255) (w 0xb8415e43a5836a 0x6742aa43bd85f2 0x8640d983a08aab 0x4cc1ec43a1842e))) (q (q (w 0x11ea2b4c3470acf 0x12ec2b4447b82d2 0x11fa2b5c26b0ad3 0x12b223dc47b01a2) (w 0x12b22b6c2f906e2 0x63c0a544ad85f2 0x89c26580010036 0x11ec11642278366)) (q (w 0xa4429b83a3044e 0x11042b6843904e2 0x6cc09e856b087a 0xc10b821909ca) (w 0xd440d541c5838a 0x71606981c4844f 0x9cc13b82790ac1 0x7160e2800304ef))))) (q (q (q (q (w 0xf3419582910aa5 0x86427280cf0366 0xc08b81cb042e 0xad2001c0d3038a) (w 0x45c19541c5867a 0x316062813a8397 0xfec001c0ed0005 0x5e02e801684f3)) (q (w 0x176128805b078d 0x7bc148c0c707bd 0xd1c1b7856683df 0x48e0448122878f) (w 0x11ee201855907d9 0x15a408cc1190275 0xdaa2a9c0c707be 0x4cc1a783470636))) (q (q (w 0x8640a483788ab3 0x85c14985528293 0x11fa2a9c26b08f6 0x21425280070012) (w 0x101c129814900fa 0x15a408c855907be 0x154c1b0812d0432 0x96c13283af07f6)) (q (w 0xc10b829304e2 0x9ac23d8215044a 0x94c0b7844c8013 0x4642ac83df080e) (w 0x4b42a980090ad2 0xa4c112821507f6 0xc135847b042e 0x1c09981228013)))) (q (q (q (w 0x1bc03a83fb025a 0x100c23d80030012 0xc13583c68007 0x157410c40038816) (w 0x6fc0ef400989c2 0x1142004c009053a 0x61c1f781930292 0x155c0ed8219027a)) (q (w 0x8541128255053a 0x144c1148161051e 0x8ac11480230abe 0x2410b41198006) (w 0x8a408c80098182 0xee208cc0030456 0xc115807d025a 0x132a08cc2790232))) (q (q (w 0xb9c19a41238046 0x43407941498402 0xedc21941938656 0x46420141bf886a) (w 0x39c16284068233 0x7ec095830101b6 0x157c1b783470266 0xc08c822b00fa)) (q (w 0x8c04984ca8233 0x8ac114821904a7 0xe20581190006 0x65208cc2510a05) (w 0x3f409d419584a2 0x95613b800284a3 0x9de1fa83b707e5 0xa9a004c0090451)))))) (q (q (q (q (q (w 0x101a153c37103ee 0x94c1144335876e 0x94e10c82550456 0x134c17182f90389) (w 0x13841eb8528838b 0x50c0a2812302c6 0x3fc195416382ce 0x58c04d847d026a)) (q (w 0x14d40c4835d0246 0x8c0018145030e 0x48e12a822b0452 0x8c2ad800f0741) (w 0xa3c09183ed02c7 0x86412a822b0452 0x138c13b412384a6 0x5840b381bf04c6))) (q (q (w 0x5140a182290a6a 0x58c1f841878366 0x58c00484ca82c7 0x61c11582290046) (w 0x95410c812304a6 0xe13c82170006 0x134a004c1af0315 0xb9c230412386e2)) (q (w 0xc9a0b1c05b00ba 0x84a0c3c32b0386 0x7fc155418982ce 0x6fe1c98536835f) (w 0x7dc0e1c1ff0355 0x1fc0b7822c84a7 0xd8c0eb83d884ab 0x4941ae4277869e)))) (q (q (q (w 0x3e404e850a824b 0x544241409d81ce 0x9e618a81fa81f3 0x26a1b1c2d709b9) (w 0xbfa01ec03d017a 0x9dc2b241b98372 0x6e60dc835484ef 0x6f218dc31b0931)) (q (w 0xbf40a881fd00be 0x54601b80f080bf 0xb2a0dec2450925 0x90c03342cb8692) (w 0xd2611f854080cf 0x131207bc12d01ed 0xdc42b1439386de 0xebe1a385388743))) (q (q (w 0x151213cc36d04f1 0x143419643b78382 0xaa614282a8865b 0xc04095813106bd) (w 0x8ac0b0807d059e 0xd7e139834b0902 0x36606b80d908f9 0xffa039c07309ed)) (q (w 0x3bc09d43c78006 0x33c1da40ef8136 0x10d61fd854f07af 0xb6615682d908ed) (w 0xe6a21ac43507d9 0x40c167444d8226 0x8b4018816101ea 0x14bc20240f5812e))))) (q (q (q (q (w 0x1fc095810901b2 0xd2c07380f500fa 0x40e03f80d881eb 0x5fa07ac0f50869) (w 0xd406c412b8182 0xff42028103012e 0x40e21a82db05be 0x3d20bfc44d0275)) (q (w 0x13d207ac3ed0206 0x32c10141038496 0x55e0ab81aa8407 0x4e2116c0e706bd) (w 0xb74116435f8182 0x92c08180b8845b 0x8bc01084848173 0x72a081c169006e))) (q (q (w 0xd5415582ef03b6 0x8be03b80f482d3 0x4b423a8361000d 0x75c15143558192) (w 0xbb416a81db02ae 0xc4014802b0322 0xd2c04480eb014e 0x934111813d030a)) (q (w 0x2ce00980b2886b 0xd541a084350795 0x83410580c90166 0x100c1268223043a) (w 0xd52059c22f01ea 0xc227821d041a 0x3ac18e82d486ab 0xa401582ed02ae)))) (q (q (q (w 0x1c064834b032a 0xd0411180c9014e 0xa610e820b041a 0x88c014801108d1) (w 0x1c29d83fc8053 0x8341aa80290112 0xc059844f043a 0xa6201822f01ea)) (q (w 0xaac0e8839f0385 0x2261b8824d08b2 0x4b4044811d0139 0x324044409d85ba) (w 0xa607a80290167 0x87a0aec15d0435 0xbe40a982e10a02 0x70e105821a832b))) (q (q (w 0xdda10fc2f906c5 0xd440ab422f862a 0x88a0e2c4d3038a 0xd3c22482ff0376) (w 0xbe408e83168377 0x11e41f742d585c6 0xbec0d542ed87ea 0xa340ff82a0862b)) (q (w 0x9341cf83150356 0x6ac13f83d883ff 0xfe417d83470266 0x27407b8182862b) (w 0xc540ff82e700ba 0x9e4205409d844a 0x27c0b1800681ef 0xa34105821d00e2)))))))) (q (q (q (q (q (q (q (w 0x88204fc24b0a76 0x76405b8181000a 0xd0c19b82a7020e 0xe4c18982850676) (w 0x89420581f7034a 0x75c08e8148800b 0x572002c0050a2e 0xb540e2410789ce)) (q (w 0x5261278454823b 0x2e20aec20b09dd 0x2e6125849b016e 0x6e40db833f020d) (w 0x58e221837a820f 0x874053820d099d 0xfea0c0c24f0a76 0x696202818381a6))) (q (q (w 0x10fc20f85210885 0x43419941c5844a 0x75e14e813b03b6 0xf7a0ecc1f907bd) (w 0x30c0ec8333023e 0x9cc1ad830103ae 0x12b40a98157038a 0xd4417c8507043e)) (q (w 0x47e20181a509a6 0x10120e2c0d30875 0x47c20441d781a6 0xec40b181f2823f) (w 0xa74295839b0982 0x9cc09d810f022a 0x58e1ed83fa822b 0xbbc193830109a1)))) (q (q (q (w 0x4c408b840b0892 0xca20ecc117026e 0x7ce18184a90a96 0x40e139810307ad) (w 0x40c20382d907f9 0x33c1ce83cf03e6 0x45c0d281d9055e 0x40e201811f07f6)) (q (w 0x60208fc39504d1 0x5b4161418189aa 0xdb429041d9860a 0x30422341f3844a) (w 0x7e6060811483ef 0x88a0ffc30b06b5 0x54c127820d80ee 0x60603b81808443))) (q (q (w 0xff2111c221083d 0x12ec08142698442 0x87c2074285851e 0xdec087813a843f) (w 0x774221821f0816 0xa3c0818373034a 0x454111421f853a 0xa140d2821f081a)) (q (w 0x45611282850a42 0x45410fc4d707f9 0x6d40e583fa8447 0xc0f4829f023e) (w 0x88c138826d07fa 0x4560d28221022a 0x3ae16b80eb059d 0xa740018545023d))))) (q (q (q (q (w 0x3ac00342218a56 0x1cc24583f50602 0xfbc1fc84430a52 0x7dc0fc841e80e7) (w 0xa3c112825700e6 0xa6c110822902c2 0x3ae0a983bc80e7 0xfec204836d00e6)) (q (w 0x4540d2828f0206 0x111c20f407382c6 0xdb4075827307f2 0x1cc1fd83db0812) (w 0x6941478103022a 0x3ae299811e80e7 0xbe40b38363080d 0x4561fe81a50452))) (q (q (w 0x45412780770329 0xe9208ac409034a 0xc3c1e883ab01fe 0x6d407581a10886) (w 0x7a41c382990396 0xd5c13481170006 0xa3c081832106e6 0x69415783fb022a)) (q (w 0xada075c0730a26 0xdac19c834305d6 0x4dc18082ef0262 0x102408b84fb0396) (w 0xd3c135818507f6 0x3ac14a81f306e6 0xa3c08181a500e6 0x1cc28981a504d2)))) (q (q (q (w 0x3ae116840680e7 0x4cc2058347045d 0x110c075410386da 0x12da075c07301ee) (w 0xe2c1b483ad0222 0x8a401180810712 0xc84049811f0456 0x14ac14d829d0982)) (q (w 0x20607b80eb0006 0x2ec049c18107f9 0x148c040c0eb0102 0x10240f7809281d7) (w 0x206075829d0102 0x1dc049c46f0155 0x446096807281d7 0x144402a84d50149))) (q (q (w 0x1dc03981110176 0x59c19a40818102 0xb940cd411182c2 0x4560a9824f00b6) (w 0x4de23c837f0619 0x63c0c5800d0299 0x12e40df851c801b 0x7a40b384a1031e)) (q (w 0x47c178819282c7 0x1540b1840701ce 0x7a428a829f07be 0xc2028409025a) (w 0x3dc136827101da 0x39e040827300e6 0x6cc00683a30a6d 0x7a414f81110316)))))) (q (q (q (q (q (w 0x1cc00185070812 0x147c07382af0102 0x50409b400d8102 0xdb4188840702ce) (w 0x18a073c34f0642 0xebc08d831f0216 0x1014073851100aa 0x9ac1a78185051e)) (q (w 0xa54136827104e6 0x1c0ad801680c7 0xd8402a80a5010a 0x1dc05d8511025a) (w 0x34040807300c6 0x3604082250a42 0x40a00bc34101f1 0x2ba031c08104e6))) (q (q (w 0x18c20485150522 0x1cc00683fd025a 0x3611280810a42 0x18e19281b5023d) (w 0xa7a040c00d07d9 0x36c1be406380c6 0x2be191813a810b 0xdb41af8131045d)) (q (w 0x39e20483470102 0x2bc16281330109 0x20414e809500fa 0xbe4198408581ce) (w 0x43406c841b05c6 0x107c29483010276 0x25428c807f03b6 0xc0b6829d0a56)))) (q (q (q (w 0x36420240af8536 0xbe40a982bc81cf 0x1fc05782e701ce 0x2040398443012a) (w 0x124420540738812 0x101c042822900e6 0x1382006c00d01ea 0x1ce04a809b0016)) (q (w 0x784136827100c5 0x1022031c07304da 0x148400682730206 0xeba039c00d044a) (w 0x18c180826b069e 0xc040800d00e6 0x204060800d0a3e 0x6ac00b8148801b))) (q (q (w 0x4540e18197039e 0x5e0a9824f00b6 0x100a031c1670319 0x18c1fe4073801a) (w 0xfb415d8407027a 0xbe4091833d07f6 0x1fe03980b3034a 0xbe40a982e10659)) (q (w 0x1fc1258201034a 0x1fe112807306e2 0x7ea040c0d30835 0x11e420980858602) (w 0x1fc20684110312 0x41c06482aa815f 0x34c1f940b3849a 0x34c0a640b38166))))) (q (q (q (q (w 0x3740078383074e 0x6b40e2811701e2 0x59c0208063097e 0x2bc05980810006) (w 0x5a2007c07300fe 0x45c1a780af88e6 0x5a40db82268167 0x93406481d10556)) (q (w 0x39e1fd83ed0812 0x34606e80d10a85 0x6b42048117091e 0x59c1fd8063097e) (w 0x3c07382af0006 0x3e1fe807f00e6 0x39e20882130825 0x7140c480d30879))) (q (q (w 0x3c1b7816701ce 0x1032073c07300fe 0x104a040c0e70102 0x86a073c4110312) (w 0xbbc09e82b50682 0x110a078c1cb0316 0xfac06682a304d6 0x93407881db03da)) (q (w 0x79406840cd82ce 0x59c03184bf091e 0x18c06683f880c7 0xabc0018441022e) (w 0x68c1c780c4819b 0x13e429484fb0362 0x72418184a900c6 0x39c0668409022e)))) (q (q (q (w 0xabc1b7800d0006 0xedc07f83cc80c7 0x12a427d80c58362 0x33618181170a52) (w 0x18c206841d083e 0x3c1b78081055e 0x101c039807f05d6 0x6e405b82aa801f)) (q (w 0x18e1a7836f0376 0x14a425480c50651 0x13ac19440818606 0x2cc20583030922) (w 0x2ce1258409022e 0x10f2062c07f0811 0xdbc0628183019a 0xfec03f800f0166))) (q (q (w 0x45c05740b380e6 0x73419f824b0812 0x3c1fd80730166 0x204205400f80fe) (w 0x3c1b78409022e 0xfec03980b3055e 0xff2007c40700fe 0x1fe204840b0312)) (q (w 0x161b880050139 0x20628b84cd00b9 0x110c13582530541 0x9341b8839f07fa) (w 0x2040bb809e813b 0x89404e851700ba 0x2241ab8371001e 0x1cc007800507da))))))) (q (q (q (q (q (q (w 0x934031840a800b 0xbb202ec00500e6 0x7ec17f83010172 0x1741fc834f06de) (w 0x1fa02ec00500e6 0x119c08c406386ae 0x14ec0498071000e 0x934096806300b6)) (q (w 0x44c2544063801a 0x14a40b7837505e6 0xc0c10981d9058a 0x17403183ec80ff) (w 0x16039800f000a 0xdd202ec2c10451 0xb14161816f01ae 0x362040c35900c7))) (q (q (w 0xd6c02e82c702de 0x80c1ef405d8102 0xd741358139017a 0x1cc07b80ed00ba) (w 0x16202800f000a 0x3b41b7808500c5 0x1014039840b001e 0x3b403f840880bb)) (q (w 0x3c002805d080a 0x5e1728016800b 0xbf41a3827706c9 0x4cc1a7850906de) (w 0x17600280730816 0x832031c3710239 0xa8c0ed818b027a 0x9340b3844304d6)))) (q (q (q (w 0x5c006846707fa 0x5e007800500e6 0x44c1bf82f50951 0x1fe06f83750722) (w 0xb1200bc01707d9 0x14a40b6830300fe 0xc0c12a82c30606 0x18c076805d0812)) (q (w 0x5c007800500e6 0x340144005880e 0x8ca002c073000a 0x1232006c209047e) (w 0x844140400f8186 0x8f403e8096802f 0x6a41cf82068053 0x7340dc405d834e))) (q (q (w 0x82c1a8805d0402 0x18e001840080bb 0xa9403180b508d9 0x32c02e83fe80e7) (w 0x17603982a50542 0x26c00d803b03cd 0x141ff4073812a 0x26a040c40100ff)) (q (w 0x2f41ef40858036 0x1fe001807e8113 0xa2a049c34505a5 0x27611a823904ba) (w 0x27e1a282830aa1 0x1b6108808f00d9 0x2be1ce83cf05ed 0x2ce00180050841))))) (q (q (q (q (w 0x2205cc2890889 0xf1413d40098366 0x24e1418092818b 0x23403384d90471) (w 0x3361218209069a 0x25a068c2830945 0xdbc02e401d803a 0x6bc24f81aa80bb)) (q (w 0xab416840d9893a 0x39e13e84fe81bf 0xaaa078c075014d 0x8fc06c40cb8196) (w 0x2460be809081b3 0x133a07bc34d094d 0x7c0b940f980a2 0x4a2081c18b0322))) (q (q (w 0x14b2083c34d011e 0x54130410b80f6 0xdb417d40158436 0x4461b68566821b) (w 0x44e0aa84b30985 0xffa08ac107000d 0xd14068411980c6 0x46e057832481a3)) (q (w 0x19202ec27f00b9 0x1532032c0690202 0xa0c016406983c6 0x14212402d868a) (w 0x139406241018006 0x406080842c818b 0x732078c05101e1 0x33c1e6411d8416)))) (q (q (q (w 0x5ec02b84da8247 0x4a6124823500af 0x126c02e82a90355 0x4e60898196826f) (w 0x116a0a0c07b0895 0x2c61a982870162 0x5261a2828709fd 0x5362188003084d)) (q (w 0x12ba0a9c0e70355 0x914047849501ce 0x92c22b4155869a 0x58e002840082b7) (w 0x5fa059c0b30851 0x5410e416784de 0x904232401586a2 0x92c0fa82a282d3))) (q (q (w 0x5d4045411d823a 0x5b6128838c8117 0xdaa07fc0ff0951 0x24a0b7c343069e) (w 0x662049c09f0212 0xd14264409f848a 0x5ce274852c8213 0x82426384e9000d)) (q (w 0x5a40aa4175848a 0x118c26f415582ea 0x114c073815682d3 0x39e104823f0a4a) (w 0xdd20abc1f50541 0x7a41924025804a 0xdbc02e815682eb 0x10020abc2450506)))))) (q (q (q (q (q (w 0x11c1fd417780fe 0x13b400a84ae808f 0xe7200ac17b0412 0x100a087c13b021e) (w 0x1444201417d8a26 0x60e0aa83fe8303 0x1ce00180c100e5 0x1320c2c34d09f9)) (q (w 0x924045404d818e 0x15e12480568117 0xfea063c2db07f5 0xb7c1fd418985ba) (w 0x48609083fa831b 0xfea02ac05507f5 0x16c1fd405980b2 0x13e02783fa80b7))) (q (q (w 0xfea022c04507f5 0x4b41fd404b8096 0x38e07183fa825b 0xfea029c05307f5) (w 0x3cc1fd40e581ca 0x64607682e881e7 0x452076c0ed025d 0x27a08ac12d009e)) (q (w 0x12d400e412f8402 0xd34096853c803b 0x656072846a8327 0x65e11280f50201) (w 0x25a0ccc0050829 0x83a00fc01f0046 0xee2011c4e90162 0x11c40c040b1811a)))) (q (q (q (w 0x1e20cdc08d0176 0x5e409c4079809e 0x116c0ca4139831a 0xbe0e9802e832b) (w 0x9e013802b09bd 0xae0478105020d 0x23e07180c701bd 0x1c24a802f046d)) (q (w 0x11c02780a3022a 0x12b409e8218805f 0xa0c016832e8147 0x4b4058402d868a) (w 0x11c02780068163 0x13e0588118808f 0x116072804501e5 0xffc1f6807307f9))) (q (q (w 0x5da027c04f0806 0x14fa027c04f0126 0x6540034073825a 0x79a06fc06f00ea) (w 0x25404d800b0036 0x8940be83ed01cb 0x18c02781570162 0x51c159404f87fe)) (q (w 0x3ce063831a8163 0x6c005822503cd 0x2e060809b012a 0x6e0258053000d) (w 0xd3c1b581310a91 0x12e08b83870602 0x99406983050245 0x9ac14c840704c6))))) (q (q (q (q (w 0x7a41c3832b0096 0x10241fe8345022e 0x4ea025c04f0806 0x23402781290956) (w 0x14e04681290302 0x15c02f819102bd 0x66c28881270142 0x14c14481ab07b6)) (q (w 0x924027808d0292 0xcc0f3404b8096 0x5f401c809b012a 0x13c025800307da) (w 0xc20084030812 0xdf2019c0630126 0xcc2a4813101d2 0x135a019c08d009e))) (q (q (w 0x146c1f6403982fa 0x100c0278033022e 0xc20080930812 0x12e0c381f08067) (w 0xffa027c36f026d 0x14e13c80338066 0x14a02bc0db02a1 0x121c084405f89e2)) (q (w 0x26029800902c2 0x96c0048165023d 0x17e02f83ec8013 0x13b405c80150465) (w 0x561208209068a 0x286029806707d9 0xe61fb803907dd 0x23401380770155)))) (q (q (q (w 0x14c0668243025a 0x9ac01c8027868a 0x9e01383f10142 0x101c26b80090709) (w 0x304029821507fa 0x87a004c0270812 0x2420480c104d6 0x12ca004c403004e)) (q (w 0x54004402789d2 0xd14088400980a6 0x340ea82d2802b 0xd14004823f005a) (w 0x12c2016c0530412 0xb41208345004e 0x12e408f402780a6 0x38c259837c805b))) (q (q (w 0x101201cc0270266 0x8541e981eb005a 0x192016c0c100a6 0xb41f08065816a) (w 0x6ac102825904c2 0x4f40ac80130022 0x3cc22f807b097a 0xe41a78515004e)) (q (w 0x100c02982090142 0xfa40328260805b 0x4401f81ab040a 0x12f409e81590026) (w 0x107401c834f00f6 0x117c104802d086e 0x4602980a1004e 0x4418c813302dd))))))))) (q (q (q (q (q (q (w 0x12ba008c093004e 0x13a4011845b08ca 0x90411980138482 0x4600a80108047) (w 0x122402081610051 0x2841a283fd0412 0x8c204801100a6 0x100c0298209068a)) (q (w 0x76c1514015802a 0x10404c84bf0176 0x1f411f80110142 0xd14006816101a2) (w 0x5541fe801500a6 0x1412006c053002a 0x42a008c1330462 0x4410e80158122))) (q (q (w 0x824086800901c6 0xa1c0d5828300a6 0x17a004c00d0512 0xa0c201800903ee) (w 0x461fe8009801a 0x25403e80130471 0x90402f8209068a 0x5a2008c0530022)) (q (w 0x4c22b817303fa 0xff41ef8241029e 0xa1c0d58345017e 0x14c02f80110512) (w 0xa0c2018009001a 0x362058009801a 0x5b2008c0e30325 0x4e13a806907ba)))) (q (q (q (w 0x8e096808d0149 0x5b2009c0130019 0x1a41ee829d03ba 0xffc0068013004f) (w 0x38c092401387fa 0xd340968491080e 0x8a014c2930812 0x4b402a804d00d6)) (q (w 0x484096808d008a 0x30c05d802907be 0x34147817d042e 0xd72009c3ff0026) (w 0xc1c0914023830a 0x99415781cb09f6 0x3410b81e904c6 0x75c1fe84090026))) (q (q (w 0xac00340298026 0xa4c08781de8057 0x33c24b402d84ea 0xb41ad826504c6) (w 0x3c1ef4039842e 0xe641ea81fe801f 0xfe016826504c6 0xe5c0a2803706f1)) (q (w 0xd6c0e3818b031e 0x9c14b803f019e 0x4c01c8217005a 0xff400680290642) (w 0xdc405b80d8804f 0x8ec0a9402988ba 0x1c4023402d848a 0x38c06382cc806f))))) (q (q (q (q (w 0x40a01cc34b055a 0x59c13a83a90366 0xf4c09584d702fe 0x102c20480c103d2) (w 0x5d40da8166807f 0x30418183d309ae 0x100c01f840b0812 0x9c1ff403f87da)) (q (w 0xcc0048162804f 0x242004033807e 0x5600a845c807f 0xce019823f080e) (w 0x101415680c70571 0x864203813d0286 0xce200803307fe 0x123c2a3802101c1))) (q (q (w 0x860198117019e 0x26c01a803b08f9 0xd607e80fe8067 0x9616180250589) (w 0x102c01080350606 0x5ac06e82c88077 0x10401a83b48083 0xec010840b0606)) (q (w 0x86204807f007e 0xfb200ac23f0029 0x12cc07340218042 0x100201ac34d0692) (w 0x14c4202403b801a 0x944019403f87fe 0x15b401f40338182 0xa41ff8219027a)))) (q (q (q (w 0xcc20080210806 0xf92010c3ed00fe 0xf841f183e70596 0x2bc025832a8053) (w 0x20c04280948067 0x5fc01fc381012a 0x7d404f40418182 0x106c219818d037a)) (q (w 0x106a022c0390856 0x114014803900b2 0x105400a84188053 0x5e407182ce802b) (w 0xe62008015031a 0x3141ae81350561 0xe410c80b103e2 0xc1c01f80bd0052))) (q (q (w 0x5201cc4070602 0x474214401588be 0xffc00a84170856 0x6740e0811a808b) (w 0x9ac02284e504f6 0xffc00a8400808b 0x13941338216802b 0x9ac02280150162)) (q (w 0xe401f80bb06b6 0xe6c1dd83c30792 0xec0208407073a 0x30407240158042) (w 0x164044809a8073 0x6f40fa809f0062 0x10742178437031a 0x4bc24a801a807f)))))) (q (q (q (q (q (w 0x5e40c48403048a 0x101c200803f07fa 0x5600a80210072 0x5200dc08f0845) (w 0x841fe4015832e 0x25c01881388073 0xc6261807d0482 0x139413383a3077d)) (q (w 0xc041ad81b30296 0xa406a82170432 0x94406b80c10036 0xc42938225080e) (w 0x54203803902f2 0x56112803b0042 0x6e08080f50801 0x44c10d4015802a))) (q (q (w 0x3ba014c2090482 0x1582018c0150182 0x34c019819d033e 0xf408b839b0762) (w 0x7d41b880ca807f 0xf7c2048245037a 0xf41ff803f0806 0x101c01c80310052)) (q (w 0x52014c0150042 0x5600d8029019e 0x532005c00b02ed 0x74163401b80a6) (w 0xc240b8401d803e 0xea400080250a1e 0x61b483910736 0xe6c000801d06cd)))) (q (q (q (w 0x79c02180968003 0x94405e80d5003a 0x8400a82250002 0x504015400182ee) (w 0x904104834d098e 0x106a00ec4190842 0x60c0698415006a 0x6c4019401d803a)) (q (w 0x45c18184a90652 0xdc40518404803f 0xe6c1d8801f0812 0x7401e80cf0806) (w 0x66420b401d81a6 0x18c00e8080803f 0x2c00080ed003a 0x109a000c021002a))) (q (q (w 0x2420f843902aa 0xecc05b815a802b 0xdbc02781f50542 0x14125843100ba) (w 0x5400d80b3003e 0x54001803a802b 0xfb4010800b0002 0x101c20080110003)) (q (w 0xc1ff80050017 0xdc05640038016 0xa002c0010152 0x13c40004003857e) (w 0x91c201400b82ee 0x16c06f80aa8023 0x4046812d0492 0xbc075401582ee))))) (q (q (q (q (w 0x4c121800500f2 0x4046812d0006 0x5c023400582ee 0x4046834d0006) (w 0x14201400382ee 0x119c0394013802a 0x5dc00080130006 0x140088015000a)) (q (w 0xe0bb8001002a 0x161218249004d 0x24000815d0515 0xd34046820908a6) (w 0xffa008c00100ce 0x274045813d0432 0xd34004817b0027 0xa00ac001011a))) (q (q (w 0x184148400f801e 0x144007c0a7001e 0xa2c12f806d000e 0xd3400480f708a6) (w 0x4400a8001011a 0x84407c800e802b 0x3e000808d002a 0x1d422d8013000d)) (q (w 0x3c004800100de 0x44000808d069a 0x262018011004e 0x100c00480050001) (w 0x261eb8002800b 0xe8420384910811 0x13cc003826b010e 0x29c016804901e2)))) (q (q (w 0x404680c9048e 0x15a007c005069a 0x3142048023022e 0x4f409f85550ada) (w 0xffc2028219042e 0x3ec06983c107fa 0x23414780cf0012 0x3c00182250002)) (w 0xe006800508ba 0x1d400380190011 0x1004000800300de 0xb078e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2493626 : (runProg 5 (evenMask 217) (s2493626,get4 s2493626 0) p2493626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h10 h14 h15 h28 h44 h52 h58 h59 h60 h62 h64 h79 h94 h110 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u126 := (R (R (R Z3979 u15 15) u62 62) u79 79)
  have u93 := (R u126 (R u94 (R u78 Z1536 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1542 78) 94) 126)
  have u90 := (R u126 (R u94 (R u78 Z1545 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1546 78) 94) 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u26 := (R (R (R Z3964 u15 15) u79 79) u90 90)
  have u32 := (R (R (R Z3966 u15 15) u79 79) u96 96)
  have u87 := (R (R (R (R u85 (R (R Z1075 u69 69) u81 81) 85) u86 86) u93 93) u117 117)
  have u23 := (R u87 Z1129 87)
  have u25 := (R (R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58) u154 154)
  have u18 := (R (R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58) u154 154)
  have u61 := (R u57 (R u25 Z2925 25) 57)
  have u49 := (R u57 (R u25 Z2927 25) 57)
  have u41 := (R u57 (R u25 Z2928 25) 57)
  have u82 := (R u18 Z883 18)
  have u89 := (R u25 Z1235 25)
  have u27 := (R u57 (R u26 (R u25 Z1239 25) 26) 57)
  have u29 := (R u57 (R u26 (R u25 Z1242 25) 26) 57)
  have u9 := (R u57 (R u26 (R u25 Z1245 25) 26) 57)
  have u91 := (R (R (R Z3965 u15 15) u27 27) u79 79)
  have good : Claims4 f s2493626 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z2054,(R (R Z3971 u15 15) u79 79),(R u1 Z3 1)⟩,⟨(R (R (R Z533 u9 9) u15 15) u27 27),Z2413,(R (R (R Z533 u9 9) u15 15) u27 27),(R (R (R Z533 u9 9) u15 15) u27 27)⟩,⟨(R u87 (R u85 Z1158 85) 87),Z2806,(R u87 (R u85 Z1158 85) 87),(R u87 (R u85 Z1158 85) 87)⟩,⟨(R Z1815 u97 97),Z3326,(R Z1815 u97 97),(R Z1815 u97 97)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z2168 u110 110) u122 122),Z4115,(R u1 Z102 1)⟩,⟨Z605,(R Z2482 u110 110),Z605,Z605⟩,⟨Z1227,Z2859,Z1227,Z1227⟩,⟨(R u37 Z1879 37),Z3632,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩,⟨⟨Z161,Z2251,Z4164,Z161⟩,⟨(R u32 Z796 32),Z2613,(R u32 Z796 32),(R u32 Z796 32)⟩,⟨Z1724,(R u121 Z2942 121),Z1724,Z1724⟩,⟨(R u37 Z1960 37),Z3746,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨Z353,(R Z2325 u110 110),Z353,Z353⟩,⟨(R (R (R Z962 u17 17) u23 23) u27 27),Z2685,(R (R (R Z962 u17 17) u23 23) u27 27),(R (R (R Z962 u17 17) u23 23) u27 27)⟩,⟨Z1765,Z3258,Z1765,Z1765⟩,⟨Z2019,Z3906,Z2019,Z2019⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z2093 121),(R (R Z3977 u15 15) u79 79),Z35⟩,⟨(R u91 Z546 91),Z2425,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u87 (R u85 Z1170 85) 87),Z2823,(R u87 (R u85 Z1170 85) 87),(R u87 (R u85 Z1170 85) 87)⟩,⟨Z1822,Z3424,Z1822,Z1822⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z4124,(R u65 Z117 65)⟩,⟨Z614,Z2486,Z614,Z614⟩,⟨(R u91 (R Z1391 u89 89) 91),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R u101 Z1895 101),Z3649,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z176,Z2258,Z176,Z176⟩,⟨(R u78 Z816 78),(R (R (R Z2619 u52 52) u59 59) u179 179),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1732,(R u121 Z3039 121),Z1732,Z1732⟩,⟨(R u37 Z1971 37),Z3757,(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩,⟨⟨Z405,(R (R Z2354 u14 14) u62 62),Z405,Z405⟩,⟨(R u91 (R u87 Z980 87) 91),(R Z2695 u124 124),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1774,Z3262,Z1774,Z1774⟩,⟨Z2028,Z3914,Z2028,Z2028⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z2106 121),Z4030,(R u65 Z65 65)⟩,⟨(R u91 Z558 91),Z2437,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u32 Z1196 32),Z2837,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R (R (R Z1844 u44 44) u52 52) u164 164),Z3500,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z1844 u44 44) u52 52) u164 164)⟩⟩,⟨⟨Z141,Z2203,Z4132,Z141⟩,⟨(R u78 Z651 78),(R u18 Z2560 18),(R u78 Z651 78),(R u78 Z651 78)⟩,⟨Z1553,Z2908,Z1553,Z1553⟩,⟨(R u37 Z1908 37),Z3666,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨Z182,Z2267,Z182,Z182⟩,⟨(R u26 (R u18 Z897 18) 26),Z2644,(R u26 (R u18 Z897 18) 26),(R u26 (R u18 Z897 18) 26)⟩,⟨Z1750,(R u126 (R u121 Z3137 121) 126),Z1750,Z1750⟩,⟨(R u101 Z1986 101),Z3820,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨Z489,Z2387,Z489,Z489⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2765,(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R Z1787 u33 33),(R u126 Z3304 126),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2033,Z3931,Z2033,Z2033⟩⟩⟩,⟨⟨⟨Z88,(R (R (R (R (R Z2141 u10 10) u41 41) u44 44) u58 58) u170 170),Z4105,Z88⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u32 Z1202 32),Z2849,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1869,Z3522,Z1869,Z1869⟩⟩,⟨⟨Z155,Z2220,Z4140,Z155⟩,⟨(R (R u78 Z719 78) u110 110),(R (R Z2591 u82 82) u122 122),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),(R u121 Z2936 121),(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160)⟩,⟨(R u101 Z1934 101),Z3694,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z186,Z2276,Z186,Z186⟩,⟨(R u26 (R u18 Z903 18) 26),Z2676,(R u26 (R u18 Z903 18) 26),(R u26 (R u18 Z903 18) 26)⟩,⟨Z1756,Z3231,Z1756,Z1756⟩,⟨Z2009,Z3854,Z2009,Z2009⟩⟩,⟨⟨Z500,Z2399,Z500,Z500⟩,⟨Z1040,(R u126 Z2790 126),Z1040,Z1040⟩,⟨Z1799,Z3321,Z1799,Z1799⟩,⟨Z2047,Z3939,Z2047,Z2047⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z2057,(R (R Z3972 u15 15) u79 79),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R (R Z538 u9 9) u15 15) u27 27),Z2414,(R (R (R Z538 u9 9) u15 15) u27 27),(R (R (R Z538 u9 9) u15 15) u27 27)⟩,⟨(R u87 (R u85 Z1159 85) 87),Z2811,(R u87 (R u85 Z1159 85) 87),(R u87 (R u85 Z1159 85) 87)⟩,⟨(R Z1817 u97 97),Z3327,(R Z1817 u97 97),(R Z1817 u97 97)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z2169 u110 110) u122 122),Z4116,(R u1 Z103 1)⟩,⟨Z609,(R Z2483 u110 110),Z609,Z609⟩,⟨(R u91 (R Z1388 u89 89) 91),Z2869,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3635,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨Z164,Z2253,Z164,Z164⟩,⟨(R u32 Z797 32),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),(R u32 Z797 32),(R u32 Z797 32)⟩,⟨Z1726,(R u121 Z3036 121),Z1726,Z1726⟩,⟨(R u37 Z1961 37),Z3749,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨Z400,Z2330,Z400,Z400⟩,⟨(R u87 Z969 87),Z2686,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1770,Z3259,Z1770,Z1770⟩,⟨Z2022,Z3908,Z2022,Z2022⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R u121 Z2096 121),(R (R Z3980 u15 15) u79 79),(R u18 (R u1 Z38 1) 18)⟩,⟨Z547,(R Z2432 u79 79),Z547,Z547⟩,⟨(R u87 (R u85 Z1171 85) 87),(R (R Z2829 u23 23) u53 53),(R u87 (R u85 Z1171 85) 87),(R u87 (R u85 Z1171 85) 87)⟩,⟨(R (R (R Z1839 u44 44) u52 52) u164 164),Z3427,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z1839 u44 44) u52 52) u164 164)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z4125,(R u65 Z118 65)⟩,⟨Z615,(R Z2487 u110 110),Z615,Z615⟩,⟨(R u91 (R Z1393 u89 89) 91),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3661,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨Z177,Z2260,Z177,Z177⟩,⟨(R u78 Z818 78),Z2641,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R Z1735 u33 33),(R u121 (R u91 Z3040 91) 121),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u37 Z1972 37),Z3811,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨(R u65 Z437 65),Z2382,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z982 91),(R Z2698 u124 124),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1775,Z3263,Z1775,Z1775⟩,⟨Z2029,Z3917,Z2029,Z2029⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u121 Z2109 121),Z4033,(R u65 Z68 65)⟩,⟨Z565,Z2439,Z565,Z565⟩,⟨(R u32 Z1197 32),Z2840,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1865,Z3501,Z1865,Z1865⟩⟩,⟨⟨Z149,Z2217,Z4133,Z149⟩,⟨(R (R (R Z670 u69 69) u79 79) u93 93),(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178),(R (R (R Z670 u69 69) u79 79) u93 93),(R (R (R Z670 u69 69) u79 79) u93 93)⟩,⟨(R u91 (R u87 Z1597 87) 91),Z2909,(R u91 (R u87 Z1597 87) 91),(R u91 (R u87 Z1597 87) 91)⟩,⟨(R u37 Z1910 37),Z3668,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨Z183,(R Z2270 u124 124),Z183,Z183⟩,⟨(R u26 (R u18 Z898 18) 26),Z2645,(R u26 (R u18 Z898 18) 26),(R u26 (R u18 Z898 18) 26)⟩,⟨Z1752,(R u121 Z3143 121),Z1752,Z1752⟩,⟨(R u101 Z1995 101),Z3823,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨(R u78 Z492 78),Z2388,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1036 u82 82),Z2766,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z1791 u33 33),(R (R Z3315 u96 96) u124 124),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2034,Z3932,Z2034,Z2034⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z2164 u110 110) u122 122),Z4106,(R u1 Z90 1)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R u87 Z1214 87),(R u87 Z2850 87),(R u87 Z1214 87),(R u87 Z1214 87)⟩,⟨Z1870,Z3524,Z1870,Z1870⟩⟩,⟨⟨Z156,Z2221,Z4144,Z156⟩,⟨Z777,(R (R Z2592 u82 82) u122 122),Z777,Z777⟩,⟨(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),(R u121 Z2937 121),(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160)⟩,⟨(R u101 Z1937 101),Z3696,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z187,(R u37 Z2278 37),Z187,Z187⟩,⟨Z936,Z2677,Z936,Z936⟩,⟨Z1758,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z1758,Z1758⟩,⟨Z2011,Z3866,Z2011,Z2011⟩⟩,⟨⟨(R u78 Z503 78),(R Z2404 u15 15),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u23 23) u29 29) u53 53),(R u126 Z2793 126),(R (R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u23 23) u29 29) u53 53),(R (R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u23 23) u29 29) u53 53)⟩,⟨Z1800,Z3322,Z1800,Z1800⟩,⟨Z2048,(R (R Z3963 u15 15) u79 79),Z2048,Z2048⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2058,(R (R Z3973 u15 15) u79 79),(R u65 Z19 65)⟩,⟨(R u91 Z541 91),Z2416,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u87 (R u85 Z1166 85) 87),Z2812,(R u87 (R u85 Z1166 85) 87),(R u87 (R u85 Z1166 85) 87)⟩,⟨Z1818,Z3328,Z1818,Z1818⟩⟩,⟨⟨(R u1 Z104 1),Z2170,Z4117,(R u1 Z104 1)⟩,⟨Z612,(R Z2484 u110 110),Z612,Z612⟩,⟨(R u91 (R Z1389 u89 89) 91),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R u101 Z1889 101),Z3637,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z173,Z2254,Z173,Z173⟩,⟨(R (R Z799 u14 14) u15 15),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),(R (R Z799 u14 14) u15 15),(R (R Z799 u14 14) u15 15)⟩,⟨Z1727,(R u121 Z3037 121),Z1727,Z1727⟩,⟨(R u37 Z1969 37),Z3752,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨Z401,Z2340,Z401,Z401⟩,⟨(R u91 Z970 91),Z2689,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1771,Z3260,Z1771,Z1771⟩,⟨Z2023,Z3910,Z2023,Z2023⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z2100 121),Z4022,(R u1 Z39 1)⟩,⟨(R u91 Z548 91),(R Z2434 u79 79),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1182,(R (R Z2830 u23 23) u53 53),Z1182,Z1182⟩,⟨(R (R (R Z1842 u44 44) u52 52) u164 164),Z3428,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z1842 u44 44) u52 52) u164 164)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z4126,(R u65 Z129 65)⟩,⟨Z616,(R u121 Z2516 121),Z616,Z616⟩,⟨(R u91 Z1428 91),Z2906,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z1906 37),Z3663,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨Z178,Z2262,Z178,Z178⟩,⟨Z821,Z2642,Z821,Z821⟩,⟨(R Z1737 u33 33),(R u121 (R u91 Z3041 91) 121),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R Z1983 u167 167),Z3816,(R Z1983 u167 167),(R Z1983 u167 167)⟩⟩,⟨⟨(R Z455 u89 89),Z2383,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z989,(R Z2699 u124 124),Z989,Z989⟩,⟨Z1782,(R u126 Z3292 126),Z1782,Z1782⟩,⟨Z2030,(R (R Z3919 u15 15) u79 79),Z2030,Z2030⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2117,Z4103,(R u65 Z70 65)⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z2444,(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R u32 Z1199 32),(R u87 Z2841 87),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z1866,Z3519,Z1866,Z1866⟩⟩,⟨⟨Z150,Z2218,Z4134,Z150⟩,⟨(R u94 (R u78 Z700 78) 94),(R Z2588 u122 122),(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨(R u32 Z1614 32),Z2910,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u37 Z1913 37),Z3670,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨Z184,(R Z2272 u124 124),Z184,Z184⟩,⟨(R u26 (R u18 Z900 18) 26),Z2646,(R u26 (R u18 Z900 18) 26),(R u26 (R u18 Z900 18) 26)⟩,⟨Z1753,(R u126 (R (R Z3205 u110 110) u122 122) 126),Z1753,Z1753⟩,⟨(R u101 Z1996 101),Z3824,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R u78 Z496 78),Z2390,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1038 u82 82),Z2769,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1796,Z3317,Z1796,Z1796⟩,⟨Z2042,Z3933,Z2042,Z2042⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z2166 u110 110) u122 122),Z4110,(R u1 Z91 1)⟩,⟨Z596,(R (R (R Z2460 u44 44) u64 64) u176 176),Z596,Z596⟩,⟨(R u87 Z1215 87),(R u87 Z2851 87),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u37 Z1873 37),Z3525,(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩,⟨⟨Z158,Z2222,Z4147,Z158⟩,⟨(R u32 Z794 32),(R (R Z2593 u82 82) u122 122),(R u32 Z794 32),(R u32 Z794 32)⟩,⟨Z1712,(R u121 Z2939 121),Z1712,Z1712⟩,⟨(R Z1957 u110 110),Z3742,(R Z1957 u110 110),(R Z1957 u110 110)⟩⟩,⟨⟨(R u78 Z284 78),(R u101 Z2313 101),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z946,Z2680,Z946,Z946⟩,⟨(R Z1761 u97 97),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2016,Z3868,Z2016,Z2016⟩⟩,⟨⟨Z512,Z2409,Z512,Z512⟩,⟨(R u21 (R u18 Z1077 18) 21),(R u126 Z2796 126),(R u21 (R u18 Z1077 18) 21),(R u21 (R u18 Z1077 18) 21)⟩,⟨Z1811,Z3323,Z1811,Z1811⟩,⟨Z2050,(R (R Z3969 u15 15) u79 79),Z2050,Z2050⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z2060,(R (R Z3974 u15 15) u79 79),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z542,Z2420,Z542,Z542⟩,⟨(R u87 (R u85 Z1169 85) 87),Z2814,(R u87 (R u85 Z1169 85) 87),(R u87 (R u85 Z1169 85) 87)⟩,⟨Z1819,Z3351,Z1819,Z1819⟩⟩,⟨⟨(R u65 Z116 65),Z2188,Z4123,(R u65 Z116 65)⟩,⟨Z613,(R Z2485 u110 110),Z613,Z613⟩,⟨(R u91 (R Z1390 u89 89) 91),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R u101 Z1891 101),Z3641,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z175,Z2256,Z175,Z175⟩,⟨(R u78 Z814 78),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1729,(R u121 (R u91 Z3038 91) 121),Z1729,Z1729⟩,⟨(R u37 Z1970 37),Z3756,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨Z404,(R (R Z2353 u14 14) u62 62),Z404,Z404⟩,⟨(R u91 Z971 91),Z2692,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1773,Z3261,Z1773,Z1773⟩,⟨Z2025,Z3911,Z2025,Z2025⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R u121 Z2102 121),Z4027,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u91 Z554 91),Z2435,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u32 Z1193 32),(R (R Z2832 u23 23) u53 53),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R (R Z1843 u44 44) u52 52) u164 164),Z3475,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z1843 u44 44) u52 52) u164 164)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z2195 u44 44) u59 59) u171 171),Z4129,(R u65 Z130 65)⟩,⟨Z617,Z2541,Z617,Z617⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),Z2907,(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨(R u37 Z1907 37),Z3665,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨Z181,Z2264,Z181,Z181⟩,⟨(R u26 (R u18 Z894 18) 26),Z2643,(R u26 (R u18 Z894 18) 26),(R u26 (R u18 Z894 18) 26)⟩,⟨Z1749,(R u126 (R u121 Z3132 121) 126),Z1749,Z1749⟩,⟨(R u101 Z1985 101),Z3817,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨(R u78 Z486 78),Z2385,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u18 Z1001 18),Z2753,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1785,(R u126 Z3293 126),Z1785,Z1785⟩,⟨Z2031,Z3928,Z2031,Z2031⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R (R (R (R Z2140 u10 10) u41 41) u44 44) u58 58) u170 170),Z4104,(R Z87 u82 82)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z2450,(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R u32 Z1200 32),(R u87 Z2842 87),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1868,Z3521,Z1868,Z1868⟩⟩,⟨⟨Z151,Z2219,Z4137,Z151⟩,⟨(R u94 (R u78 Z709 78) 94),(R (R Z2589 u82 82) u122 122),(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),(R u121 Z2935 121),(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160)⟩,⟨(R u101 Z1932 101),Z3692,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z185,(R Z2274 u124 124),Z185,Z185⟩,⟨(R u26 (R u18 Z901 18) 26),Z2674,(R u26 (R u18 Z901 18) 26),(R u26 (R u18 Z901 18) 26)⟩,⟨Z1755,Z3211,Z1755,Z1755⟩,⟨(R u101 Z1998 101),Z3825,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩,⟨⟨(R u78 Z498 78),Z2394,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1039 u82 82),(R (R Z2778 u53 53) u62 62),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1798,Z3318,Z1798,Z1798⟩,⟨Z2045,Z3936,Z2045,Z2045⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z2167 u122 122),Z4113,(R u1 Z92 1)⟩,⟨Z603,(R (R (R Z2461 u44 44) u64 64) u176 176),Z603,Z603⟩,⟨(R u87 Z1218 87),(R u87 Z2852 87),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u37 Z1875 37),Z3613,(R u37 Z1875 37),(R u37 Z1875 37)⟩⟩,⟨⟨Z159,Z2250,Z4153,Z159⟩,⟨Z795,Z2594,Z795,Z795⟩,⟨Z1723,(R u121 Z2940 121),Z1723,Z1723⟩,⟨(R u37 Z1959 37),Z3745,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨(R u78 Z288 78),(R u101 Z2317 101),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R (R Z957 u17 17) u23 23) u27 27),Z2683,(R (R (R Z957 u17 17) u23 23) u27 27),(R (R (R Z957 u17 17) u23 23) u27 27)⟩,⟨(R Z1763 u97 97),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2017,(R (R Z3897 u15 15) u79 79),Z2017,Z2017⟩⟩,⟨⟨Z521,Z2411,Z521,Z521⟩,⟨(R u21 (R u18 Z1083 18) 21),(R (R Z2802 u86 86) u117 117),(R u21 (R u18 Z1083 18) 21),(R u21 (R u18 Z1083 18) 21)⟩,⟨(R Z1814 u97 97),Z3325,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2051,(R (R Z3970 u15 15) u79 79),Z2051,Z2051⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2493626 ok2493626)
