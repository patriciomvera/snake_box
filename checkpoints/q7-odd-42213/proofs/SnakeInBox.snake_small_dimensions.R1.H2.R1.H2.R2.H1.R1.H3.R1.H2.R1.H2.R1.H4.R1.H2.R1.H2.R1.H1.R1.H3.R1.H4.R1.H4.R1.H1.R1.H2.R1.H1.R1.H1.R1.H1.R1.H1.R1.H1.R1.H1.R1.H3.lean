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
private def s2696955 : Store4 := (node (node (node (node (node (lf 57349) (lf 12953559213) (lf 2080894) (lf 57349)) (node (lf 10268893331) (lf 1827015) (lf 10268893331) (lf 10268893331)) (node (lf 127004935774343) (lf 16175177957) (lf 127004935774343) (lf 127004935774343)) (node (lf 132503030849705) (lf 3318163) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 4765048839) (lf 106115691405495) (lf 139653412798566) (lf 4765048839)) (node (lf 7969822190145161576596) (lf 135254830153878) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8560118009301034107016) (lf 16040911023) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12282388627) (lf 3309863) (lf 12282388627) (lf 12282388627))) (node (node (lf 92919001325703) (lf 9445602264933595545760) (lf 92919001325703) (lf 92919001325703)) (node (lf 1351717) (lf 7248584740) (lf 1351717) (lf 1351717)) (node (lf 15906218149) (lf 137455464104114) (lf 15906218149) (lf 15906218149)) (node (lf 7010591510958326464662) (lf 3195211) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 7674566190327676371080) (lf 15503777927) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1026915284316102788) (lf 9076870067985174806694) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1450033) (lf 140203773386943) (lf 1450033) (lf 1450033)) (node (lf 864792845495992488) (lf 83572547584016) (lf 864792845495992488) (lf 864792845495992488)))) (node (node (node (lf 2483101701) (lf 12685058221) (lf 139650191573046) (lf 2483101701)) (node (lf 12282159251) (lf 1712209) (lf 12282159251) (lf 12282159251)) (node (lf 26940786663461) (lf 1957999) (lf 26940786663461) (lf 26940786663461)) (node (lf 97318390276241) (lf 3227913) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 11208351879) (lf 140200686117039) (lf 11208351879) (lf 11208351879)) (node (lf 12483518610) (lf 14564262040) (lf 12483518610) (lf 12483518610)) (node (lf 1532077) (lf 62129789829168) (lf 1532077) (lf 1532077)) (node (lf 434212) (lf 3260715) (lf 434212) (lf 434212))) (node (node (lf 110510650499205) (lf 630857) (lf 110510650499205) (lf 110510650499205)) (node (lf 55528088969221) (lf 129757741858980) (lf 55528088969221) (lf 55528088969221)) (node (lf 7449485359) (lf 2023655) (lf 7449485359) (lf 7449485359)) (node (lf 9076653869361651826838) (lf 3211615) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 10403111059) (lf 1044953874766045382) (lf 10403111059) (lf 10403111059)) (node (lf 25841275035655) (lf 132506789404873) (lf 25841275035655) (lf 25841275035655)) (node (lf 62126769446959) (lf 9408965512754617893054) (lf 62126769446959) (lf 62126769446959)) (node (lf 12819341499) (lf 109960827043856) (lf 12819341499) (lf 12819341499)))) (node (node (node (lf 11074084997) (lf 35738356244535) (lf 125357748158536) (lf 11074084997)) (node (lf 1677901832) (lf 7583965257) (lf 1677901832) (lf 1677901832)) (node (lf 26391030841352) (lf 69826438291503) (lf 26391030841352) (lf 26391030841352)) (node (lf 106114751733905) (lf 3293463) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 40134925950983) (lf 35738356260897) (lf 40134925950983) (lf 40134925950983)) (node (lf 2214797329) (lf 6376005665) (lf 2214797329) (lf 2214797329)) (node (lf 7315267629) (lf 9445818464107209818288) (lf 7315267629) (lf 7315267629)) (node (lf 828761849185206420) (lf 3244337) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 92919001391241) (lf 827397) (lf 92919001391241) (lf 92919001391241)) (node (lf 99517413531813) (lf 7382818854) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228243471) (lf 2056379) (lf 4228243471) (lf 4228243471)) (node (lf 101717107974297) (lf 3260781) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 10268876933) (lf 8560262142083443769480) (lf 10268876933) (lf 10268876933)) (node (lf 30239724199943) (lf 128108474212521) (lf 30239724199943) (lf 30239724199943)) (node (lf 62126769446957) (lf 17248952513) (lf 62126769446957) (lf 62126769446957)) (node (lf 1423172670715281452) (lf 1376296) (lf 1423172670715281452) (lf 1423172670715281452)))) (node (node (node (lf 2617319431) (lf 69823350956079) (lf 126459138850916) (lf 2617319431)) (node (lf 119309428007063) (lf 14027399313) (lf 119309428007063) (lf 119309428007063)) (node (lf 6789194545579406164104) (lf 17114734831) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12282405043) (lf 3195173) (lf 12282405043) (lf 12282405043))) (node (node (lf 40134926082057) (lf 35738289045536) (lf 40134926082057) (lf 40134926082057)) (node (lf 10805780625) (lf 655392) (lf 10805780625) (lf 10805780625)) (node (lf 11879686309) (lf 2023603) (lf 11879686309) (lf 11879686309)) (node (lf 4161200166) (lf 3277119) (lf 4161200166) (lf 4161200166))) (node (node (lf 9731940485) (lf 15503794375) (lf 9731940485) (lf 9731940485)) (node (lf 125906229469349) (lf 9076870068535266394278) (lf 125906229469349) (lf 125906229469349)) (node (lf 11879702671) (lf 8523726942) (lf 11879702671) (lf 11879702671)) (node (lf 106115288703145) (lf 3342703) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 1237015) (lf 1712327) (lf 1237015) (lf 1237015)) (node (lf 100617059377319) (lf 1941613) (lf 100617059377319) (lf 100617059377319)) (node (lf 62126769446929) (lf 3227907) (lf 62126769446929) (lf 62126769446929)) (node (lf 12685107381) (lf 1638472) (lf 12685107381) (lf 12685107381))))) (node (node (node (node (lf 17314136068) (lf 12953559213) (lf 109963377180726) (lf 17314136068)) (node (lf 100615582834823) (lf 1958087) (lf 100615582834823) (lf 100615582834823)) (node (lf 819750800968704134) (lf 16175177901) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 106114751783057) (lf 3326211) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 10134560903) (lf 140200686117051) (lf 139654083887216) (lf 10134560903)) (node (lf 7969822186296669536392) (lf 135254427353238) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 385069) (lf 1974385) (lf 385069) (lf 385069)) (node (lf 1482805) (lf 3326247) (lf 1482805) (lf 1482805))) (node (node (lf 110511187370119) (lf 9445602264933595480224) (lf 110511187370119) (lf 110511187370119)) (node (lf 29140078370853) (lf 129757943210210) (lf 29140078370853) (lf 29140078370853)) (node (lf 8707709976289488437388) (lf 17114783975) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9076653869361651925158) (lf 3244363) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 7674638256168252850312) (lf 1646665) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1026919682631049348) (lf 132506789404901) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 35737416622121) (lf 9445881521099734106334) (lf 35737416622121) (lf 35737416622121)) (node (lf 864792845495992472) (lf 1179664) (lf 864792845495992472) (lf 864792845495992472)))) (node (node (node (lf 73733) (lf 1548469) (lf 125357211287616) (lf 73733)) (node (lf 12282159239) (lf 5436448841) (lf 12282159239) (lf 12282159239)) (node (lf 26940786663433) (lf 69826572574823) (lf 26940786663433) (lf 26940786663433)) (node (lf 132503030833321) (lf 3211543) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 13356032135) (lf 140200551866551) (lf 13356032135) (lf 13356032135)) (node (lf 1319061) (lf 1826911) (lf 1319061) (lf 1319061)) (node (lf 12483674284) (lf 62129789599792) (lf 12483674284) (lf 12483674284)) (node (lf 4026966052) (lf 3309867) (lf 4026966052) (lf 4026966052))) (node (node (lf 92919001325701) (lf 827465) (lf 92919001325701) (lf 92919001325701)) (node (lf 55528894275589) (lf 129757943210148) (lf 55528894275589) (lf 55528894275589)) (node (lf 4228243495) (lf 16577781943) (lf 4228243495) (lf 4228243495)) (node (lf 9076653868811560468630) (lf 3318163) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 10268876947) (lf 972891882211819656) (lf 10268876947) (lf 10268876947)) (node (lf 30239321546759) (lf 132506789404841) (lf 30239321546759) (lf 30239321546759)) (node (lf 62125695688721) (lf 17249067249) (lf 62125695688721) (lf 62125695688721)) (node (lf 1548349) (lf 131951059927056) (lf 1548349) (lf 1548349)))) (node (node (node (lf 11074117765) (lf 69823350956091) (lf 126457259802696) (lf 11074117765)) (node (lf 17593863946248) (lf 5436416017) (lf 17593863946248) (lf 17593863946248)) (node (lf 26391030824968) (lf 1648379043718676526) (lf 26391030824968) (lf 26391030824968)) (node (lf 132504104607913) (lf 3178785) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 22541666164741) (lf 35738356162593) (lf 22541666164741) (lf 22541666164741)) (node (lf 4362346521) (lf 770128) (lf 4362346521) (lf 4362346521)) (node (lf 4094009381) (lf 9445818464106941382832) (lf 4094009381) (lf 4094009381)) (node (lf 846777897163456660) (lf 3309873) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 110511187435657) (lf 1630279) (lf 110511187435657) (lf 110511187435657)) (node (lf 95119098552453) (lf 6912786470) (lf 95119098552453) (lf 95119098552453)) (node (lf 7449600047) (lf 140754267504828) (lf 7449600047) (lf 7449600047)) (node (lf 106115288719529) (lf 3309933) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 12147957909) (lf 2703436) (lf 12147957909) (lf 12147957909)) (node (lf 56628540203047) (lf 132506789159081) (lf 56628540203047) (lf 56628540203047)) (node (lf 35737416572945) (lf 3162371) (lf 35737416572945) (lf 35737416572945)) (node (lf 1423171021246464044) (lf 1474612) (lf 1423171021246464044) (lf 1423171021246464044)))) (node (node (node (lf 4764803079) (lf 69823216705591) (lf 131956697071716) (lf 4764803079)) (node (lf 119307817394313) (lf 132505178546321) (lf 119307817394313) (lf 119307817394313)) (node (lf 8560118009301034123428) (lf 140203907735727) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12550840499) (lf 3227941) (lf 12550840499) (lf 12550840499))) (node (node (lf 79791760605864921497911300) (lf 35738154827808) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12953329817) (lf 15504023779) (lf 12953329817) (lf 12953329817)) (node (lf 12685025453) (lf 2056419) (lf 12685025453) (lf 12685025453)) (node (lf 4161200150) (lf 3350935) (lf 4161200150) (lf 4161200150))) (node (node (lf 11611021453) (lf 13490512007) (lf 11611021453) (lf 11611021453)) (node (lf 99517413499013) (lf 8781695141208057757862) (lf 99517413499013) (lf 99517413499013)) (node (lf 16040468655) (lf 8523726910) (lf 16040468655) (lf 16040468655)) (node (lf 106115288703129) (lf 3252619) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 30238247673863) (lf 1827025) (lf 30238247673863) (lf 30238247673863)) (node (lf 96218610196615) (lf 62129722662989) (lf 96218610196615) (lf 96218610196615)) (node (lf 91880723694654925561987088) (lf 3252619) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 106115557138605) (lf 1867876) (lf 106115557138605) (lf 106115557138605))))) (node (node (node (node (lf 1204359) (lf 1581245) (lf 125356540198966) (lf 1204359)) (node (lf 10268893319) (lf 1958111) (lf 10268893319) (lf 10268893319)) (node (lf 1035923583082487942) (lf 15906676909) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 132504104607919) (lf 3350935) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 11208302727) (lf 106115691372719) (lf 11208302727) (lf 11208302727)) (node (lf 7969822190145161576584) (lf 135254830006422) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 483375) (lf 62129856946225) (lf 483375) (lf 483375)) (node (lf 4026966052) (lf 3195179) (lf 4026966052) (lf 4026966052))) (node (node (lf 110512261111943) (lf 9445602264933327044768) (lf 110512261111943) (lf 110512261111943)) (node (lf 29139809902597) (lf 1062977070778040484) (lf 29139809902597) (lf 29139809902597)) (node (lf 3288719399) (lf 2089207) (lf 3288719399) (lf 3288719399)) (node (lf 9076653869361651925142) (lf 3293515) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 7674638256168252833928) (lf 43985364631560) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1368103) (lf 128108608659657) (lf 1368103) (lf 1368103)) (node (lf 62125695688745) (lf 9445881521099734106302) (lf 62125695688745) (lf 62125695688745)) (node (lf 1531963) (lf 100065222246416) (lf 1531963) (lf 1531963)))) (node (node (node (lf 303109) (lf 1548461) (lf 126456722931776) (lf 303109)) (node (lf 1253401) (lf 7583965261) (lf 1253401) (lf 1253401)) (node (lf 26391030841380) (lf 62129856897071) (lf 26391030841380) (lf 26391030841380)) (node (lf 106114751766673) (lf 3227927) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 1122313) (lf 140200551833775) (lf 1122313) (lf 1122313)) (node (lf 846764701211852940) (lf 23489134687) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 3288703013) (lf 62129655382064) (lf 3288703013) (lf 3288703013)) (node (lf 846777897163571364) (lf 3326251) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 110511187370117) (lf 598021) (lf 110511187370117) (lf 110511187370117)) (node (lf 10773348923201055662084) (lf 1892455) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 3154436111) (lf 2023607) (lf 3154436111) (lf 3154436111)) (node (lf 106115288719541) (lf 3342687) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 99516071190675) (lf 1044949476249747592) (lf 99516071190675) (lf 99516071190675)) (node (lf 56628540153895) (lf 128108608430249) (lf 56628540153895) (lf 56628540153895)) (node (lf 35737416605737) (lf 17249067201) (lf 35737416605737) (lf 35737416605737)) (node (lf 35738222026805) (lf 1245208) (lf 35738222026805) (lf 35738222026805)))) (node (node (node (lf 11074183301) (lf 35738356211759) (lf 131954818023496) (lf 11074183301)) (node (lf 2147688456) (lf 7583965201) (lf 2147688456) (lf 2147688456)) (node (lf 128104447402149) (lf 1648386740300070958) (lf 128104447402149) (lf 128104447402149)) (node (lf 132504104607889) (lf 3211553) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 22541666230281) (lf 35738289143856) (lf 22541666230281) (lf 22541666230281)) (node (lf 4362346513) (lf 770080) (lf 4362346513) (lf 4362346513)) (node (lf 7315234853) (lf 2056439) (lf 7315234853) (lf 7315234853)) (node (lf 1499191) (lf 3178813) (lf 1499191) (lf 1499191))) (node (node (lf 110512261177481) (lf 179225227747334) (lf 110512261177481) (lf 110512261177481)) (node (lf 125905692598437) (lf 60480052314150) (lf 125905692598437) (lf 125905692598437)) (node (lf 4058562945784431820814) (lf 2089087) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 106115288719513) (lf 3211631) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 99516071190661) (lf 663629) (lf 99516071190661) (lf 99516071190661)) (node (lf 56628540137479) (lf 1080992019110461640) (lf 56628540137479) (lf 56628540137479)) (node (lf 62126769446953) (lf 3187075) (lf 62126769446953) (lf 62126769446953)) (node (lf 106115557187765) (lf 1490998) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 2617434119) (lf 69823216672815) (lf 139653278580836) (lf 2617434119)) (node (lf 6789122479188201341064) (lf 135254830153926) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8560118005452542083208) (lf 17114718439) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12148170899) (lf 3211559) (lf 12148170899) (lf 12148170899))) (node (node (lf 84122371432583) (lf 7121298999747529801888) (lf 84122371432583) (lf 84122371432583)) (node (lf 12953329809) (lf 1876069) (lf 12953329809) (lf 12953329809)) (node (lf 15906250925) (lf 2056371) (lf 15906250925) (lf 15906250925)) (node (lf 3691298838) (lf 3227975) (lf 3691298838) (lf 3691298838))) (node (node (lf 9731956871) (lf 127007083520135) (lf 9731956871) (lf 9731956871)) (node (lf 125906229502117) (lf 9076843046387410583718) (lf 125906229502117) (lf 125906229502117)) (node (lf 16040452263) (lf 8523595838) (lf 16040452263) (lf 16040452263)) (node (lf 101716973658265) (lf 3187075) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 152833727062022) (lf 1958097) (lf 152833727062022) (lf 152833727062022)) (node (lf 100616656707719) (lf 62129722662957) (lf 100616656707719) (lf 100616656707719)) (node (lf 91882494649641645491191824) (lf 3260675) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12953559221) (lf 1884262) (lf 12953559221) (lf 12953559221))))) (node (node (node (node (lf 9798992004) (lf 12685058221) (lf 126456051843126) (lf 9798992004)) (node (lf 12282175639) (lf 1958031) (lf 12282175639) (lf 12282175639)) (node (lf 1384489) (lf 131957302001836) (lf 1384489) (lf 1384489)) (node (lf 106114751766697) (lf 3178761) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 13355786375) (lf 140200686117047) (lf 13355786375) (lf 13355786375)) (node (lf 7969822190145161560200) (lf 14564270233) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 163831125229612) (lf 62129789829200) (lf 163831125229612) (lf 163831125229612)) (node (lf 491573) (lf 3244331) (lf 491573) (lf 491573))) (node (node (lf 84122371432581) (lf 9445602263833815416992) (lf 84122371432581) (lf 84122371432581)) (node (lf 55528894308389) (lf 127558718603428) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228259887) (lf 17114783927) (lf 4228259887) (lf 4228259887)) (node (lf 9076626847213796245654) (lf 3342667) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 10134659219) (lf 119310502125705) (lf 10134659219) (lf 10134659219)) (node (lf 30239724216359) (lf 128108608659625) (lf 30239724216359) (lf 30239724216359)) (node (lf 35737416622097) (lf 9445881521099733975230) (lf 35737416622097) (lf 35737416622097)) (node (lf 4228358203) (lf 105562780467216) (lf 4228358203) (lf 4228358203)))) (node (node (node (lf 10000343173) (lf 1564735) (lf 131954281152576) (lf 10000343173)) (node (lf 2147688470) (lf 5436448785) (lf 2147688470) (lf 2147688470)) (node (lf 22542538801160) (lf 69826572574767) (lf 22542538801160) (lf 22542538801160)) (node (lf 132504104607917) (lf 3277079) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 22541666164743) (lf 1581121) (lf 22541666164743) (lf 22541666164743)) (node (lf 1318945) (lf 2089183) (lf 1318945) (lf 1318945)) (node (lf 4094042157) (lf 132507192107185) (lf 4094042157) (lf 4094042157)) (node (lf 846777897163571348) (lf 3178801) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 110512261111941) (lf 827469) (lf 110512261111941) (lf 110512261111941)) (node (lf 10773348927599370608644) (lf 7382818886) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 7449468967) (lf 2089211) (lf 7449468967) (lf 7449468967)) (node (lf 101717107974313) (lf 3195245) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 12147925139) (lf 1044953874296258696) (lf 12147925139) (lf 12147925139)) (node (lf 56627600613383) (lf 132506789388489) (lf 56627600613383) (lf 56627600613383)) (node (lf 62125695672361) (lf 141304358904001) (lf 62125695672361) (lf 62125695672361)) (node (lf 35738221977645) (lf 125354526933016) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 1543577607) (lf 69823350956087) (lf 139651399532616) (lf 1543577607)) (node (lf 101715094462613) (lf 16174948553) (lf 101715094462613) (lf 101715094462613)) (node (lf 128105521225897) (lf 16175194343) (lf 128105521225897) (lf 128105521225897)) (node (lf 8855301943827497320616) (lf 3178789) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 40134926016521) (lf 35738289143840) (lf 40134926016521) (lf 40134926016521)) (node (lf 1297071879269580816) (lf 6308888608) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 7315365933) (lf 2023651) (lf 7315365933) (lf 7315365933)) (node (lf 34638307581975) (lf 3277117) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 110512261243017) (lf 1646791) (lf 110512261243017) (lf 110512261243017)) (node (lf 99517145063557) (lf 9076870068535266394310) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819243183) (lf 69826438225983) (lf 12819243183) (lf 12819243183)) (node (lf 101717107875993) (lf 3285391) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 12147925125) (lf 893005) (lf 12147925125) (lf 12147925125)) (node (lf 10847144907794660253702) (lf 1080992019110232232) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 62125695639569) (lf 3195139) (lf 62125695639569) (lf 62125695639569)) (node (lf 12953559227) (lf 1572928) (lf 12953559227) (lf 12953559227)))) (node (node (node (lf 4764917767) (lf 11732696719620923932718) (lf 131956831289446) (lf 4764917767)) (node (lf 7969714099905612644488) (lf 122060287819926) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8560118009301034123400) (lf 140203773452463) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12550856883) (lf 3227943) (lf 12550856883) (lf 12550856883))) (node (node (lf 110510650499207) (lf 9445602264933595545776) (lf 110510650499207) (lf 110510650499207)) (node (lf 106113677861009) (lf 7315693605) (lf 106113677861009) (lf 106113677861009)) (node (lf 11611185293) (lf 1859763) (lf 11611185293) (lf 11611185293)) (node (lf 34088551759894) (lf 3162443) (lf 34088551759894) (lf 34088551759894))) (node (node (lf 6493974569610265067656) (lf 1892551) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 125906229436549) (lf 9076870068535266164902) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819226767) (lf 141304358756543) (lf 12819226767) (lf 12819226767)) (node (lf 106115288604825) (lf 3219847) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 152835740327942) (lf 1712271) (lf 152835740327942) (lf 152835740327942)) (node (lf 127005875314855) (lf 1639370194458083372) (lf 127005875314855) (lf 127005875314855)) (node (lf 106114751783081) (lf 3293443) (lf 106114751783081) (lf 106114751783081)) (node (lf 12953559221) (lf 1966192) (lf 12953559221) (lf 12953559221))))))
set_option maxRecDepth 65536 in
private def p2696955 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7060e083390391 0x72611182290255 0x88e1a282af0539 0x39e10e80e70371) (w 0xe5c1d380cd024e 0xdcc1bc837506f6 0xc2c1ad44258006 0x10a61ef83c0884f)) (q (w 0xb721e8c3d707a1 0x964151442b84b2 0x10be1a78352885b 0x6ba218c0bb07ed) (w 0x77c1f844338672 0x2600481a8886b 0x5360a8814d0371 0xe420a8c20f0471))) (q (q (w 0xf2c1e243818702 0xe4609382730756 0x6ba21bc0fd038d 0x64c11f4439833a) (w 0x96e12d80068877 0xeb609383850759 0xe3221ec3470389 0x4e4095438d87b6)) (q (w 0x10fe10b82388273 0x4aa220c20b035d 0x64c090422b8456 0xeae1d581268887) (w 0x111605d8073014d 0x111e0428081000d 0x1102224c34d038d 0x64c08f44418332)))) (q (q (q (w 0x14c04f444b85e6 0x113e10b81b8889b 0xd8a228c071014d 0xf6c1bc4363869e) (w 0x7e4104812a88a7 0xc22983c288ab 0xe141c1445384e6 0xe1603784388707)) (q (w 0x110221cc06f0881 0x884120445780ee 0x116e14882b888b3 0xde61bd83790005) (w 0x23a1bdc3ad07b1 0x6640d6445d80f2 0x1186148826488bf 0xe9c09344638072))) (q (q (w 0xf0e1e18272874f 0xfa20fac1f50255 0xa1f4c291052a 0x24a1b9c37506e6) (w 0xd3c1b2437580f6 0x11e023806088cb 0xab413984290791 0x11e02c804680c3)) (q (w 0x4aa0fac1fb03e9 0x4aa1e4c221044a 0x2241514429863e 0x8040954467869a) (w 0x3840d641f783ee 0x7da100c1290336 0x11a61228247044a 0x61409581f708b1))))) (q (q (q (q (w 0x114222cc469031e 0x94c1704469809a 0x29400780a088d7 0x11be03981b288db) (w 0x70a238c25305a5 0x6ca239c347044e 0xd4a008c00f0022 0x55c09c44758602)) (q (w 0x6bc0d9819b0273 0xcfc0d64477848e 0x56e0ad836488f3 0x8aa1c1c3830005) (w 0x37c0d8422b845a 0xd940ae81c288f7 0x5761a3834f045a 0xda223ec30b0651))) (q (q (w 0x57422a447f8612 0xa402f415d8332 0x93c2294029804a 0x902241c2510903) (w 0x38223bc1ff08ee 0x1112070c013027e 0x2e4023444583b6 0xdfe1bf8002808f)) (q (w 0xa1bbc3770005 0xe94093400386fa 0x49e1d4812686fb 0x9ca1d2c3bf04e5) (w 0xf1413943a98782 0x9ce1e38272877f 0xe621d2c3dd0749 0xf7c1e7439987be)))) (q (q (q (w 0xdde1ef83768783 0xea21bec3df06f9 0xf6c1c443a987be 0xe6e1ed839a8713) (w 0xef21cfc3db073d 0xf5c00143bd87b6 0x49e1eb81268007 0xefa1bfc3cb06fd)) (q (w 0xeec1d143bf8796 0xeee06381a88747 0x6c21e2c34b05b9 0x10f21e3c0d9033a) (w 0x5e411c43cb8456 0x66406b81b082f3 0x8a611482448363 0xd340458029038d))) (q (q (w 0x916059845a8053 0x57e0ab815f00bd 0x66c00ac0150359 0xa3415c42018402) (w 0x5060a08306879f 0xd9a1ebc2ab0549 0xc241944367869e 0xf6e217846505f2)) (q (w 0x70c06080e50219 0x6ba1eec19908be 0x4aa100c19b0402 0x9ca0c1c18d0306) (w 0xbec139418d851a 0xbc1c1818d065a 0x2421efc0950066 0x1a0dbc111036e)))))) (q (q (q (q (q (w 0xd5c159406f80de 0x121e17d8326890b 0x6341598357077e 0x122610d83ad0756) (w 0x42e048810b037d 0xe001838f00fd 0xb020dfc34507b5 0xada192c3250212)) (q (w 0x8ea1abc32b06ae 0xa34229438f82ea 0xf6c242832a87b7 0x6de0db8033005e) (w 0x1216019802f07b5 0x122e0e681b707e9 0xf721f2c18307c9 0x8f40db83e5069a))) (q (q (w 0x2bc058848b0402 0xfea1eec20f020e 0xfd21eec3dd07be 0xdb420043df839a) (w 0xac41ae43dd87ba 0xefc1e982fe87cb 0xcc017845287a7 0xcc01783828917)) (q (w 0xae2247c095091b 0x123e2478491831a 0x44406480eb0705 0x44a064c48d0226) (w 0xfec17d848b057e 0xbee24783e5065a 0xf761b6840107ba 0xf7e05783df0481)))) (q (q (q (w 0xd5c146848b0129 0xbec10781b707be 0x6fc20041b787ba 0x3ac00683da837f) (w 0xbee24281130222 0x32415983cd0559 0xcb417c842f083a 0x89c20040c985f6)) (q (w 0x3240df82ad87ea 0x6fe0e6845e8193 0x3261ee81b70191 0x123c0dbc0b307ed) (w 0x49c1db40c98192 0x3220f9c1f305f7 0x1ec24140c98416 0x5bc0b284890216))) (q (q (w 0x124032416f87f6 0xdb4121435780b2 0xf6a1e6c40107ee 0xf32128c07b04a2) (w 0x584128810b041e 0xf32085c0af02ea 0xc9a128c17502c2 0xdb4192842f05f2)) (q (w 0x83c0dc840107ee 0x42c057817504a2 0x192085c16f07f6 0x16602c80490532) (w 0x1a0b7c1cd0389 0x115c21c80e10052 0xf8c0cc81cd08be 0x42c014c3f707ea))))) (q (q (q (q (w 0x2bc0bb817502c2 0x32610580c9020e 0x123a085c0bd07c5 0x1ec1bc40c98192) (w 0xc9601c809484a3 0x79c10f81270771 0x87e1a28368824f 0xde60a3814906b5)) (q (w 0x6e21dcc36d085d 0xba41fe83db81da 0x83c1ad83090666 0xf8c1b8829b0486) (w 0x2bc08383ff0052 0xa605880b30416 0x10040e483030771 0x2bc01483ff079a))) (q (q (w 0x2cc1fb820b0166 0xd6c18483308053 0xf760e68440879b 0xfe201ac0350129) (w 0xdac1b143df8496 0xf96019809486d7 0x10e60458089000d 0x115e00e801f05a5)) (q (w 0xb5a242c21306b9 0x6640b7448984b2 0xdd6017837482df 0x4aa0b7c34d02dd) (w 0xbc240448b830a 0x10ba246c3e5012a 0x1232104c2090606 0x65401441b7836e)))) (q (q (q (w 0x2c41ff83f907c6 0x32424681b70496 0xef41e1402987f6 0x58c0b683aa8193) (w 0x6de10c8238832b 0x43a1c8c4850721 0xd441a9448d81da 0x11c623882a486a3)) (q (w 0x122a147c28f0571 0x8240e4418f831e 0x122e12c829e8413 0x95200ac015035d) (w 0x3cc0dc40218042 0x3d40de448f842a 0xe9c1bf82510927 0x85c11b44958756))) (q (q (w 0x13403a80a6892f 0x126e04380a08933 0x7dc11f832f0771 0x119218dc4650636) (w 0xdc422c432f86da 0x119604382a288b3 0x90224ec2950571 0x8c05342418392)) (q (w 0x1c4003449f8142 0xaec16244a180d6 0x826104831a858b 0xf0a18dc13d047d) (w 0x1dc23d44a38736 0x1be03b806e88f7 0x28a03bc0b3011d 0xd2421644a580ae))))))) (q (q (q (q (q (q (w 0xd3c1018352885b 0xa0415144a7860a 0x5cc11c42a38542 0xd46180835082e7) (w 0xb2a254c02d013d 0x9ec13544ab8182 0x9ae042829f0086 0x2920bcc0b502f1)) (q (w 0x75422c427b8086 0xd34013846488b3 0xc6e18d842e895b 0xb5a217c34b0385) (w 0x2d41f144af8686 0x12ce05983ec8963 0x10f221bc08b086d 0x12b4052415182a2))) (q (q (w 0xa5405a82b8895b 0x122615d8488896b 0x27a25bc0410139 0x4f418344b980ae) (w 0x10b6040842c827b 0x10b2253c36d094d 0x73c0d8442d854e 0x10de1a684368363)) (q (w 0x822232c34d08c9 0xcdc16f420986de 0x32c0d442db85b6 0xdbe07681bc85bf) (w 0xb4225dc1e70371 0xd1c1a044bd8292 0x4b40674341869e 0x20403680a0819f)))) (q (q (q (w 0xd0c21482e0897f 0xa5414984148853 0x5140a7832a882b 0xcac09883d28983) (w 0x7403e44c3864e 0x3da262c1bb0372 0x12221d0c37f0742 0xdcc1c3448985ca)) (q (w 0xa4419543878076 0xd3404482a0898f 0x132e0e7845e8993 0xc4a226c2a70899) (w 0x92422941498292 0x11ae072846a8627 0xb5a170c0e505c1 0x71a015c2d90056))) (q (q (w 0x3b408842d7810e 0x29403380a6899b 0x1276058849c814f 0x126a197c343065d) (w 0x1ac003449b83aa 0x7b40f783ac899f 0x14e029827089a3 0x14a138c0ed089d)) (q (w 0x2cc11c4053854e 0xce619c81ac889f 0xae2269c251074d 0x84c1ad44d58516) (w 0x136601c809089af 0xc9a26dc1750469 0xe72098c32b0262 0xeaa1bec0f706fa))))) (q (q (q (q (w 0x69210cc2190426 0x69611a81b90212 0xcb211ac2a70949 0x2d40b944a5826e) (w 0x12e615384b882e7 0x44226ec02f0121 0x7c2067c10f019e 0x74422042fb85f6)) (q (w 0xf240e2444180e6 0x101422c841a89bf 0x138e10d835c89c3 0xb22212c0c30849) (w 0x31c21244e5860a 0x139e0f3835c884b 0xfba274c1db07e5 0x6ca270c40b09c2))) (q (q (w 0x9dc19641db83b6 0xb0a0c6c18d04e6 0x5d4196427785c6 0x9de15d827689d7) (w 0xfca0ecc1d907e5 0x7bc1d5447788ee 0x2e41f143ab83da 0x132e06c84ca89db)) (q (w 0x8e2277c30d0655 0x1a278c21502d2 0x93418944f380ce 0x13d6096823a8627) (w 0x11fa27bc30f06b5 0x82c237447f8556 0xc3407982d088df 0x11a40538006861b)))) (q (q (q (w 0x11a60b0832a814f 0x49e0de814b024d 0x13e605d81f7048d 0x69c0d481ef0199) (w 0x13f609982fa89f7 0x31421244ff83ce 0x129e25381c8884b 0xd3c1b2828506cd)) (q (w 0xd6058803486cb 0xb0a199c3170665 0xcee18084750676 0x80c0e4831f065d) (w 0xbbc19d432f83ee 0xd461a8818e8677 0xb12199c2970665 0xdfc1d542c585c6))) (q (q (w 0x5a60b483aa85c7 0x12221b3c0310221 0xd2415244758692 0x12f607984bc8913) (w 0x10ca1c2c20b0709 0x91a219c20b00e6 0xca209ec353027a 0xdec18a4501826e)) (q (w 0x140e06281a886f7 0x7120fcc1f90401 0x69a0e2c337067e 0x89c1b2433783da) (w 0x58e0b181b68a0b 0x86411b81690471 0x55e0ab812a82d3 0x8dc11d81710431)))))) (q (q (q (q (q (w 0x5c409183aa82e3 0x59c227412382d2 0x7bc27a81aa82cf 0x8dc109819482d3) (w 0xd1c28241718476 0x8661dd83fa836f 0xfea27ac1ff07e5 0x1162282c3f1018e)) (q (w 0xba41994507817e 0x14260b080628667 0xbda192c0b30649 0x30416482cb0576) (w 0xdc196811305f2 0x50a01bc26302ee 0xfca0a1c05b041a 0xd8416d40d981b2))) (q (q (w 0x5c04a41778912 0xc7412f84ae841b 0x5c00584528597 0xb4a17bc08f012a) (w 0x115c04980190036 0x24e14684868033 0x782162c3010589 0xd6a1b0c0a10972)) (q (w 0x32412a44878436 0xb4401082ce8913 0x9fc02f4021877a 0x5d4086405f80ca) (w 0x43601c848c80cb 0x2b213fc2bb0789 0x9b2033c06700d2 0x6ea034c25d007e)))) (q (q (q (w 0x7542564127824e 0x4bc09681aa859f 0xf16038809e877b 0xb02010c021074d) (w 0xb0617e847d025a 0x8a605d822909f1 0x6160c281f706a1 0x6120fbc4570925)) (q (w 0x129c1b2418586e2 0xdaa17ec36d068a 0xc6618c82af068a 0x71a1a8c0b3092d) (w 0xd961a681a10112 0x55a1b5c217084d 0x4ee08c81e90276 0x6fa004c0090129))) (q (q (w 0x55e1e481f501ba 0x4e206ec0dd09c9 0xc0413b4139833e 0x6de1b681b6837f) (w 0xcea0abc22502ad 0x20c16741e986e2 0x7d615383608107 0x1a0eec1dd07e5)) (q (w 0x79c0dd4225810a 0xaec172842a84ef 0x1d40ed42cf8692 0x52c0a982d48677) (w 0xd8602683c485ab 0x1a1e2c2a70915 0x9640294427893e 0x214153827a8857))))) (q (q (q (q (w 0x11260cc844884f7 0x115e13d84bf000d 0x522245c00905c5 0x3dc1d183d90922) (w 0x4bc0f984bb09ae 0xde403b807b0916 0x1de0598351087e 0xcaa0a4c2030635)) (q (w 0x29a101c2b308fe 0x5da053c2a704f6 0x94c152417784b2 0x614100818e84f7) (w 0x10a2100c19303fe 0x804123426184c2 0x9441e1420183fe 0x3cc25e8154848f))) (q (q (w 0x3ce10e814d0622 0x13f20a6c00904a1 0x6f40dd82770296 0x55624c84568297) (w 0x9de03680810469 0x7fc1dc81410365 0x7fe0e683f28283 0x10ea054c0a90159)) (q (w 0x36c19d40ad83a6 0xf74055820081b7 0xffc1f981cd06e2 0xc241ad82ac839b) (w 0x83c0da82970662 0xf241818221031e 0x14140d4418f86e2 0xffc0c783f88443)))) (q (q (q (w 0x2b411081cc831f 0xfe40f48371031e 0x5c2056c20507fe 0x48a0b8c1630756) (w 0x89c0a4418f877e 0xa601483f28293 0x73618b825f05b5 0x7f425f8011084d)) (q (w 0x7f605d844500e6 0x88618e82af06c5 0x7ca113c41507d5 0x3b403242978976) (w 0x88c141836280cb 0xfca111c345055e 0x95c1354015802a 0x1ce03983f284d7))) (q (q (w 0xcaa0cec19d07e5 0x11f2156c30f06f2 0x81c1f94303826a 0x34606883f2840f) (w 0xfca0d6c1ad07e5 0x7ec1f941af835e 0x6ce0d983f283f7 0xfca036c06d07e5)) (q (w 0x35c1f9407580ea 0x73e0e783f281af 0xfca0e8c1d107e5 0x66c1f941998332) (w 0x37e06f83f28337 0x7820f1c1a303c5 0x68c07141e18346 0x82e10583f281c7)))))))) (q (q (q (q (q (q (q (w 0xfca188c45f07e5 0x441f9431788aa 0x5760ae83f28023 0xfca18dc47907e5) (w 0xf1c1f941b18362 0x5be0b783f28663 0xfca104c20907e5 0x11ec1f9406f80de)) (q (w 0xce619c83f28677 0xfca1a8c44107e5 0x11bc1f943638996 0xf1e21983f28773) (w 0xfca1c2c38507e5 0x76c1f941f983f2 0x68e0d181f483b7 0xfca0abc15707e5))) (q (q (w 0x11241f940dd81ba 0x80610083f283eb 0xfca0aac15507e5 0x9dc1f940db81b6) (w 0x5060a083f284ef 0x13720fec1fd07e5 0x11ac13243dd80f6 0x39c26943eb8222)) (q (w 0x86c21243f3837a 0x6e410d83f2882b 0xda21f9c0c50186 0xa721b4c343069e) (w 0x522212c2590692 0x12c415c414986da 0x10a61fb8295084f 0x10c1538085013d)))) (q (q (q (w 0x82c03981ae813f 0x53c0a981b88867 0x54e0b2832b029f 0x13ba21dc19d035d) (w 0x2c41f1443f82ca 0x5be21c816e8883 0xc9a21cc14f06b5 0x21404e44458522)) (q (w 0x224152403d807a 0x9242514449869a 0x11560d4800d019a 0x3c610e80f10371) (w 0x115e0dc801d0375 0x6ca13ac27505ed 0xa9217bc1d901ae 0xd4a04cc29d0132))) (q (q (w 0x87421c4307860e 0xf941bf8170843b 0xde083803682e3 0xfc209dc13b0385) (w 0x1ec1b9436386c6 0x77e0ef844286e7 0xfc20a0c2090281 0xdc423b41218242)) (q (w 0xdfe27a81ae8413 0x6ba0abc15702dd 0x3641f8416f867e 0xa9c27481fc81b3) (w 0x1cc27a81da83fb 0x36e0fd80da83b7 0x2a20fdc3e9044d 0x2ec1c283b901c2))))) (q (q (q (q (w 0x13d427481f900e6 0xa9415582b281c3 0x1c042809d004e 0xf1c10480df03f6) (w 0x1cc05d83850772 0x802013c0e109d2 0x6741bf40df86e2 0x4aa070c4e900da)) (q (w 0x36c009823d02be 0x66c00381830022 0x1cc21983b9007a 0x13d42748027017e) (w 0xae2008c1fd01c2 0x96c137401383f6 0xbcc0ef80d7004f 0x13a413b82a700ae))) (q (q (w 0x57e06b81da81b7 0x1cc05d84470139 0x27600884e902be 0xfe40afc24b07f5) (w 0x1c03683310307 0x12c02080db09d2 0x12da04ec011013a 0x13a417b8007010a)) (q (w 0x8d206dc0e109ea 0x67627482f7044a 0x67403a826b000d 0x38607084f5054e) (w 0x38405780bf0025 0x2fc03980da817f 0x10ea008c011013a 0x56c11f406d80da)))) (q (q (q (w 0xfc204ec1c90256 0x4741f840418082 0x36e22583f0817f 0xe1a070c1e706b5) (w 0x476047809500f6 0x8ec109816d0759 0x56e0b184d1046e 0x3c18b80f90275)) (q (w 0x73c0cc81b1002a 0x19c054400f81ae 0x19e094820700b6 0xf82054c3510965) (w 0xe1400341298166 0x3e0e78437001e 0x23c01780330005 0x6d41f8802f812a))) (q (q (w 0x6641a6800f0152 0xadc0c78060801f 0xc4a019c2910166 0xbcc1f8406188ae) (w 0x58e00883ec8277 0x88205ac0b50251 0xa9c13541298686 0x63e157842482db)) (q (w 0xfc20aac2a702a9 0x6241f84187830e 0x62e0c583f08313 0xfc2069c0d307e1) (w 0x5fc1f840d181a2 0x6460c883f082ff 0xfc20c9c19307e1 0xbc41f8419d85ce)))))) (q (q (q (q (q (w 0x76e17583f08363 0xfc20efc2ed07e1 0x7641f841d383a6 0x6060c083f083b3) (w 0xfc208bc11707e1 0x1541f8405180a2 0x15e02b83f080ab 0xfc2025c04b07e1)) (q (w 0x35c1f84045808a 0x75e0eb83f081af 0xfc20e7c1cf07e1 0x3ec1f840f981f2) (w 0x40608083f081f7 0xfc207fc0ff07e1 0x13c1f840d581aa 0x45608a83f0809f))) (q (q (w 0xfc207ec0fd07e1 0x46c1f841dd83ba 0x46608c83f08237 0x40a08fc11f07e1) (w 0x41c0824103820e 0x65e0838196820b 0xda083c10703c1 0x36416340378646)) (q (w 0x7e607f82dc83c3 0x8a20fec0fd000d 0xd2c0fc4201886a 0x2d605a809483f3) (w 0x2fc21780d30791 0x75c16b420983a6 0x6040954213869a 0xe0403e41818316)))) (q (q (q (w 0x6ec07a81a70756 0x74c239407d8372 0x20c26740f581fe 0x75405d849b08da) (w 0x9f41344083810e 0x62e12c847505ca 0x6e00d801f0121 0xd9421e822d0209)) (q (w 0x10c003842d0342 0x21c051804d00ae 0x97408082da8087 0x4ac0cf8208809b) (w 0x2fc0c3817f01c6 0x2460ef80ff023e 0x6ca071c25b08c9 0x128203ac07501ae))) (q (q (w 0x28605080a50082 0x7040e38139023d 0x70407c812a814b 0x4161e5822b033e) (w 0x9fa09cc00d0351 0x4820e0c0ff033a 0x3ec012812b01a2 0x119c14084c8804b)) (q (w 0x104025809b000e 0x71e27a83528137 0x46a0eac0ed05a1 0x7ec2134025804a) (w 0x7ec0c4814283f7 0xc1406a83f7020a 0xfd40eb8087020a 0x3641dc414385ea))))) (q (q (q (q (w 0xd7c07284708413 0xd1419f81c50426 0xd020e2c08703ae 0x12c00342138342) (w 0x7ec1fb40418082 0x48409f805e8097 0x41402580510312 0xfd40a181d7010e)) (q (w 0xc1406a82c88097 0x75c043810505ea 0x34c0fe40d5838a 0x62400940a5814a) (w 0xd1410980a50242 0x7140eb8087020a 0xff404d80af01aa 0xc42009c3f50096))) (q (q (w 0xcc1ff404b81a2 0x12cc1f683f909aa 0x4e009803387ee 0x73c07e808b03e9) (w 0x73c103804a8117 0x5427981ae8097 0x70c07c831701fa 0x66402581050456)) (q (w 0xd1c0098015839e 0x116c1ff401387ea 0x16c02f409b87f2 0x2bc25880510312) (w 0x21c08283f70136 0xc1a028c3f503ae 0x12e0ae804b06c6 0x12a019c0510065)))) (q (q (q (w 0xfd401981cf069e 0x8c403e40138026 0x26c1fe81a7091e 0x4bc2524033811a) (w 0x4c01983f68097 0x83c11982028027 0xce148834f068a 0xe1401e8075000d)) (q (w 0x7741f180730416 0xffc25a845b015e 0x4e1fb801307f2 0xcdc00481ef0929) (w 0xf624781a70166 0xffc00984b308b5 0x4e18c83f707f2 0x902028c05d00c5))) (q (q (w 0x80410280bb030e 0x46a02ec36d086a 0x174009406381ca 0x1f617e83fa80bb) (w 0xaa4009836d0445 0x2ec228401380ba 0x1ac03880e280bb 0xa9c0eb80430137)) (q (w 0x13b2021c3f50026 0xffc05380b90852 0x96c157829e814b 0xa9c04b806b00e2) (w 0x25e21483e280e3 0x16414c811700a5 0x68c223809704ae 0x15c05281b500e2))))))) (q (q (q (q (q (q (w 0x10e1ff80130086 0x10c05c809707fd 0x5c00140438632 0x14e04780950016) (w 0x10c1fb84b307da 0x13ec0fb848080b3 0x1c4278841e80e3 0x9441cb8169074e)) (q (w 0x2419b808f06e6 0x1c618c83ed0166 0x25e004849d0239 0x23a038c07107ed) (w 0x1c402c40a7829a 0xd1400a40438086 0x55200ac04307ea 0x4c25a81dd09da))) (q (q (w 0x2c08e40438086 0x98c25983ed012a 0x540218013096a 0x5418c83fe802b) (w 0x111c050401587ee 0x10d402b80bb00ba 0x10e0098015054e 0x1661f68441012d)) (q (w 0x72402d805500bd 0xdb40c880bd0486 0x98c1ff8059040a 0x10c009801507ea) (w 0x4c0db80148027 0x10e17e80148027 0x13d40a080ab0279 0x10c1a2836d069e)))) (q (q (q (w 0xc6400a801303b2 0x560ce81828027 0x4c00a82bb0595 0x6d400140158306) (w 0x25404780170016 0xa9c0c740038166 0x2d2021c3ed0017 0xe9a02cc02d00aa)) (q (w 0x854118805b814e 0x16405f80e50372 0x69c0d481330182 0x10c0ef833707ea) (w 0x72a021c00b03c6 0xfb422e834302ee 0x3fc0fc833f0966 0x2c12c81df0086))) (q (q (w 0x56009801507ee 0xdb419781490139 0x3d419e819f0686 0xdb4094404383a6) (w 0x5402fc01300b3 0x4541308006802b 0x1d40b7819b01a2 0x1cc21983850772)) (q (w 0xaa038c1dd0416 0x344003812b063e 0xee403a816f0336 0x82c0398433070a) (w 0x1c2015c1dd0686 0x4c0158013002a 0x9141f7402b802a 0x1c61ef84110836))))) (q (q (q (q (w 0x78204bc3f7033a 0x1c41fb409d8576 0x540158097013a 0xa6413640158026) (w 0x5412c81df00aa 0x13c00340138026 0x4c1f14015808a 0xf9a022c3ff096a)) (q (w 0x103c1f68013093a 0x17c18c802b008a 0xae07783668027 0xfe41fe81750626) (w 0xa7a022c01307fe 0xabc04382a704ae 0xba022c04507ea 0x4c02283ed0966))) (q (q (w 0x5d41488202805f 0xff41fc83db041e 0xfb2022c345069e 0xb41d380a504a2) (w 0x133410880c3018a 0x123c1ed836f00ca 0x8bc0da810707fa 0x1140098175005e)) (q (w 0xb61ff8013005e 0xfda017c4ab0351 0xeec03e402d805a 0x1322016c013005a) (w 0xfc003844904ce 0xd1415040458092 0xda418484c68093 0x13e0ba84db041e)))) (q (q (q (w 0xb41a1825f0549 0xda202ac3f5010e 0xabc02a405f863a 0x7b40a9837a80ab) (w 0x13c14884c703de 0x15401682cd06aa 0xf141fc801302ea 0x83c02f404f805a)) (q (w 0x13c03c81bb00bf 0x13e1578055005a 0xb402ac05907ed 0x17c227404f809e) (w 0x5d401682af07da 0xb402a8013009e 0x21c0a8402d87fe 0x13e0cc81d10152))) (q (q (w 0xcc09a829709b5 0xa4422d843f09d6 0xff41fc806501da 0x4c0ba804f07ea) (w 0x1e40de4033805a 0xff415780ed0092 0x13c1fa8033054e 0xce016801302ea)) (q (w 0xfac024c0310625 0x13c04c816e809f 0x82c03982af04be 0xd1414884c70612) (w 0x2c1fc404f82ea 0xb40198013009e 0x2e016801107ee 0x13c41f6800f07e9)))))) (q (q (q (q (q (w 0xc24194813703e6 0x8e410781e7043e 0x2c0ba84b3071e 0xabc1a7802d0026) (w 0xca409b83d2801f 0xa417e83f68067 0xb4009800b07da 0x441fb400b801e)) (q (w 0x460ac8196801f 0xbfa005c00b07fd 0xb61948013851a 0x10aa005c3190015) (w 0x174003404f8536 0x2c20040418082 0x16610b806080ab 0x1760d484fd034d))) (q (q (w 0x13141c5813906ed 0x139c0d3405f88ae 0x92c099845480c3 0x1961fc81a9034e) (w 0x4c4038c24907a5 0xa4415e830b088a 0xfe402a83ff07fa 0x25e07082fa80fb)) (q (w 0x1f40af83bb0821 0x5d41f5407d80ca 0xc241c98031016e 0x92426183a50626) (w 0xa4415d82bd0572 0x1e426c83ec8133 0x118c00f8312813b 0xdc1a4809909b2)))) (q (q (q (w 0xffc03e80650522 0x7e1fc815f07f2 0xa2c158815b04e5 0x1260248264806f) (w 0xaac01b807d84f6 0xe4201bc087069a 0xc407481130186 0xefc0ca831306ce)) (q (w 0xdc159828b090a 0xde1fa805500ca 0x7c204cc45907cd 0x2ec04c40a58186) (w 0x3bc087409987ce 0xde40be40318062 0xc4c0158031025a 0x1241df82930766))) (q (q (w 0xae155827b0492 0xa2c05b83a90729 0xac15982b50526 0x15400f832300ca) (w 0xfd4043808d069a 0x2940d4402b806e 0x141c2064031834e 0xaac03e4049837e)) (q (w 0x1384024809880fb 0x10c403e82930093 0x2341a6801f0646 0xac01b83f5010e) (w 0x12203ec0650496 0xacc15a8293015e 0xdc015824b00fa 0xfd400f8323011a))))) (q (q (q (q (w 0xae19283ec803f 0xd34155809d0541 0x13f41bc8110806f 0x1840d38313003a) (w 0xfb401c84d90352 0x7c154802b006e 0xfe4032805507ea 0x7e02c8054803b)) (q (w 0x17418980eb0975 0x7c02a80e7034e 0xb8a00ec01d00ca 0x39c10b81a508ae) (w 0x7600e83f8803f 0xae0d384ff0351 0x8201bc16b0655 0x540484021861a))) (q (q (w 0x67416c404983a6 0xf8a02cc2bb01fe 0x3dc25d40618322 0xddc0f8839d024a) (w 0x4cc0a58373076a 0x24622b837c80fb 0xc2c24380f300b9 0x27609785008133)) (q (w 0x72052c097034d 0xc0c0d540a784c6 0x276185809d077a 0xc9c19482890a11) (w 0x2ae00584088153 0x18a05ac00b0841 0x79425d80c10302 0x18e02e81a70352)))) (q (q (q (w 0x2de0d381330351 0xd3404481a109bd 0x101c23a84048113 0x1641fd40b98806) (w 0xc2402cc0b90696 0x2fe17d81a68173 0x6e422b81390741 0x2e41fe40c38436)) (q (w 0x2fc06181a7012e 0xfd40e083fa8173 0x8741fe80590506 0x115c03e40b98172) (w 0x6a40d382df0056 0x6e422b83a081a7 0x25400b807e81ab 0xafc196407f811e))) (q (q (w 0x1fc05882b102f6 0xf0c1d2838d075e 0x69c273824f0352 0x29c05c80d3017e) (w 0x386106808e817f 0xea01bc295006d 0xac41c4809501c2 0xcac16f83590786)) (q (w 0xdc04984f7028e 0x29c05c80bf061e 0x3dc0dc8058806f 0xe8c0d480cd0002) (w 0xc541ea83d90732 0x60158309016a 0x3fc20b82cf0839 0x4c195403b8086))))))))) (q (q (q (q (q (q (w 0xec40bd80138652 0xe741cf80b10782 0x1ec06a80f70012 0x69c0a5802b0976) (w 0x2ac000805d0352 0x122000c0b50076 0x10c07f841706ca 0x34c055402b83a6)) (q (w 0x2d400082bd0056 0x13040a2802c8003 0x6e40a38012805b 0x7c41db83d1005a) (w 0xec055814f034e 0x60008125016a 0xb7c093807b00f9 0xac05581a9034e))) (q (q (w 0xdc05a8001057a 0x1fa000c3f7014e 0x2cc03b81230702 0xae19b805a8027) (w 0xac11880910371 0x152015c337034e 0x172000c0010026 0x32c1fd40138186)) (q (w 0xb1400980f100fa 0x4e0d481a70182 0xb61fa80ad07ed 0x29c1fe83ff0026) (w 0x14a009c0550002 0xde00980b300ee 0xe1a01dc00b0845 0xac070821502ce)))) (q (q (q (w 0x260598009012a 0x2405580ff0399 0xdc01d80b503b6 0x2dc00080a70026) (w 0xffc1c1818c8003 0x103408481eb03d2 0x7c1f983dd034e 0xeec0d48419018a)) (q (w 0x7a004c413016a 0xf5c27140138a06 0x69c0a582fb00f2 0x39c12c83490352) (w 0x7405380010012 0x2dc02a80010026 0xbe402280a88013 0xc2414382c3050a))) (q (q (w 0x86415d847505ca 0x2b401a83e3017a 0x4e1fa83f7014e 0x23c04a801702e1) (w 0x7400080130166 0x602a800907fa 0x2620280ad0815 0x4e10281e907f5)) (q (w 0x5e0da81e300c5 0x5c00981f70905 0xfe404c83ff0276 0x15400080f3014e) (w 0xc2c04e80a48027 0xb5400d8254802f 0xab414684f70192 0x5e00080a7002e))))) (q (q (q (q (w 0xffc0048301005d 0x29c00b802c8037 0xc2009c0550026 0xdcc0d383b503ce) (w 0x5e1ed836f0a06 0x594156828d0065 0x31c0d3830b012e 0x4009809d0352)) (q (w 0x6c1778008803f 0x7400f83bb07fe 0x29c0008013002e 0xf4029400980aa) (w 0x600480b30002 0xd5c003803f00a1 0x41f640098532 0x20404280408003))) (q (q (w 0x2ec00084350142 0x4046805e8027 0xfdc02a83f5042e 0x41538012802f) (w 0x28a009c01700ca 0x75c15380570136 0x1940008013010e 0x6e153801c8027)) (q (w 0x4043834d0545 0x6c0004017802e 0x5b40004017802e 0x43c0fb84148037) (w 0x7e00980ed07b6 0x1c00f806b0951 0xfd41b7807906c2 0x4c15380170176)))) (q (q (q (w 0x6c1fe80550002 0xa9c0c582188037 0x4e00d80130002 0x400b82a70105) (w 0xdba000c01d0026 0x40b14013848e 0x3e000800e802f 0x36086800d0025)) (q (w 0x82400081dd07d9 0xff2009c3ed0002 0x1540df801b84e2 0x6a00ec01307ea) (w 0xfb402a82a70316 0x12c038401b8026 0xffc14884db09d6 0x6c10b82bd07f2))) (q (q (w 0xfd402a8013003a 0x752007c3ed001e 0x9d415c40138616 0x3c00ec0b30037) (w 0xa72015c3f7003f 0xd741e682ab04f2 0x13d40578243041e 0x41b881c7066a)) (q (w 0x6140f482a90036 0x234180802b09ea 0x6e02a8001001e 0xf941ba83cf08a5) (w 0xaa401182a28057 0x9407d81b10232 0x1bc00080d9011a 0x66c06e812b02fe)))))) (q (q (q (q (q (w 0x6cc0d683390636 0x3641fb84f503b2 0x1400440238002 0xc84195810302c2) (w 0xff423a82cf0612 0xa34124801307f2 0x8c1ff849d07c6 0x16007801f0036)) (q (w 0x9f419080690205 0xff423a82cf05ca 0x12741f1801307f2 0x4e007801f0046) (w 0xe6c18482e1019d 0x94c15d83490986 0x341fe824d0786 0x4c01c829108c2))) (q (q (w 0xffc01580af000a 0x3c00f801b0046 0x2c2008001057a 0x40ff400587ea) (w 0x3600081b28017 0x13d2007c0010331 0x410540138002 0x7e00080288037)) (q (w 0xd42011c0010675 0x403740258002 0xae00083848053 0x1ca016c00101bd) (w 0x40ee402f8002 0xce00081d88063 0x19a01ac00100d9 0x406b40378002)))) (q (q (q (w 0xee00080d08073 0x1d201ec00102ad 0x4045403f8002 0xfb401280048003) (w 0x1061fb80050006 0x10400580230079 0x13a002c005001e 0xd4013400b85d2)) (q (w 0x15c1538031007e 0xfec00d83df0276 0x57a007c3ed000a 0x2c011c3f9000a) (w 0x5cc13883e307fa 0xffc1fa8217001e 0x5b41ef400b87da 0x6c01f8035000e))) (q (q (w 0x3e002803107f6 0xdc0048011008d 0x11342168299000e 0xff41ef802f013e) (w 0x5e419183fb07c6 0x85c0ba8239015e 0x2c007836b000a 0xfdc00e83f507da)) (q (w 0xc01283ec8013 0x36a001c3f70012 0xe400640098066 0x1a005c029000e) (w 0xcc01d80390112 0x7c00b40078002 0x4624482d2801f 0x4041848469023d))))) (q (q (q (w 0xa00dc1df009a 0xa3c0084017802e 0x2bc08580e50032 0x54131802d0012) (w 0x82004c0330056 0xffc18582c1090e 0x141fd82630012 0x64c1b883328013)) (q (w 0x47c14a80608023 0x77c01981010036 0xff400883ff0016 0xac00a80130012) (w 0x8c00b80030066 0x1c014800c8013 0xcc00983f50002 0x3a000c0030012))) (w 0x1540008003000a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2696955 : (runProg 5 (evenMask 217) (s2696955,get4 s2696955 0) p2696955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h10 h14 h15 h28 h44 h52 h58 h59 h60 h62 h64 h79 h110 h122 h188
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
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
  have u109 := (R u126 (R u110 (R u78 Z2365 78) 110) 126)
  have u112 := (R u126 (R u110 (R u78 Z2371 78) 110) 126)
  have u106 := (R u126 (R u110 (R u78 Z2374 78) 110) 126)
  have u102 := (R u126 (R u110 (R u78 Z2375 78) 110) 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u42 := (R (R (R Z3970 u15 15) u79 79) u106 106)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u103 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u109 109) u117 117)
  have u39 := (R u103 Z1958 103)
  have u41 := (R (R (R (R (R u42 (R Z2140 u10 10) 42) u44 44) u46 46) u58 58) u170 170)
  have u34 := (R (R (R (R (R u42 (R Z2143 u10 10) 42) u44 44) u46 46) u58 58) u170 170)
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u98 := (R u34 Z1712 34)
  have u105 := (R u41 Z2064 41)
  have u43 := (R u57 (R u42 (R u41 Z2067 41) 42) 57)
  have u45 := (R u57 (R u42 (R u41 Z2070 41) 42) 57)
  have u9 := (R u57 (R u42 (R u41 Z2074 41) 42) 57)
  have u107 := (R (R (R Z3971 u15 15) u43 43) u79 79)
  have good : Claims4 f s2696955 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u78 Z1540 78),(R (R Z3980 u15 15) u79 79),(R u1 Z3 1)⟩,⟨(R u107 Z542 107),(R u103 (R u101 Z1995 101) 103),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z972,(R u126 Z2790 126),Z972,Z972⟩,⟨Z1215,Z3326,Z1215,Z1215⟩⟩,⟨⟨(R u1 Z104 1),Z1580,Z4153,(R u1 Z104 1)⟩,⟨Z614,(R u107 (R Z2219 u105 105) 107),Z614,Z614⟩,⟨Z1041,(R u103 Z2851 103),Z1041,Z1041⟩,⟨(R u121 Z1277 121),Z3505,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨Z175,Z1655,Z175,Z175⟩,⟨Z883,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),Z883,Z883⟩,⟨(R u85 Z1109 85),(R (R u121 (R Z2945 u105 105) 121) u122 122),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1388,Z3663,Z1388,Z1388⟩⟩,⟨⟨Z401,(R u107 Z1811 107),Z401,Z401⟩,⟨(R Z932 u81 81),Z2646,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1182,Z3257,Z1182,Z1182⟩,⟨(R Z1442 u124 124),Z3895,(R Z1442 u124 124),(R Z1442 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u126 Z1544 126),Z4064,(R u1 Z38 1)⟩,⟨(R u107 Z554 107),Z2011,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z990,Z2806,Z990,Z990⟩,⟨Z1220,Z3353,Z1220,Z1220⟩⟩,⟨⟨(R u65 Z126 65),Z1588,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z670 u69 69) u79 79) u109 109),(R (R (R Z2275 u106 106) u112 112) u124 124),(R (R (R Z670 u69 69) u79 79) u109 109),(R (R (R Z670 u69 69) u79 79) u109 109)⟩,⟨(R u85 Z1062 85),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R (R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58) u154 154),Z3522,(R (R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58) u154 154),(R (R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z180,(R u42 (R u34 Z1723 34) 42),Z180,Z180⟩,⟨Z899,(R (R Z2592 u98 98) u122 122),Z899,Z899⟩,⟨(R u21 Z1133 21),(R u121 (R u107 Z3039 107) 121),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1392,Z3752,Z1392,Z1392⟩⟩,⟨⟨(R u65 Z443 65),(R Z1865 u98 98),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z942,Z2679,Z942,Z942⟩,⟨Z1191,Z3263,Z1191,Z1191⟩,⟨(R u85 Z1475 85),Z3906,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1554,Z4106,(R u65 Z64 65)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R u48 Z2028 48),(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2824,(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1225,Z3428,Z1225,Z1225⟩⟩,⟨⟨Z151,Z1609,Z151,Z151⟩,⟨(R u48 Z795 48),(R u48 Z2444 48),(R u48 Z795 48),(R u48 Z795 48)⟩,⟨(R u21 Z1080 21),Z2909,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R Z1338 u122 122),Z3547,(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩,⟨⟨Z184,(R u42 (R u34 Z1732 34) 42),Z184,Z184⟩,⟨Z920,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z920,Z920⟩,⟨(R u21 Z1143 21),(R u126 (R u121 Z3138 121) 126),(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨Z1423,Z3814,Z1423,Z1423⟩⟩,⟨⟨(R u78 Z496 78),Z1869,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z953,Z2689,Z953,Z953⟩,⟨Z1197,(R u126 Z3305 126),Z1197,Z1197⟩,⟨(R (R Z1524 u14 14) u62 62),(R (R Z3963 u15 15) u79 79),(R (R Z1524 u14 14) u62 62),(R (R Z1524 u14 14) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1562,Z4141,(R u1 Z91 1)⟩,⟨Z601,(R u103 Z2044 103),Z601,Z601⟩,⟨Z1036,(R u103 Z2840 103),Z1036,Z1036⟩,⟨(R u121 Z1265 121),Z3489,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z161,(R (R (R Z1631 u28 28) u64 64) u160 160),Z161,Z161⟩,⟨(R u78 Z814 78),(R (R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64) u176 176),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R u85 Z1103 85),(R u121 Z2938 121),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),Z3610,(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u78 Z284 78),(R u107 Z1799 107),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z924,Z2642,Z924,Z924⟩,⟨(R u85 Z1158 85),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨Z1431,Z3825,Z1431,Z1431⟩⟩,⟨⟨Z512,(R u103 (R u101 Z1985 101) 103),Z512,Z512⟩,⟨Z967,Z2753,Z967,Z967⟩,⟨Z1202,Z3321,Z1202,Z1202⟩,⟨(R u126 Z1533 126),(R (R Z3969 u15 15) u79 79),(R u126 Z1533 126),(R u126 Z1533 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R u126 Z1541 126),Z4053,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z546,(R u103 (R u101 Z1996 101) 103),Z546,Z546⟩,⟨(R Z983 u81 81),(R u126 Z2794 126),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1216,Z3327,Z1216,Z1216⟩⟩,⟨⟨(R u65 Z116 65),Z1583,Z4164,(R u65 Z116 65)⟩,⟨Z615,(R u107 (R Z2220 u105 105) 107),Z615,Z615⟩,⟨(R u21 Z1044 21),Z2859,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1288,Z3506,Z1288,Z1288⟩⟩,⟨⟨Z176,Z1656,Z176,Z176⟩,⟨Z894,(R (R Z2588 u98 98) u122 122),Z894,Z894⟩,⟨Z1128,(R u121 Z3036 121),Z1128,Z1128⟩,⟨Z1389,Z3665,Z1389,Z1389⟩⟩,⟨⟨Z404,Z1818,Z404,Z404⟩,⟨(R Z934 u81 81),Z2674,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1187,Z3258,Z1187,Z1187⟩,⟨(R Z1443 u124 124),(R (R Z3897 u15 15) u79 79),(R Z1443 u124 124),(R Z1443 u124 124)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R u126 (R u78 Z1545 78) 126),Z4071,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u107 Z558 107),(R u48 Z2022 48),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z995,Z2811,Z995,Z995⟩,⟨Z1221,Z3424,Z1221,Z1221⟩⟩,⟨⟨(R u65 Z130 65),Z1592,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u110 (R u78 Z710 78) 110),Z2382,(R u110 (R u78 Z710 78) 110),(R u110 (R u78 Z710 78) 110)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2884 u52 52) u64 64) u184 184),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z3524,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z181,(R u42 (R u34 Z1726 34) 42),Z181,Z181⟩,⟨Z903,(R (R Z2593 u98 98) u122 122),Z903,Z903⟩,⟨(R u21 Z1140 21),(R u121 Z3040 121),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1393,Z3756,Z1393,Z1393⟩⟩,⟨⟨(R u78 Z486 78),(R Z1866 u98 98),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z944,Z2680,Z944,Z944⟩,⟨Z1192,(R u126 Z3292 126),Z1192,Z1192⟩,⟨Z1500,Z3914,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1557,Z4107,(R u65 Z67 65)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u48 Z2029 48),(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R Z2829 u39 39) u53 53),(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1226,Z3469,Z1226,Z1226⟩⟩,⟨⟨Z155,Z1614,Z155,Z155⟩,⟨(R u48 Z796 48),(R (R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64) u176 176),(R u48 Z796 48),(R u48 Z796 48)⟩,⟨(R u21 Z1081 21),Z2910,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R Z1340 u122 122),Z3550,(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨Z185,Z1765,Z185,Z185⟩,⟨Z921,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z921,Z921⟩,⟨(R u21 Z1144 21),(R u126 (R Z3206 u122 122) 126),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1425,Z3816,Z1425,Z1425⟩⟩,⟨⟨(R u78 Z497 78),(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39) u45 45) u53 53),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z954,Z2692,Z954,Z954⟩,⟨Z1199,Z3317,Z1199,Z1199⟩,⟨(R (R Z1525 u14 14) u62 62),(R (R Z3964 u15 15) u79 79),(R (R Z1525 u14 14) u62 62),(R (R Z1525 u14 14) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1566,Z4144,(R u1 Z92 1)⟩,⟨Z609,Z2056,Z609,Z609⟩,⟨Z1037,Z2841,Z1037,Z1037⟩,⟨(R u121 Z1268 121),Z3491,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z164,(R (R (R Z1632 u28 28) u64 64) u160 160),Z164,Z164⟩,⟨(R u78 Z815 78),(R u121 Z2516 121),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u85 Z1104 85),(R u121 Z2939 121),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),Z3613,(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u78 Z287 78),(R u107 Z1800 107),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z926,Z2643,Z926,Z926⟩,⟨(R u85 Z1159 85),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1432,Z3854,Z1432,Z1432⟩⟩,⟨⟨Z520,(R u103 (R u101 Z1986 101) 103),Z520,Z520⟩,⟨Z968,Z2765,Z968,Z968⟩,⟨Z1203,Z3322,Z1203,Z1203⟩,⟨Z1537,(R (R Z3973 u15 15) u79 79),Z1537,Z1537⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 (R u78 Z1542 78) 126),Z4057,(R u65 Z25 65)⟩,⟨(R u107 Z547 107),(R u103 (R u101 Z1998 101) 103),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z985 u81 81),(R u126 Z2797 126),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1217,Z3328,Z1217,Z1217⟩⟩,⟨⟨(R u65 Z117 65),Z1584,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z616,(R u107 (R Z2222 u105 105) 107),Z616,Z616⟩,⟨(R u21 Z1050 21),Z2863,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),Z3519,(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z177,Z1657,Z177,Z177⟩,⟨Z897,(R Z2589 u122 122),Z897,Z897⟩,⟨(R u21 Z1130 21),(R u121 (R u107 Z3037 107) 121),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1390,Z3668,Z1390,Z1390⟩⟩,⟨⟨Z405,(R (R (R Z1843 u44 44) u52 52) u164 164),Z405,Z405⟩,⟨Z936,Z2676,Z936,Z936⟩,⟨Z1189,Z3259,Z1189,Z1189⟩,⟨Z1447,Z3902,Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R u126 (R u78 Z1546 78) 126),Z4072,(R u34 (R u1 Z45 1) 34)⟩,⟨Z565,(R u48 Z2025 48),Z565,Z565⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2813,(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1222,Z3425,Z1222,Z1222⟩⟩,⟨⟨Z141,Z1597,Z141,Z141⟩,⟨(R u78 Z718 78),(R (R (R (R Z2408 u15 15) u39 39) u43 43) u45 45),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R u21 Z1077 21),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R Z1336 u122 122),Z3525,(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩,⟨⟨Z182,(R u42 (R u34 Z1727 34) 42),Z182,Z182⟩,⟨(R Z906 u17 17),Z2594,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u21 Z1141 21),(R u121 (R u107 Z3041 107) 121),(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨Z1421,Z3757,Z1421,Z1421⟩⟩,⟨⟨Z488,(R Z1867 u98 98),Z488,Z488⟩,⟨Z945,Z2683,Z945,Z945⟩,⟨Z1193,(R u126 Z3294 126),Z1193,Z1193⟩,⟨Z1501,(R (R Z3919 u15 15) u79 79),Z1501,Z1501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1558,Z4110,(R u65 Z69 65)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R u48 Z2031 48),(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z1019,(R (R Z2832 u39 39) u53 53),Z1019,Z1019⟩,⟨Z1228,Z3470,Z1228,Z1228⟩⟩,⟨⟨Z158,(R (R (R Z1628 u28 28) u64 64) u160 160),Z158,Z158⟩,⟨(R u48 Z797 48),(R (R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64) u176 176),(R u48 Z797 48),(R u48 Z797 48)⟩,⟨(R u21 Z1083 21),(R u121 Z2935 121),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1341,Z3598,Z1341,Z1341⟩⟩,⟨⟨Z186,(R (R (R Z1787 u33 33) u39 39) u43 43),Z186,Z186⟩,⟨Z922,(R (R (R Z2619 u52 52) u59 59) u179 179),Z922,Z922⟩,⟨(R Z1154 u151 151),Z3211,(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨Z1426,Z3820,Z1426,Z1426⟩⟩,⟨⟨Z499,(R u37 (R u34 Z1906 34) 37),Z499,Z499⟩,⟨Z956,(R Z2694 u124 124),Z956,Z956⟩,⟨Z1200,Z3318,Z1200,Z1200⟩,⟨Z1527,(R (R Z3965 u15 15) u79 79),Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1571,Z4147,(R u1 Z102 1)⟩,⟨Z612,(R u107 (R Z2217 u105 105) 107),Z612,Z612⟩,⟨Z1039,(R u103 Z2849 103),Z1039,Z1039⟩,⟨(R u121 Z1271 121),Z3500,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z172,Z1653,Z172,Z172⟩,⟨(R u78 Z817 78),Z2541,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u85 Z1106 85),(R u121 Z2941 121),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),Z3645,(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u103 Z333 103),Z1801,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z927,Z2644,Z927,Z927⟩,⟨(R u85 Z1168 85),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1434,Z3866,Z1434,Z1434⟩⟩,⟨⟨(R (R (R Z534 u9 9) u15 15) u43 43),(R u103 (R u101 Z1987 101) 103),(R (R (R Z534 u9 9) u15 15) u43 43),(R (R (R Z534 u9 9) u15 15) u43 43)⟩,⟨Z970,Z2766,Z970,Z970⟩,⟨Z1206,Z3323,Z1206,Z1206⟩,⟨(R u78 Z1538 78),(R (R Z3974 u15 15) u79 79),(R u78 Z1538 78),(R u78 Z1538 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u78 Z1543 78),Z4058,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u107 Z548 107),(R u103 (R u101 Z2000 101) 103),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z989,(R (R Z2802 u102 102) u117 117),Z989,Z989⟩,⟨Z1219,Z3351,Z1219,Z1219⟩⟩,⟨⟨(R u65 Z118 65),Z1586,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z617,(R u107 Z2258 107),Z617,Z617⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R (R (R Z1311 u10 10) u25 25) u28 28) u58 58) u154 154),Z3521,(R (R (R (R (R Z1311 u10 10) u25 25) u28 28) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z178,Z1658,Z178,Z178⟩,⟨Z898,(R (R Z2591 u98 98) u122 122),Z898,Z898⟩,⟨(R u21 Z1131 21),(R u121 Z3038 121),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1391,Z3670,Z1391,Z1391⟩⟩,⟨⟨(R u65 Z434 65),Z1853,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z941,Z2677,Z941,Z941⟩,⟨Z1190,Z3260,Z1190,Z1190⟩,⟨(R u21 Z1449 21),Z3903,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1553,Z4075,(R u65 Z63 65)⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R u48 Z2026 48),(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2815,(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1223,Z3427,Z1223,Z1223⟩⟩,⟨⟨Z149,Z1606,Z149,Z149⟩,⟨Z777,(R u107 (R u103 Z2425 103) 107),Z777,Z777⟩,⟨(R u21 Z1078 21),Z2889,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R Z1337 u122 122),Z3545,(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩,⟨⟨Z183,(R u42 (R u34 Z1729 34) 42),Z183,Z183⟩,⟨(R Z908 u17 17),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u21 Z1142 21),(R u126 (R u121 Z3132 121) 126),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1422,Z3811,Z1422,Z1422⟩⟩,⟨⟨(R u78 Z491 78),(R Z1868 u98 98),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z946,Z2685,Z946,Z946⟩,⟨Z1195,Z3299,Z1195,Z1195⟩,⟨Z1511,Z3932,Z1511,Z1511⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1560,Z4113,(R u1 Z90 1)⟩,⟨Z594,(R u103 Z2043 103),Z594,Z594⟩,⟨Z1033,(R u103 Z2838 103),Z1033,Z1033⟩,⟨Z1230,Z3488,Z1230,Z1230⟩⟩,⟨⟨Z160,(R (R (R Z1629 u28 28) u64 64) u160 160),Z160,Z160⟩,⟨(R (R Z798 u14 14) u15 15),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),(R (R Z798 u14 14) u15 15),(R (R Z798 u14 14) u15 15)⟩,⟨(R u21 Z1085 21),(R u121 Z2936 121),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1358,Z3602,Z1358,Z1358⟩⟩,⟨⟨Z187,(R u107 (R u103 Z1796 103) 107),Z187,Z187⟩,⟨Z923,Z2641,Z923,Z923⟩,⟨(R u85 Z1157 85),Z3231,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1428,Z3823,Z1428,Z1428⟩⟩,⟨⟨(R u78 Z502 78),(R u37 (R u34 Z1911 34) 37),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R Z959 u17 17),(R Z2698 u124 124),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1201,Z3319,Z1201,Z1201⟩,⟨(R u78 Z1529 78),(R (R Z3966 u15 15) u79 79),(R u78 Z1529 78),(R u78 Z1529 78)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1577 u15 15),Z4150,(R u1 Z103 1)⟩,⟨Z613,(R u107 (R Z2218 u105 105) 107),Z613,Z613⟩,⟨Z1040,Z2850,Z1040,Z1040⟩,⟨(R u121 Z1274 121),Z3501,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨Z174,Z1654,Z174,Z174⟩,⟨Z820,(R u34 Z2560 34),Z820,Z820⟩,⟨(R u85 Z1108 85),(R u121 Z2943 121),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z3661,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z400,(R u107 (R u103 Z1808 103) 107),Z400,Z400⟩,⟨Z929,Z2645,Z929,Z929⟩,⟨(R u85 Z1169 85),Z3247,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨Z1437,Z3868,Z1437,Z1437⟩⟩,⟨⟨(R (R (R Z538 u9 9) u15 15) u43 43),(R u103 (R u101 Z1988 101) 103),(R (R (R Z538 u9 9) u15 15) u43 43),(R (R (R Z538 u9 9) u15 15) u43 43)⟩,⟨Z971,(R (R Z2778 u53 53) u62 62),Z971,Z971⟩,⟨Z1213,Z3325,Z1213,Z1213⟩,⟨(R u126 Z1539 126),(R (R Z3977 u15 15) u79 79),(R u126 Z1539 126),(R u126 Z1539 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2696955 ok2696955)
