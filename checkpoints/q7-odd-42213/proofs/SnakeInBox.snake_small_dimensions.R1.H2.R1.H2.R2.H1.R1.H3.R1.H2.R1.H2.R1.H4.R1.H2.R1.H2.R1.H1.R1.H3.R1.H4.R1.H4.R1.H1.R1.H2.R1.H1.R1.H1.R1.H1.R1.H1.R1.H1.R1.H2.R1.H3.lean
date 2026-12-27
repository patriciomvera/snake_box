import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 62126769446957) (lf 120960776315028) (lf 3260715)) (node (lf 1207006484530069517) (lf 8254890043) (lf 123710025195735) (lf 3309935)) (node (lf 7969822190145161560200) (lf 46734412128261) (lf 7315693645) (lf 125357211287616)) (node (lf 127004935774343) (lf 14832738501) (lf 7248511036) (lf 127004935774343))) (node (node (lf 13221601413) (lf 132503030833297) (lf 119311441764553) (lf 3326269)) (node (lf 3422740499) (lf 12685107381) (lf 8302034753247350751392) (lf 98966247473176)) (node (lf 1297089471455625232) (lf 56630151028807) (lf 13503584177088541343790) (lf 139652204838996)) (node (lf 8560118005452542083208) (lf 14027448519) (lf 141304291655872) (lf 8560118005452542083208))) (node (node (lf 13356032135) (lf 3557179428) (lf 6376087635) (lf 3162443)) (node (lf 12147925125) (lf 11732696719620923899950) (lf 128108474179749) (lf 1736788)) (node (lf 55528894308389) (lf 1035941177416278150) (lf 141303419314385) (lf 55528894308389)) (node (lf 11879686309) (lf 53331750363153) (lf 3195149) (lf 11879686309))) (node (node (lf 79791760533807327459983364) (lf 106115288719541) (lf 14832853205) (lf 3162463)) (node (lf 118207768879251) (lf 35738154827808) (lf 132506789404901) (lf 125356405981236)) (node (lf 25841275035655) (lf 8560262142083443769480) (lf 2089143) (lf 25841275035655)) (node (lf 4228243471) (lf 123709085524113) (lf 3244321) (lf 4228243471)))) (node (node (node (lf 1106053) (lf 62126769446929) (lf 1761367) (lf 3211569)) (node (lf 918828891648401540) (lf 12819325083) (lf 1144037465621479630) (lf 3219847)) (node (lf 14698373275) (lf 11953940565911115702276) (lf 131957301805228) (lf 116561655005256)) (node (lf 26940786663461) (lf 15906480269) (lf 69826438225983) (lf 26940786663461))) (node (node (lf 1105927) (lf 132504104607889) (lf 119311441666201) (lf 3309887)) (node (lf 10268876947) (lf 12685058221) (lf 9445746396616225063072) (lf 116558433779736)) (node (lf 15100813465) (lf 56630687948871) (lf 1974385) (lf 131955757547606)) (node (lf 483373) (lf 8781650092566125265038) (lf 3227907) (lf 483373))) (node (node (lf 40133852209159) (lf 101167217803412) (lf 122060556427418) (lf 3293515)) (node (lf 1237015) (lf 106115691372719) (lf 129757741613220) (lf 1884262)) (node (lf 10773132750418941878276) (lf 44535120453641) (lf 9445818464107209818288) (lf 10773132750418941878276)) (node (lf 11611185293) (lf 101553901283135817486237712) (lf 3211543) (lf 11611185293))) (node (node (lf 92919001325703) (lf 106115288719513) (lf 14832804045) (lf 3318163)) (node (lf 1253401) (lf 9445602264933595545760) (lf 132506789404841) (lf 109963377180726)) (node (lf 56627600613383) (lf 181425459019852) (lf 1040507) (lf 56627600613383)) (node (lf 12819243183) (lf 6107603027) (lf 3195173) (lf 12819243183)))) (node (node (node (lf 4630618117) (lf 106114751783081) (lf 52232641372183) (lf 3227955)) (node (lf 1771031555610981269512) (lf 4094124085) (lf 53332689952801) (lf 105562780467216)) (node (lf 990895282853200012) (lf 117111478853765) (lf 62129856897103) (lf 126457259802696)) (node (lf 26391030841380) (lf 7449747535) (lf 69826371108926) (lf 26391030841380))) (node (node (lf 2617434119) (lf 3959873587) (lf 123709622395033) (lf 3195205)) (node (lf 14295408787) (lf 35738356211759) (lf 59930162520133) (lf 126454038577176)) (node (lf 123705863905425) (lf 12027736550504451858438) (lf 62129789829200) (lf 131956428636256)) (node (lf 1532077) (lf 62128917192783) (lf 3318163) (lf 1532077))) (node (node (lf 22541666164741) (lf 34638307680279) (lf 6241869909) (lf 3293521)) (node (lf 47830433718279) (lf 35738356260913) (lf 61029808365607) (lf 100066832859176)) (node (lf 125905692598437) (lf 40136872591368) (lf 1007699) (lf 125905692598437)) (node (lf 1433647) (lf 114912858284177) (lf 3326231) (lf 1433647))) (node (node (lf 92918464454789) (lf 101716973658265) (lf 53332690001999) (lf 3342691)) (node (lf 17593863946248) (lf 1613893) (lf 132506789159081) (lf 125356540198966)) (node (lf 10846928735012546469894) (lf 5436448837) (lf 8523833403) (lf 10846928735012546469894)) (node (lf 26941189333009) (lf 6107586579) (lf 3162407) (lf 26941189333009)))) (node (node (node (lf 11074084997) (lf 106114751766697) (lf 51682885550102) (lf 3195197)) (node (lf 7674566190327676371080) (lf 4094074925) (lf 53332622835744) (lf 125353990062096)) (node (lf 53328528744465) (lf 1026932878649892996) (lf 69826438291535) (lf 123159530176596)) (node (lf 101716168335525) (lf 7449862223) (lf 141304358772929) (lf 101716168335525))) (node (node (lf 11208302727) (lf 1482805) (lf 1794139) (lf 3211591)) (node (lf 14295441557) (lf 69823216672815) (lf 59380406698052) (lf 1474612)) (node (lf 29140078370853) (lf 113812943986823) (lf 132507192107217) (lf 131956831289446)) (node (lf 7315267629) (lf 44535388905489) (lf 3211529) (lf 7315267629))) (node (node (lf 40133852274697) (lf 34088551858198) (lf 6241820749) (lf 3277139)) (node (lf 10256632912558071889926) (lf 35738289143856) (lf 60480052543526) (lf 105565196386356)) (node (lf 810742502202318980) (lf 8560262142083443769540) (lf 679987) (lf 810742502202318980)) (node (lf 7449485359) (lf 132505178579145) (lf 3293467) (lf 7449485359))) (node (node (lf 92919001391241) (lf 864792845495894168) (lf 69825364418639) (lf 3309933)) (node (lf 7969714099905612644488) (lf 55531042054213) (lf 7584194661) (lf 109964048269376)) (node (lf 96218610196615) (lf 7315497029) (lf 7315628093) (lf 96218610196615)) (node (lf 35737416605737) (lf 6174711890) (lf 3326247) (lf 35737416605737))))) (node (node (node (node (lf 155653) (lf 35737416572945) (lf 118761551593620) (lf 3309867)) (node (lf 1207006484530044932) (lf 4228341811) (lf 140202833862875) (lf 3342703)) (node (lf 155035032051730) (lf 55531042021381) (lf 7315693613) (lf 126456722931776)) (node (lf 819750800968704134) (lf 15906480325) (lf 2089087) (lf 819750800968704134))) (node (node (lf 11074183301) (lf 106114751733905) (lf 119311441764505) (lf 3162431)) (node (lf 5570224147) (lf 106115557138605) (lf 9445746397716005191840) (lf 100065759117336)) (node (lf 1297089473536073744) (lf 56630687899719) (lf 13503584176538181550126) (lf 123159664394326)) (node (lf 8560118009301034123400) (lf 14966989007) (lf 3162371) (lf 8560118009301034123400))) (node (node (lf 1122313) (lf 4026966052) (lf 4501428942933745877018) (lf 3195211)) (node (lf 14295408773) (lf 11732696719070832541742) (lf 129757943210180) (lf 1753174)) (node (lf 55528088969221) (lf 1646665) (lf 132506789224625) (lf 55528088969221)) (node (lf 12685025453) (lf 62127843385361) (lf 3293453) (lf 12685025453))) (node (node (lf 79791760605864921497911300) (lf 101717107974313) (lf 123709890928845) (lf 3211615)) (node (lf 100615582834823) (lf 141300197695665) (lf 128108608659657) (lf 131953475846196)) (node (lf 56628003282983) (lf 8560262142083443753096) (lf 1892567) (lf 56628003282983)) (node (lf 7449600047) (lf 132505178546321) (lf 3293473) (lf 7449600047)))) (node (node (node (lf 9798992004) (lf 91880723694654925561987088) (lf 52232641470535) (lf 3244337)) (node (lf 1216014783430647814) (lf 1548349) (lf 1843297) (lf 83572547584016)) (node (lf 10805797013) (lf 117111747322053) (lf 130307430383788) (lf 117661166649416)) (node (lf 22542605918217) (lf 1695823) (lf 69827176546398) (lf 22542605918217))) (node (node (lf 1543577607) (lf 3691421747) (lf 123709622493385) (lf 3326271)) (node (lf 99516071190675) (lf 1564735) (lf 6913040483) (lf 117657945423896)) (node (lf 12953329809) (lf 56630687883271) (lf 62129856946257) (lf 139652339056726)) (node (lf 483375) (lf 1712209) (lf 3252619) (lf 483375))) (node (node (lf 40134925950983) (lf 103366241058964) (lf 1810525) (lf 3342667)) (node (lf 30238247673875) (lf 140200686117047) (lf 1062977070777794724) (lf 1966192)) (node (lf 10773348923201055662084) (lf 44535120437257) (lf 9445818464106941382832) (lf 10773348923201055662084)) (node (lf 15906218149) (lf 101553901350691461298487312) (lf 3227927) (lf 15906218149))) (node (node (lf 110511187370119) (lf 101717107875993) (lf 1826911) (lf 3162467)) (node (lf 18143619768329) (lf 9445602264933595480224) (lf 132506789388489) (lf 116560447045686)) (node (lf 30239724199943) (lf 1695949) (lf 1007707) (lf 30239724199943)) (node (lf 11745419407) (lf 5704933395) (lf 3227941) (lf 11745419407)))) (node (node (node (lf 4630814725) (lf 132503030849705) (lf 51682885648454) (lf 3309875)) (node (lf 2951695242168969052172) (lf 35738221977645) (lf 53332555735073) (lf 109960827043856)) (node (lf 990895282853150860) (lf 125908377247941) (lf 62129856897071) (lf 131954818023496)) (node (lf 22542538801160) (lf 6375989319) (lf 1153061708313116862) (lf 22542538801160))) (node (node (lf 4764917767) (lf 3691405331) (lf 1008925627905638600) (lf 3227973)) (node (lf 117110136283283) (lf 69823350956087) (lf 59930162520101) (lf 131951596797976)) (node (lf 123708011454617) (lf 12027736550504854511622) (lf 62129789829168) (lf 139653010145376)) (node (lf 12483674284) (lf 53331750412305) (lf 3326211) (lf 12483674284))) (node (node (lf 40133852209157) (lf 30239992635415) (lf 53332555767885) (lf 3342673)) (node (lf 47832447000599) (lf 35738356260897) (lf 56631493189671) (lf 105564391079976)) (node (lf 99517145063557) (lf 43985364631560) (lf 1007667) (lf 99517145063557)) (node (lf 3288719399) (lf 132506252353743) (lf 3162395) (lf 3288719399))) (node (node (lf 92919001325701) (lf 106115288604825) (lf 69825498701911) (lf 3178861)) (node (lf 2147688456) (lf 46734412161093) (lf 1080992019110461608) (lf 126456051843126)) (node (lf 10847144907794660253702) (lf 6241787981) (lf 8255135803) (lf 10847144907794660253702)) (node (lf 62125695688745) (lf 12470404365078758055954) (lf 3211559) (lf 62125695688745)))) (node (node (node (lf 13221568645) (lf 132503030833321) (lf 14967038103) (lf 3244349)) (node (lf 7674638256168252833928) (lf 11658630518499585720364) (lf 53332488618016) (lf 126453501706256)) (node (lf 53330676293657) (lf 1026937276964839556) (lf 69826438291503) (lf 125358553464916)) (node (lf 97318121808009) (lf 6375989263) (lf 141303419248833) (lf 97318121808009))) (node (node (lf 13355786375) (lf 33538661834789) (lf 6376104027) (lf 3227975)) (node (lf 99516071190661) (lf 11732417495893935570990) (lf 59380406698020) (lf 1490998)) (node (lf 24741763391493) (lf 127008023060679) (lf 141303419363561) (lf 139653412798566)) (node (lf 4094009381) (lf 62128917192781) (lf 3227913) (lf 4094009381))) (node (node (lf 40134926016521) (lf 30239925518358) (lf 12839366271999406669900) (lf 3178845)) (node (lf 10256777027746147745798) (lf 35738289143840) (lf 56631426072614) (lf 109963242962996)) (node (lf 1026915284316102788) (lf 7969930299079227113608) (lf 67076786634802) (lf 1026915284316102788)) (node (lf 4228243495) (lf 132506252353741) (lf 3326235) (lf 4228243495))) (node (node (lf 110511187435657) (lf 1531963) (lf 12913153249393756520526) (lf 3342701)) (node (lf 7969822190145161576596) (lf 46734143692805) (lf 7584194637) (lf 116561118134336)) (node (lf 127005338443943) (lf 7315628109) (lf 8188166236) (lf 127005338443943)) (node (lf 26941055115281) (lf 5704925252) (lf 3162411) (lf 26941055115281))))) (node (node (node (node (lf 155655) (lf 62126769446953) (lf 120960574849172) (lf 3326251)) (node (lf 9731940485) (lf 4228341787) (lf 123710025162959) (lf 3252619)) (node (lf 155037179535378) (lf 11953868503918762827780) (lf 13429734148748914294828) (lf 131954281152576)) (node (lf 1035927981531652230) (lf 13758931085) (lf 69827243663423) (lf 1035927981531652230))) (node (node (lf 13221666949) (lf 132504104607913) (lf 123709622509769) (lf 3211583)) (node (lf 369322658980085779) (lf 12953559221) (lf 9445746397716005126304) (lf 105563317338136)) (node (lf 10805780625) (lf 47833655336967) (lf 132507192058063) (lf 125358687682646)) (node (lf 8560118009301034107016) (lf 14027448463) (lf 3187075) (lf 8560118009301034107016))) (node (node (lf 40133315338247) (lf 103366442524836) (lf 14967087323) (lf 3244363)) (node (lf 14295670933) (lf 106115691405495) (lf 129757943210148) (lf 1835104)) (node (lf 55528894341157) (lf 44535120453701) (lf 9445818464107210014928) (lf 55528894341157)) (node (lf 15906250925) (lf 62128917192721) (lf 3293455) (lf 15906250925))) (node (node (lf 92918464454791) (lf 101717107974297) (lf 15101305045) (lf 3277151)) (node (lf 118207768879239) (lf 7121298999747529801888) (lf 128108608659625) (lf 139650057355316)) (node (lf 30239321546759) (lf 745549) (lf 1892535) (lf 30239321546759)) (node (lf 4058562945784431820814) (lf 8855446076609906966672) (lf 3326241) (lf 4058562945784431820814)))) (node (node (node (lf 2483101701) (lf 91882494582086001678942224) (lf 52232641470487) (lf 3309873)) (node (lf 1187857) (lf 35738222026805) (lf 53332690051153) (lf 1179664)) (node (lf 14832607393) (lf 125907840344261) (lf 1957999) (lf 123158724870216)) (node (lf 26940786663433) (lf 5436465223) (lf 69827176546366) (lf 26940786663433))) (node (node (lf 2617319431) (lf 3959857203) (lf 123709622493337) (lf 3350935)) (node (lf 117108257235091) (lf 35738356244535) (lf 194620404039779) (lf 123155503644696)) (node (lf 15100813457) (lf 12027664488512367419398) (lf 62129856946225) (lf 125359358771296)) (node (lf 163831125229612) (lf 53331750412361) (lf 3260675) (lf 163831125229612))) (node (node (lf 13745036271621) (lf 846777897163456660) (lf 53332555817045) (lf 3178833)) (node (lf 47830433718291) (lf 140200686117039) (lf 1892455) (lf 2080894)) (node (lf 10773348927599370608644) (lf 43985364631620) (lf 9445818463007429755056) (lf 10773348927599370608644)) (node (lf 15906349229) (lf 123709085573321) (lf 3277079) (lf 15906349229))) (node (node (lf 110512261111943) (lf 106115288703145) (lf 53332690034775) (lf 3228003)) (node (lf 2147688470) (lf 9445602264933327044768) (lf 132506789388457) (lf 117659958689846)) (node (lf 56628540203047) (lf 1794253) (lf 1007675) (lf 56628540203047)) (node (lf 1450033) (lf 6107619411) (lf 3309861) (lf 1450033)))) (node (node (node (lf 306264566675865605) (lf 106114751783057) (lf 51682885648406) (lf 3326259)) (node (lf 114910844690577) (lf 4362575925) (lf 53332622934096) (lf 117657408552976)) (node (lf 1318945) (lf 125908377182341) (lf 69826572574799) (lf 139651399532616)) (node (lf 26391030841352) (lf 7449731143) (lf 141304358904033) (lf 26391030841352))) (node (node (lf 4765048839) (lf 3959840787) (lf 1008925627905638552) (lf 3293509)) (node (lf 10268876933) (lf 69823350956079) (lf 55531981545509) (lf 139648178307096)) (node (lf 123708011454609) (lf 118211393167559) (lf 62129789599792) (lf 131956697071716)) (node (lf 3288703013) (lf 53331750395977) (lf 3350935) (lf 3288703013))) (node (node (lf 40134925950981) (lf 34638307581975) (lf 6510321749) (lf 3162451)) (node (lf 47832446984211) (lf 35738356162593) (lf 61029808136231) (lf 123156577386536)) (node (lf 125906229469349) (lf 43985364615176) (lf 811091) (lf 125906229469349)) (node (lf 4228259887) (lf 123709085573265) (lf 3195163) (lf 4228259887))) (node (node (lf 110511187370117) (lf 864792845495992488) (lf 69825498701903) (lf 3195245)) (node (lf 119307280507017) (lf 55530505183301) (lf 1080992019110232232) (lf 131953610063926)) (node (lf 10847144912193109417990) (lf 7315529805) (lf 8255283293) (lf 10847144912193109417990)) (node (lf 62126769446959) (lf 1744981) (lf 3227943) (lf 62126769446959)))) (node (node (node (lf 10000375941) (lf 106114751766673) (lf 999917878962077846) (lf 3277117)) (node (lf 1204243) (lf 106115557187765) (lf 141302345490653) (lf 1245208)) (node (lf 53330676293649) (lf 1630279) (lf 61029808201775) (lf 126458065109076)) (node (lf 8560118009301034123428) (lf 7449731087) (lf 141304291786976) (lf 8560118009301034123428))) (node (node (lf 10134610055) (lf 32988906012708) (lf 6241869907) (lf 3293511)) (node (lf 117108257235077) (lf 11732696719620923932726) (lf 55531914428452) (lf 1572928)) (node (lf 55528357437477) (lf 118210990497927) (lf 141303419347153) (lf 139654083887216)) (node (lf 7315234853) (lf 53331750395921) (lf 3293449) (lf 7315234853))) (node (node (lf 40134926082057) (lf 34088551759894) (lf 123709890978005) (lf 3293533)) (node (lf 10256777044238822162438) (lf 292768064666468384) (lf 60480052314150) (lf 116560312827956)) (node (lf 1368103) (lf 8560226109437932765320) (lf 2089191) (lf 1368103)) (node (lf 3154436111) (lf 123709085556881) (lf 3178785) (lf 3154436111))) (node (node (lf 110512261177481) (lf 4228358203) (lf 12913288357932669026382) (lf 3211631)) (node (lf 7969822186296669536392) (lf 55530236715013) (lf 7584194605) (lf 117660629778496)) (node (lf 100616656707719) (lf 14027432133) (lf 8188166204) (lf 100616656707719)) (node (lf 62125695672361) (lf 6174711876) (lf 3195179) (lf 62125695672361))))) (node (node (node (node (lf 141838207991812) (lf 62125695639569) (lf 990910679573102740) (lf 3178801)) (node (lf 11611021453) (lf 4501284810151336230938) (lf 140202833862863) (lf 3187075)) (node (lf 155037179789339) (lf 11953940561512800755716) (lf 132507057823917) (lf 139650862661696)) (node (lf 1384489) (lf 15906611405) (lf 69827243532351) (lf 1384489))) (node (node (lf 13221798021) (lf 132503030800529) (lf 123709622509721) (lf 3277119)) (node (lf 10134659219) (lf 12953559213) (lf 9445746397715736690848) (lf 109961363914776)) (node (lf 12953329817) (lf 56629748359175) (lf 140203907735759) (lf 126458199326806)) (node (lf 385069) (lf 13893165199) (lf 3195139) (lf 385069))) (node (node (lf 22541666164743) (lf 103366442524820) (lf 14967070875) (lf 3260747)) (node (lf 117110136283269) (lf 140200686117051) (lf 127558718357668) (lf 1867876)) (node (lf 55528894275589) (lf 40136939708425) (lf 8892402629997261095088) (lf 55528894275589)) (node (lf 12684992677) (lf 101553310987325458780586000) (lf 3162391) (lf 12684992677))) (node (node (lf 110510650499207) (lf 106115288719529) (lf 15101305037) (lf 3293535)) (node (lf 118209782161559) (lf 9445602264933595545776) (lf 132506789404873) (lf 105565330604086)) (node (lf 56628540153895) (lf 745551) (lf 1761463) (lf 56628540153895)) (node (lf 11879702695) (lf 5839167571) (lf 3178789) (lf 11879702695)))) (node (node (node (lf 4630585349) (lf 91882494649641645491191824) (lf 47834326425623) (lf 3326257)) (node (lf 44533509529617) (lf 4362575931) (lf 53332690051105) (lf 100065222246416)) (node (lf 990895282853200020) (lf 125908377215173) (lf 69826572574823) (lf 125357748158536)) (node (lf 26940786647049) (lf 6376005711) (lf 69827176415294) (lf 26940786647049))) (node (node (lf 4764803079) (lf 3557187603) (lf 119311307448473) (lf 3178821)) (node (lf 12147925139) (lf 69823350956091) (lf 1876069) (lf 125354526933016)) (node (lf 15101075617) (lf 12027736546106405347334) (lf 62129722499121) (lf 126458870415456)) (node (lf 1433773) (lf 62127843434569) (lf 3293443) (lf 1433773))) (node (node (lf 40133315338245) (lf 1499191) (lf 6510321755) (lf 3211601)) (node (lf 30238247673863) (lf 1581121) (lf 61029808365639) (lf 98967321215016)) (node (lf 99517413531813) (lf 360328107062231048) (lf 1007715) (lf 99517413531813)) (node (lf 15906218125) (lf 132505178595529) (lf 3293463) (lf 15906218125))) (node (node (lf 84122371432581) (lf 106115288703129) (lf 69825498701915) (lf 3309923)) (node (lf 1677901832) (lf 9445602263833815416992) (lf 128108474212521) (lf 123157516910646)) (node (lf 56628540137479) (lf 14631420108) (lf 8523833435) (lf 56628540137479)) (node (lf 35737416622121) (lf 5839151123) (lf 3326245) (lf 35737416622121)))) (node (node (node (lf 10000343173) (lf 132504104607919) (lf 47834259308566) (lf 3178813)) (node (lf 6493974569610265067656) (lf 4362575917) (lf 53332622934048) (lf 123154966773776)) (node (lf 35736342700049) (lf 954875284611965060) (lf 69826572574767) (lf 117661971955796)) (node (lf 26391030824968) (lf 5302181903) (lf 141304358904001) (lf 26391030824968))) (node (node (lf 10134560903) (lf 11289668611578937106450) (lf 1008925627905540248) (lf 3342661)) (node (lf 12147957909) (lf 69823216705591) (lf 59930162274341) (lf 1376296)) (node (lf 1351717) (lf 127007486189767) (lf 62129655382064) (lf 139653278580836)) (node (lf 4094042157) (lf 62127843418185) (lf 3178761) (lf 4094042157))) (node (node (lf 22541666230281) (lf 34088551858214) (lf 6510321741) (lf 3227987)) (node (lf 47832446984199) (lf 35738221944865) (lf 60480052543558) (lf 100067638165556)) (node (lf 125906229436549) (lf 119311039013063) (lf 811059) (lf 125906229436549)) (node (lf 3288719375) (lf 123709085556937) (lf 3277083) (lf 3288719375))) (node (node (lf 110512261111941) (lf 833265998702641304) (lf 69825364451415) (lf 3244397)) (node (lf 6789122479188201341064) (lf 42336097181701) (lf 1941613) (lf 139650191573046)) (node (lf 100617059377319) (lf 6241755205) (lf 8255152189) (lf 100617059377319)) (node (lf 62125695688721) (lf 50583239802948) (lf 3309863) (lf 62125695688721)))) (node (node (node (lf 11074117765) (lf 132504104607917) (lf 123709622509781) (lf 3309885)) (node (lf 1812127763) (lf 12953559227) (lf 9445746397716005191888) (lf 92369177608216)) (node (lf 1297071879269580816) (lf 47834058006599) (lf 13503521126143398363182) (lf 131955623329876)) (node (lf 8560081976655523119240) (lf 4058707078566841466894) (lf 141304291786944) (lf 8560081976655523119240))) (node (node (lf 11208417415) (lf 4026966066) (lf 8255152219) (lf 3342663)) (node (lf 117110136316053) (lf 11732696719620923932718) (lf 59380406452260) (lf 1638472)) (node (lf 29139809902597) (lf 127007083520135) (lf 132507057660081) (lf 29139809902597)) (node (lf 7315365933) (lf 62128917192777) (lf 3326217) (lf 7315365933))) (node (node (lf 79790579942186610048679940) (lf 855785096552431766) (lf 15101305051) (lf 3342685)) (node (lf 100615582834835) (lf 35738289045536) (lf 1071984270166769830) (lf 123157382692916)) (node (lf 30239724216359) (lf 8560262138234951729288) (lf 2089175) (lf 30239724216359)) (node (lf 7449468967) (lf 132506252353737) (lf 3211553) (lf 7449468967))) (node (node (lf 110512261243017) (lf 4094124083) (lf 12913288357382577635406) (lf 3285391)) (node (lf 7969822190145161576584) (lf 55531042086981) (lf 62129722466349) (lf 123158187999296)) (node (lf 127005875314855) (lf 15906513101) (lf 8188035132) (lf 127005875314855)) (node (lf 35737416605713) (lf 120960776315076) (lf 3244331) (lf 35737416605713))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104a39fc3230825 0x163a3a0c32908e2 0xf9c20a47438ad2 0x15ec2a883f68e8b) (w 0xb1c16681b28e8f 0x1d262a8858e858f 0x91a3a5c22b047d 0x10623a6c2a504de)) (q (w 0x144003474f8646 0x57c12b4751808e 0x17fc0a581ad0572 0x16a42d285ab0bce) (w 0x3b23a9c0070b46 0x143c2c6475581a6 0x1d662a982588eaf 0x9623adc5590829))) (q (q (w 0xf9c1fc475d8456 0x1d862b4857e8ebf 0x1d8e24283350839 0x1d9606383110805) (w 0x1d9e138826f0da5 0x10023b4c4ab09ad 0x1a24321476b817e 0x1dbe09986c48edb)) (q (w 0x1c623b8c5990945 0x1c223b9c70d085e 0x1dce3b98431085a 0x1bea3bac5550979) (w 0x1b9a3bbc6f9085e 0x1b423bcc6d304d6 0x1de63bc826904e6 0x9023bdc5690b15)))) (q (q (q (w 0x15442c5477d8456 0x1a923c0c4130eff 0x1e0e3b3869f04da 0x1bfa3c2c30b07fd) (w 0x1cca3c3c6f90862 0x1b123c4c7150862 0x16323c5c6bf0862 0xcf420e478d8ad2)) (q (w 0x1ba421786ea8f1f 0x1e4e159858e8f23 0x1af22eac6890ba9 0x172406d4795824e) (w 0x1e6610c81b28f2f 0x1df23cdc2730d6d 0x77412b479d801a 0xc2c20341dd83c2))) (q (q (w 0x1e7e11282ee83c3 0x173a3d0c3df0951 0x9cc36745b18b62 0x1c822e7c7670db2) (w 0x19223b3c6e5017e 0x6b41b486030cd2 0xe5c1ce87808f47 0xb9e11282e6872f)) (q (w 0xe760d685b50c09 0x12f2302c3e707f5 0x1a142e547818aae 0x2dc05c86dc8b97) (w 0x1b3c13586d68dbb 0x9c413286d08d9f 0xdf41b046cf8d9e 0x16d42e8437d86be))))) (q (q (q (q (w 0x6ca3d2c0d90ba3 0xacc16f41c18382 0x1ea627c86ae8f4f 0x1eae36f81330db1) (w 0x1bfa3d6c4ab0979 0x1b123d7c129024e 0x12043c747b18252 0x1ece2b7858e8f1f)) (q (w 0x6b23dac55907f5 0x143c2c846038c06 0x394070800a8f6f 0x38c06f800a8f73) (w 0x13c411281a28f77 0x1efe23481e08f7b 0x95a3e0c07b01f1 0x2d408047c38566))) (q (q (w 0x1f1e18784c68f8b 0x19f23e4c559047d 0x147c3e5c3690eda 0x1f3e09b81908f9b) (w 0x1a2a3e8c5530f25 0x1a142d447d380b6 0x1f5e00385ff0fab 0x130c26381cb0a11)) (q (w 0x1c3ea86448397 0x8ac11e47d586d2 0x1f6e34286448fb3 0x104a3eec54f0975) (w 0x8ac12b47df88e6 0x1f8e0a084bc8fc3 0x12e22d9c5b50b65 0x1f961fb85b58aaa)))) (q (q (q (w 0x6423f3c0af048d 0xf9c20947e98282 0x1fb62b4857a8fd7 0xba23f7c2b30fc1) (w 0xa2c17547f1858a 0x1fd61df849a8fe7 0x10623fbc29505c1 0x13f42be47f981a6)) (q (w 0x1ff6296857c8ff7 0xfe23ffc2f907ed 0x16a400348018aa2 0x15641fc48038b56) (w 0x13e438948058482 0x15c07848078e1e 0x202e02e83509013 0x1b6e36d82f90dc1))) (q (q (w 0x1a0a370c2950afd 0x324076480d873a 0x1bc417c86e8901f 0x204e1bc857a9023) (w 0xd4a40ac2ab0b19 0x1c3a40bc05d077e 0x6b240cc30305f6 0x154c11f47d78fae)) (q (w 0x1b8637082951037 0x6b240ec3bf0699 0x155c12b45ff8bfe 0xfe42a8857a903f) (w 0x208e2a784b89043 0x6ca322c64506d1 0xa840d9429d853a 0x15442bf42a98552)))))) (q (q (q (q (q (w 0x1ed4120482587ee 0x71e0e38246904f 0x16a62d585a90ea1 0x1a2d5c5530b1d) (w 0x3c22d1c5a50b46 0x1f3c26345a5819e 0x147c157880c8ea3 0x1f3e2c5858f03c6)) (q (w 0x96a414c22b04b5 0x131a415c4170ab2 0x156420b482d862a 0x20c627c857a905f) (w 0x15fa419c1410325 0x174a41ac23f0aa6 0x17441945d38d0e 0x1b9c0bf86d2906f))) (q (q (w 0x1be037809882ff 0x26627e82990af9 0x1b4e1b4876d0cc5 0x214037476d88fe) (w 0x21603f810080df 0xa7241cc20305c1 0x13dc262429d8546 0x9042ab84ba9077)) (q (w 0x20fe02e8194907b 0x105c420c55509ad 0x21161e183529087 0x6ca423c50f0b15) (w 0x6ca424c2c50592 0xbb417481c3053e 0x17402b86928387 0xa7c15381b29097)))) (q (q (q (w 0x213e17884c8909b 0x18c2428c4ab09b1 0x214e32786318d12 0x21560d8815b0489) (w 0x1e8a42bc12f05dd 0x136a42cc5190a36 0xb24426485b8aaa 0x1fc242ec2ed05de)) (q (w 0x87c10b81b3109a 0x153c26b47f190ba 0x21861eb84a890bf 0x129a431c3d3094d) (w 0x128a432c3d3090a 0x1f12433c48108be 0x13e42be486980ea 0x21b627c84be90d7))) (q (q (w 0x6ca437c3c306a9 0xbbc16282c9043e 0xc8c26d421f85d2 0x216c20b48718956) (w 0x21d6225876090e7 0x932162c2c50365 0x104a43bc0170032 0x105a43cc32310b6)) (q (w 0x7a40e0487b8646 0x7a605f84028383 0x1a43ec50f0ef5 0x120420e45b38b66) (w 0x220602d835490ff 0x14da441c2170539 0xb2414e48858786 0x137214ec2ef05da))))) (q (q (q (q (w 0x71c12448878646 0x574155825e838f 0x222e28785329113 0x44a446c1e704bd) (w 0x12ac26d488f803e 0xf7c27383609123 0x1c4c10386929127 0x225e1e1868a912b)) (q (w 0xb26164888d05d9 0x224a00dc01b0805 0x1f6c319433f867e 0x223618387db86d2) (w 0x87e14e8883043d 0x7e00f81c902b5 0x7a214ec4250ec5 0x2dc3a641e98846))) (q (q (w 0x1be092806e8e9b 0x1a1cbc479072d 0x169c00345af8b5e 0x1e2d680068b4f) (w 0x6b22d6c5fb0359 0x18040d645fb8bfa 0x17f63088236835b 0x8da300c613046d)) (q (w 0x19041b442378c2a 0x184e32183688c23 0xda230ac64706d1 0x192c1b446418c92) (w 0x190e32b83f286d3 0xfca323c65907e5 0x19b425643f38caa 0x192e33884ac8c93)))) (q (q (q (w 0x12b232ac66f0959 0x1a1c31144ad8cd6 0x171e34385c68c47 0x19822f8c6870be1) (w 0x1a1c2d646578d0e 0x184634386108b5b 0x12b21f9c68707e5 0x1a242e044ad8d0e)) (q (w 0x17a634485e88b83 0x19d230cc6890c31 0x1a242d346598d12 0x17ee34485fa8b4f) (w 0x16ea309c6890c25 0x1a142f545bb8d0a 0x17d634285f48bd7 0x18ea319c6850c65))) (q (q (w 0x1a142fe463b8d0a 0x190e34286428bfb 0x1a324c6850c91 0x19fc0d640078cfe) (w 0x185633f8614835b 0x170a2dec6690b79 0x19a42e245c38cd2 0x176633485d88b8b)) (q (w 0x18d22f1c6690bc5 0x19a431e46358cd2 0x194633486508c7b 0x199a32ec6690cb9) (w 0x19a42d746618cd2 0x190633486408b5f 0x17ba315c62d0c55 0x18b42ed45ef8c5a))))))) (q (q (q (q (q (q (w 0x17e631685f88bb7 0x18822dfc62d0b7d 0x18b42f246218c5a 0x183e316860e8bcb) (w 0x20f211bc62d046d 0x121c1b7462d8282 0xcfe035833e8ccf 0x19a6117822d0fad)) (q (w 0x19ae121823f027e 0x9240e3801902b5 0x19b624186668033 0x1e8a337c1550491) (w 0x12f40dc867186f2 0xc9440146758976 0x19fe20a841907de 0x1a1639b82f90e29))) (q (q (w 0x2a104c20905bd 0x54c124468781c6 0x121c1e9849e8d13 0x81c02b81968ec7) (w 0x220e0a0823c907b 0xb12166c2cd05d9 0xbbc1748215043a 0x224e1788404858b)) (q (w 0x226643585531105 0x9123fac11b0fe9 0xc1242ac8550046 0x7c089489b8c5e) (w 0x153c2bd489d849a 0xfa43ea489f8976 0xefc1aa48a187d6 0x1ed63da823e9147)))) (q (q (q (w 0x22960b181690fad 0x6ca42ac855048d 0x26a10ec21d042a 0x4dc00f81970086) (w 0x32c401401f830e 0x22a615582e4914f 0x12ac287816709b1 0x1ece23787b29157)) (q (w 0x22b61d883bb06d1 0x3ba457c56f0885 0x2bc00548b184aa 0x41604f81049167) (w 0x22d6077818d04b9 0x22de00385cd01b9 0x22e62fd86250585 0x22ee07882550329))) (q (q (w 0x1a3a45ec20505c1 0x215410e48bf843a 0x98435d421d85c6 0x4ac34742e385ca) (w 0x23061bc83fc90ab 0x230e02880470b65 0x16cc11880cb04b1 0x4f40b2815f073a)) (q (w 0x23160cb81950286 0x32c463c23304b1 0x232446188c49193 0x2316258855a9187) (w 0xb02465c15f0bfd 0x1b3215ec2bd0356 0x962160c6bb0596 0x46c35e48cd8ab2))))) (q (q (q (q (w 0x12ec0a18304919f 0x11ac2c748d18972 0x2356063800a91a7 0x100246bc16709b5) (w 0x12dc29b48d9818a 0x1741df8355032e 0x23762a9825691b7 0x237e12e81650b65)) (q (w 0x1a32470c16504b5 0xe6429848e38256 0x229e06788a691cb 0x94407748e784b6) (w 0x239e0c9814311ce 0x14c2474c05d01e5 0x13e425c48eb8a1e 0x23be2b4886a91db))) (q (q (w 0x23c62d686170535 0xa062c0857b0502 0x23ce22a84f91041 0x20042bf827d11e1) (w 0x23cc36348b5916a 0x17fc473825691e7 0x15b425d818f0312 0x1b02473c5530a9e)) (q (w 0x6b431348f391e6 0x23de13e88f5857e 0x23e60af82310c05 0xda429a83990931) (w 0x1f6c46848fb915a 0x92a47ec54f0ad6 0x153c09b886b0516 0x101417884b9097e)))) (q (q (q (w 0xc6247fc4f9018a 0x44c20283850042 0x112c47f4901818a 0x7cc0fe84f90502) (w 0x100247fc239040a 0x1be4481c0c50842 0x15fc2b5876c920b 0x23fc36349078ec2)) (q (w 0x14418248ff91e6 0x1d0a484c197097e 0x148c1ce890b84fa 0x78c16f829a921b) (w 0x242409e890d0356 0x18bc33e88d10956 0x23ec30886130c42 0x15ec2278493091a))) (q (q (w 0xec41dd88fd10d6 0x13e446d85370a66 0x236e118855a91a3 0x17b247dc56d0afd) (w 0x234436348fd8b5e 0x8e447983f511fe 0x144c0b184d891a3 0x7540ec858c91e7)) (q (w 0x7540ec859091ff 0x163428685489213 0x243e02b80f2921b 0x64a488c6130c9d) (w 0x244e02380f10062 0x1afa48ac9110791 0x237447f491785f2 0x162a46ec1d503a6)))))) (q (q (q (q (q (w 0x19d42a784ab0a3e 0x19f410781a9036a 0x181a48cc6130c12 0x2476107891b8b5a) (w 0x3ca48fc2b704ad 0x8c448f4921831e 0x248e1308246923f 0x169a492c05101e5)) (q (w 0x147c2c6492785fa 0x24ae2ab84da9253 0x1404107860f06d1 0x11d42bd88ff036e) (w 0x183e2b4876108de 0xb04171c2a505c5 0x46c08a86bd125b 0x7540e9825c925f))) (q (q (w 0x83a45ac8b51263 0x169c0c9860903a6 0x33c1fe8303096e 0x6e445a80eb0196) (w 0x183c45ac92f1042 0x46408d81ed0472 0x33c00a88029267 0x20425884b301d6)) (q (w 0x9fc2e0855b04b2 0x247446486090c16 0x182e0dc88f7041e 0x33c00381430325) (w 0x232412e861d01d6 0x6ac0ea81d30536 0x241c2b584410c16 0x24d60dc85010eda)))) (q (q (q (w 0x62449bc1d504ad 0x227c0db855311ce 0xfca473c5810af6 0x15fc30588f71192) (w 0x83c48e86070ada 0x186a1f9c5010372 0x15fc0a1829b1006 0x3ac06785530326)) (q (w 0x74c464825d04ae 0xfcc49cc1ab03aa 0x239c0dc893506ce 0x464499860f125e) (w 0x239e0f682390236 0x23fc307828f0f45 0x126c1c78761036e 0x15a42bd850108de))) (q (q (w 0x17f42ad460f921e 0x24d6255855a9267 0x1602307c8d10c1d 0x24f6281893b836e) (w 0x1f9628082ff0fc9 0xf2249fc28f11f5 0x15ec280894191d2 0x2474306856d0ca2)) (q (w 0x126c1c7893d041e 0x193c30c829a9287 0x241c079805d0792 0x251624d838f0472) (w 0x14041b888230af5 0x250c0d58944928f 0x239c24d8947127a 0x180c32889409287))))) (q (q (q (q (w 0x24fc24d8947071e 0x214e42983c89283 0x24f44a181ef1281 0x12cc2ad494191ce) (w 0x157c2b1873a8967 0x156c220876c9287 0x15fc13f89430956 0xa6c48349438ada)) (q (w 0x8e44a185ad0c2e 0x251c4a0820303e2 0x239c24d838f0c1e 0x2472307c93d11a2) (w 0x1d843a1890904fa 0x7b411c88b48c2f 0xfca45ac1190236 0x183432883c906ce))) (q (q (w 0xfce49e820f0502 0x12f2306c93d1271 0x95c0c48165124e 0x184c47b855507e2) (w 0x8c41d6857f0c16 0x24741f986090ada 0x24f4306820f0502 0x24bc4a381190236)) (q (w 0x46c08c8617116a 0x24f43078497092a 0xfce0f688d10472 0x2142305c03309b5) (w 0x12ea306c1d903a6 0xbfc450460f8956 0x135a30bc3f907fa 0x239e1c988b58732)))) (q (q (q (w 0x18dc079805d0609 0xc430549078b66 0x24261b883048c17 0x12e2493c2ab04ad) (w 0xdec25f49398956 0x32c2d3493d86ee 0x6340774941819e 0x19f4494494384b6)) (q (w 0x153c3d18613055e 0x24a649e84bb0c1e 0x251615785710b1d 0x8c4304894104b5) (w 0x1bea4a0c91d041e 0xdec25c4905920a 0x252e255860a9293 0xd4a171c2e31209))) (q (q (w 0xe54171890580ba 0x1d0c2c582ab1232 0x45408c8493091e 0x115c22a844b03da) (w 0xb8e2b488ff089e 0xc1448cc503097d 0x2536303862f041e 0x11d424c83910b15)) (q (w 0x140c0db857c929f 0x254e15b874292a3 0x46424782e3123a 0x83a171c56911fe) (w 0x253c3088607121e 0x23fc227845705c6 0xb6a171c56912a2 0x1e8c2bc8955855e)))))))) (q (q (q (q (q (q (q (w 0x46c4a789211252 0x23fc227845705c6 0xd52171c56912a2 0xe7c2be8331096e) (w 0x187431f83690536 0x33c00385b30aa6 0x24c430688c904ae 0x6ac0ea81d903ae)) (q (w 0x124c247892f1282 0x115c0f682390232 0x63c0da82e3089e 0x12ca0ebc1430312) (w 0x208c2be43318aea 0x18761d683528967 0x75e0c781d701e5 0x63c0eb811b01e5))) (q (q (w 0x208e013800a83af 0x240e35f89030d81 0x2486474844b08aa 0x240a494c3f30236) (w 0x24bc079894180ba 0x24dc4a6495783da 0x12f402e818d0aae 0x32c48385a301e6)) (q (w 0x244c076890f124a 0x2542483c45508ae 0x240a489c5030fba 0x169c040801505fa) (w 0x74c10786090b82 0x3ac06580cf0326 0x24741188942802b 0x46448980151262)))) (q (q (q (w 0x75c4948957120e 0x112c22a845705c6 0x169200ac8d107e6 0x543634081808e) (w 0x75e0dc893a802b 0x83e39080c50495 0xb8e0a18051032d 0x1b041f9c0c50809)) (q (w 0x2504481835505e2 0x1154490844b0926 0x1826235841c8b83 0x32c481c55f0ded) (w 0x241e30985a708de 0x249407980470c2d 0x248624d8497071e 0x324304c31d0c11))) (q (q (w 0x24862e089209253 0x15fa045c08b0121 0x17ec461857311ee 0xccc31c863f0c26) (w 0x14041a88355075a 0x57c0b28281096e 0x4f40ca811b02ce 0x1a3a048c05d032e)) (q (w 0x24b42b386f50452 0x46408a82390122 0x147c13e880c8123 0x162c2c781e309aa) (w 0xd441aa8491075a 0x1d842b4857b096e 0x65c09e81950122 0x11d42c7409180ba))))) (q (q (q (q (w 0x24bc2b388be8503 0x9ec13e82590502 0x200c0df861b0536 0x15441f5857b0afe) (w 0x3ac30b83f90ab2 0x46408d8239008e 0x12dc1fe457385c6 0x4dc2af820e8c2f)) (q (w 0x17ec15a81db0322 0xb7c49f828b052e 0x193c00a86bd05c2 0x125c1c789470792) (w 0x15c46885c10936 0x214a107c0f300ba 0x11fa429c90906e2 0x11fe3b0857f0ad6))) (q (q (w 0x6ac13e88c902e9 0x140c255829b0b4e 0xb8c0c8889f097a 0x215449641ab8c32) (w 0x241c237825d117e 0xa6c13d827d0c26 0x8e40d5813d0316 0x15c02382cf05c6)) (q (w 0x195c23f85670c32 0xf24327864d0be2 0xe3c171805710a6 0x3cc24d8947092e) (w 0x9ee2b8858c8357 0x234410788e90355 0x6ae49085c1002a 0x157c366420f919e)))) (q (q (q (w 0xf8c00f824a88ff 0x61c35f868d043a 0x205200fc59d018a 0x8a42a482eb0a1a) (w 0x1b2c35f868d07c6 0x15a42bd84f7003e 0x46408a848b0b06 0x15cc30b8196803f)) (q (w 0x7c2b4857b0d82 0x83c23f8091054a 0x5446885c10356 0xdd43a340158d8e) (w 0x19e4282401f86e2 0x6ae0df80918c82 0x1532107c6830a3d 0x115424b421d89ee))) (q (q (w 0x15362b5857e8a93 0x180a2b9c28f12a9 0xb7a2e0c1ef03f2 0x543614619856a) (w 0x195e4a287a2802b 0x96240ac3e907ed 0xbf41a847d18fa2 0xa94062892290a7)) (q (w 0x227e0b3819290ab 0x100420183810631 0x230e0b08194917f 0x233e23a846f0c81) (w 0x234623a846f0c89 0x14da483c5230a65 0xef424d490989f2 0x24862b5857a877b)))))) (q (q (q (q (q (w 0xd7a496c29705c1 0x2352497c37d0636 0xacc3e848d58166 0x19c1f183608fa3) (w 0x24ee059840280cf 0x9724a0c1670321 0x1b224a1c41d0192 0xaa4123494d8a1e)) (q (w 0xe2c1b74951818a 0x255e30682de92ab 0x12e24acc3211169 0x12624adc2f50a02) (w 0xd419648e791ce 0x257e31a867892bb 0x95a4b0c505060e 0x96a4b1c2b102da))) (q (q (w 0x16bc453896582de 0x135a4b3c6030bfe 0x239c4b4c391071a 0x25ae33e852091cf) (w 0xff24b6c1ff05c1 0xa542be496f8606 0x16b4339850492e3 0x1c2e680d892e7)) (q (w 0x173615982da800f 0x25d603a80bb0201 0x16324bbc2f907f9 0x15a428784dd1112) (w 0xb2c16481c292f3 0xefc24c42c98b32 0x25f61e2853692f7 0x25fe288832109ad)))) (q (q (q (w 0xc1a4c0c3230699 0x1cfa4c1c5a30c5e 0x32412f815d10b6 0xc8c3a1874f0556) (w 0x216e1df849484bf 0x261605480b50015 0x16ca4c3c5150b15 0x19fc4c4c0cd01a2)) (q (w 0xe7a4c5c64506d2 0x145418f8397872e 0x26362f58644873f 0x10ac4c7c30f07fd) (w 0x264e20f84009323 0x21124cac05910dd 0x304459484580b2 0x113c23684969167))) (q (q (w 0xa5c0eb82e0932f 0x266e1ef84a69333 0x11041fc499d884a 0x34c20b499f8876) (w 0x1e7e136879e9343 0xbbc17482890381 0xa262b4855a8383 0x91a4d1c11b01d9)) (q (w 0x1ff42c649a5854a 0x1dae216876a8ffb 0x30e0618311080d 0x9320e0c1c10499) (w 0x100a4d3c15504da 0xc3c26549a9861e 0x26b61ea84a69357 0x100a4d7c11b092d))))) (q (q (q (q (w 0xb7a1c0c4010702 0x15a43c949b18406 0x26d623184069367 0x3c24dbc2950e95) (w 0x11cc4d949b980b2 0x26f60ae825c9377 0xc361eb830d06b5 0xdba4dfc50f0f19)) (q (w 0xcf4186829d0f1e 0x1422186c06b01ca 0x10c07c41cf839e 0xb624e0c0c90f1f) (w 0xa5c3fd49c38566 0x271615982588ff7 0x14d20e6c1cd0a11 0x2dc07d49c7840a))) (q (q (w 0x6603f80189393 0x43a4e5c33706c1 0xd8a4e6c127016e 0x1ac07f49cf87be) (w 0x14824e9c0e313a3 0x2fc12449d583be 0xdb61b6848893af 0x2766218807f01fd)) (q (w 0x5d200cc01901f9 0x98c33749db8bea 0x277614a82da8cdf 0x1e624efc75b04b5) (w 0xf9c20b47998422 0xdec21d836893c3 0xadc15c87a293c7 0x136c0ef817093cb)))) (q (q (q (w 0x47434649e789ae 0x27ae08d869c93d3 0xdba412c4551049 0x9621e6c3cd07ae) (w 0xdba1ebc0d30eb6 0x8fa4f6c46908c2 0xa642bf46698cd2 0x3ec03d843293df)) (q (w 0x4c00349f181ee 0x8fc121822b045e 0x1e16231878493e7 0x17ac06b88e10295) (w 0x27d630185ff0b5e 0xa6411e81bd0b01 0x96c01a841693ef 0xe3419749f981ae))) (q (q (w 0xa2c43a840493f7 0x1d924fec0bf048e 0x1dfc20a47658842 0x27fe21089a88eff) (w 0x1d5a500c3790699 0x11ac2c94a038566 0xe0c18b4a058a1a 0xa8e15182c6940f)) (q (w 0x28262b484730b15 0x15f2505c4550ebd 0xc3c2024a0d8a0a 0xdfe1bf84c2941f) (w 0x2123d0c4310f41 0x1fc21940858862 0x12a2219c0fb01ee 0x15bc2ad4a118746))))))) (q (q (q (q (q (q (w 0x26be23989ae9427 0x1fc250ac11b05c1 0xe240e74a1784d2 0xe26210898e839f) (w 0xcfa344c2630d11 0x16543b1433f8862 0x273615289cc8ec7 0xc323f2c4590fc9)) (q (w 0x98410f430d8852 0x244e0da8912843f 0xe7a164c12f0591 0xdcc4a3439f88f2) (w 0x7e22c801e928f 0x1df21cfc3af073d 0x114c1b44a198282 0x12ac3f14a1b889a))) (q (q (w 0x212c3e986a68fc7 0x212e30681908fa7 0x9442d9864b0ab5 0x1d0c192832301aa) (w 0x90250ec413082a 0x59c12d4a1f828e 0x288e32886789443 0x28961f780cd082d)) (q (w 0x9fc12b4a278646 0x207c26c4a2984fa 0xc6240fc1d903aa 0xc661c080270982) (w 0x12ac1c0c32309ad 0x224e449834c8983 0x127a515c0d301dd 0xfe224fc3df0856)))) (q (q (q (w 0x33420a4a2d8aaa 0x119409784a8945f 0x28c62cd83df0856 0x334519c3290fa9) (w 0x11f251ac7450826 0x96a51bc6130cc6 0xfda51cc0d50466 0x148a51dc4591026)) (q (w 0x9c42194a3d83be 0x1fac1c78352947f 0x6d40a64a41863e 0x38405580fa9487) (w 0x291e06989de948b 0x292621681330201 0x292e36184730d99 0x128a3eec7dd10d5))) (q (q (w 0x115424a4a119422 0x74c0ef8534949b 0x261e2a88986949f 0x15fa323c4410c8d) (w 0xc406d4a51852e 0x1072529c25904ae 0x107201fc03f0082 0x162a52ac0370076)) (q (w 0x163252bc56f08ee 0x18fc19747598eb2 0xc0618083fa94b3 0x296e23b84790f45) (w 0xdba52ec22d047d 0x125a1eac3dd07aa 0x1e8a52fc49906e6 0x2c40054a61875a))))) (q (q (q (q (w 0x145428c873894c7 0x16bc2fb817294cb 0x1116222848894cf 0x29a638587c70e49) (w 0x297c48a81ff0f45 0x168c2db41ff8932 0x52a536c06314d7 0x17d40b848fd91fa)) (q (w 0xefc29a4a6f8bfe 0xb8415685c094e3 0xc7c1a64a7385b6 0x213442b4a75875a) (w 0x29de09582ea90af 0x96c53cc55709b1 0x1f8253ec16714f7 0x90253fc16d0572))) (q (q (w 0x225c3534a818282 0x109c25448978d66 0x295407c4a838266 0x196c22d4a5581ca) (w 0xe3c2984a858c22 0xfea543c5150b16 0x98c1224a8985f2 0x11c423686449517)) (q (w 0x2a3e0ec851e951b 0x1012548c2f30fa9 0x34c12c40c7818e 0x11541fc44058456) (w 0x2a5623987429527 0x91a54bc141032d 0x1745154a99817e 0x191431d832e9537)))) (q (q (q (w 0x2a7e0b38870953b 0x95a550c4d104ad 0x59c0ca4aa382ce 0x2a8e1158aa2954b) (w 0x2a9e07f80a70201 0x1e8a554c911078d 0x15c0ca4aab89fa 0x2abe2c4825c955b)) (q (w 0x1d2a524c0bd1491 0x2f40804ab18522 0x2ad618e84de9567 0x268252cc5b314b1) (w 0x34c55bc25b0ab2 0x2aee1f7855a9573 0x156a55ec6490ab5 0x35420a4abf8b0e))) (q (q (w 0x11cc06987d09583 0x2b0e00384168fa3 0x2682562c5ab04ad 0x972563c0d3119a) (w 0x6fc25d4ac98822 0x1ec1b04acb8376 0x8b411788a4959b 0x59c49587c2959f)) (q (w 0xa3c14b87a29257 0x2b362148acc95a3 0x1e5e11985a70f2d 0x21ca535ca6b00c1) (w 0xb7a439c32b01ae 0x17ac2ff4ad38236 0x15ac228857a95ab 0x2b662358ac495af)))))) (q (q (q (q (q (w 0x65a56dc16704b9 0x2b245624add80ba 0x2b260b382b31256 0x1e8a56fc80d0a41) (w 0x5043074ae18a26 0x15a42be4ae389f2 0x2b9e239897a95cb 0x17da574c2b3137d)) (q (w 0x2162575c9e70b5e 0x11cc24a4aed889e 0x14da578c3bf15df 0x229c2ff4af3876e) (w 0x1fe623987f895eb 0x25da57bc44f0929 0x11cc12f4af988aa 0x2bee116823c84bf))) (q (q (w 0x162a48fc91f1239 0x1f5257ec4750a32 0x114440a4aff88ee 0x22da581c2f91603) (w 0x13540c94b05845e 0x4f40fc8196960f 0x244648883ca9613 0x12f2585c0cd01dd)) (q (w 0x224225ec1430606 0x9ea0b4c1690656 0x14ac3c64b0d855e 0x2c4613e878c961f) (w 0x3ba589c29114b9 0x1741aa4b1580ba 0x2c661f084a0962f 0x200a58dc1db0329)))) (q (q (q (w 0xb6258ec5ff02ca 0x34c3a24b1f840a 0x2c8e0b389de9643 0x2c962b5843b0af5) (w 0x125c24c844f1159 0x15b4148857c964f 0x2cae28b85fe9653 0xb62596c1b70f45)) (q (w 0x2cc614b8b2f8402 0x2cce29a81b90a61 0x2ada4eec11b13b9 0x2ade069802f005a) (w 0xa160528285020d 0x14c259ac5fb0be5 0x2cde27d857b06e6 0x2ce61c783930699))) (q (q (w 0x13e42984b3b85e2 0x2cd659a8172967b 0x2cfe15a82af0c05 0x2d06287885f0ead) (w 0x28fa5a1c3e71475 0x153c26c4b45816e 0x211e2878847168f 0x1e8a5a4c05b06a5)) (q (w 0x115c1de4b4b88da 0x2d360f18534877b 0x200a5a7c46d06d1 0x5bc4394b5181ae) (w 0x76c0f184d890e7 0x2d560df853696a7 0x26c23bac2f90ee9 0x4dc3be49b1823a))))) (q (q (q (q (w 0xcbc1ca853496af 0x3442d3863913f6 0xf9c3a28413019a 0x11c06880ee93f7) (w 0xbc01a819496b3 0x18e44c48417065e 0x14d25adc61306d2 0x2d6c5aec399071e)) (q (w 0xfec1bb89fb133e 0x105a4fdc3e707f2 0x4c0cb4b5b953a 0x16cc195841696bf) (w 0x13ec29b4b619312 0x205621d881496c7 0x1804141827f05b1 0xbfc4a483f696cb))) (q (q (w 0x252621f855a85ff 0xda451a83291169 0x183a45ac3e716c2 0x58c0c587a30a06) (w 0x64409e8858946b 0x156c11a8a3510a2 0xe4c51b84ab0ad2 0x3345858745082e)) (q (w 0x12ac1f38451116a 0xc0c1fc837702d2 0x1dea51ac3e707f6 0x11e42098b67872a) (w 0x2dae08b806296d3 0x19d42ba82350ab5 0x105c0c783930c1e 0x22d40668b0b0e8a)))) (q (q (q (w 0xddc255816908a2 0xf9c1fd830307f2 0x28d43644b6d83de 0x28d45b686c8946b) (w 0xd741ef8434946b 0x15dc16c443586be 0x2d940ba855b03b6 0x12d42d385af0be6)) (q (w 0x3bc0ca819701a2 0x2db618183e71616 0x12d430181db0321 0x9f42bb82970ab6) (w 0x16bc16f82e116ca 0xc7420b80cd01d6 0x2db40218047086a 0x3a420483f509ce))) (q (q (w 0xfec18182f107f2 0x1b2a5b2c4cd07ce 0xbe411c8b6513f6 0x13341f383fb0606) (w 0x64c25b857c93f7 0x17cc30181750ada 0x34416b85a70b5e 0xc0c58580ef01e6)) (q (w 0x156a5b2c1ef03f2 0x15f416d84b10506 0x16bc301856d051e 0xc7420b80cd01d6) (w 0x2d940218047086a 0x3a420483f509ce 0xf9c1fd830305e2 0x1b2c0f781f9099a))))))))) (q (q (q (q (q (q (q (q (w 0x10d651a89fb040a 0x10d41f3891707f5 0x153221ac6b71416 0x1134322491788a2) (w 0x104c52f8497071a 0x15f24fdc3e70932 0x28e43ea4a358a06 0xc0c55b8a9d02ce)) (q (w 0x28ac4cf837705f2 0x26841c983f907f6 0x2d96069874507ce 0xfe221ac4350d6e) (w 0xbfc45a83e708a2 0x3341f384ab097a 0x18025b6c74501a2 0x159439d4b6f8506))) (q (q (w 0x1dec5b8c6bb0ac2 0xbe41818a59072a 0x3341f3841307f6 0x2db65b6874501a2) (w 0x64c0cb81d302e9 0xda42f2812296e7 0x15c1c9848f16eb 0x334585841701da)) (q (w 0x10d41fc899f116a 0xbfc25e816916da 0x286a17fc3e70956 0x11c07744359312) (w 0xcba25ec9890b66 0x12f431c8417000a 0x12f61b486131312 0x12f445ac47916e1)))) (q (q (q (w 0x267c1bb82f90606 0x12f61f383f907f6 0x12f2585c0350325 0x1adc5b28b6d05fe) (w 0x2324119828485ff 0x2adc1b485db0b66 0x28ac4cf83770606 0x26841c983f907f6)) (q (w 0xa16069874507ce 0x156c0a681a90c01 0x17cc2f6843f16e6 0x192c02e831f1316) (w 0x26244c185a70b5e 0x104c06880cd01a6 0x15b450644bd86ee 0x18443d1867316cb))) (q (q (w 0x8140fc8b6d88a2 0x64c0cb82d702c6 0x260c0078013124a 0x2dc61bb83230652) (w 0x17ec5bbc56d0af9 0x7e432c8b798a0a 0xb5c0e985f3040a 0x24940c98b73032e)) (q (w 0x2dc425e800f0026 0xfe41fd83770d7a 0x34c1f384130472 0x2dc63a280d1019a) (w 0x5340ca81a702e9 0x2dc25bdcb731486 0xc8c4c14b7185fe 0x104c06880cd097a))))) (q (q (q (q (w 0x98437744bd86ee 0xbac17286cd0b32 0x1dec5bec2c1054a 0x17e45b94b7f88aa) (w 0x2dfc26a839506d2 0x65c08a81ed08a2 0x3c00989250326 0xfe41fd8377097a)) (q (w 0x1d1406880d30472 0x1bba25ec3e70826 0x12f45b84b7f8b32 0xe3c1b444bd85fe) (w 0x3344c48983120a 0x13442ad4b718822 0x16b4082828689a3 0x15f428286730ba6))) (q (q (w 0xe6426b85570a9e 0x8140fc82d516da 0x74c20886bd05ae 0x3c00981970326) (w 0x2d641bb8b71124a 0xfe417f83fb133e 0x2de2082c4bd07ce 0x1af416b820503f2)) (q (w 0x4145b985f30cb2 0x64c0e9892501a6 0x2dc40078013032e 0x267c5ac83f906ee) (w 0xf9c1fd82ff097a 0x9fc268878c820b 0x15a43d18b6d04fa 0x48c23e820703f6)))) (q (q (q (w 0x17e42f2866516e6 0x123c1f383690c2a 0x11e40cb819303a6 0x7b4247811516fa) (w 0x249408282cf032e 0x34c5b8800f0026 0x2d6425e899f05fe 0xf9c1fc83fb06ee)) (q (w 0x174028888c820b 0x41420b80ef0726 0xfe41fd899f06ee 0x41625e82ff07ce) (w 0x1b1217fc28f16c9 0x17b45bd44bd825e 0x13462d385af0be6 0x5941b482f314b1))) (q (q (w 0x11dc1598ac904ba 0x174e1f384170726 0x65230ac47706d1 0x260a332c1931486) (w 0x2232521c00f068e 0x3bc1c9800f068e 0x41435b4b65882e 0x1d144cf8b64820b)) (q (w 0xf9c1fc83fb06ee 0x2df626a825c96f3 0x5045c0c5790485 0xfe45c1c6b90c5a) (w 0x11444c54b8587ce 0x3345c28983063e 0xddc209874501a2 0x2e161f383f907f6)))))) (q (q (q (q (q (w 0x1af416b82430d71 0x3c0098925032e 0x4141f383fb170a 0x1dec1ca87a2970f) (w 0x1cec19487a29713 0xb9413b85650ac2 0xa2c14c8b890582 0x1ae41208243045a)) (q (w 0x65c0f681d308a2 0x4541bb80130326 0x14449283f907f6 0x104c0698b87170a) (w 0x3a408283e70e8a 0x267c5ac8b7084ef 0xf9c1fc83fb06ee 0x7cc5ae4b7196f2))) (q (q (w 0xfe45c18b70970b 0x2dc613b810507ce 0xda2300c5af0c01 0x11dc23c85691686) (w 0x41608286b89707 0xe642f984d716e5 0x65c0e987a30bf6 0x8b40db8b878326)) (q (w 0x41412082430aae 0xddc0098411032e 0xfec4cf8a2b01de 0x2dc4000805107f2) (w 0x90a082c3e704ee 0x1ada13bc293028a 0xbc5b54b71820a 0x262420b80ef01da)))) (q (q (q (w 0x12ac1444b6b8b7e 0xbc2d9832f045e 0x262431d841701de 0xddc23c83690c8a) (w 0xbe4181899f07f2 0xaea144c3e707f6 0xe540f183690c56 0x28d614b8a349713)) (q (w 0xcba5c5c5650d91 0x16cc31d80a1126a 0x15a41ca83690c8a 0xddc22880330ef6) (w 0xc0c3a2841307f2 0x24d61f383fb05f2 0xd625c6cb710d39 0x27225c7c4e707be))) (q (q (w 0x139c3644b9184ca 0x1b2c21883df06b2 0x78c4284b938d7e 0x170416c82c302c6) (w 0x156c35e856d0aee 0x190431585b30142 0xcc255832906d2 0x2e460948b90972b)) (q (w 0x1cf23c3c7870dce 0x1e24342873b171e 0x1a1617c84af05e2 0x1ba23d0c1290f41) (w 0x16543d04b8f8ac2 0x1e845c886f48f43 0x271c3428b8f0862 0x1e1c54e838d072a))))) (q (q (q (q (w 0x112c06483e7172a 0xc0c019831d06ee 0x2cf45c9468585f2 0xda41c683950652) (w 0xbc434280d50b66 0x104c019831d06ee 0xbe4181874507ce 0x2e3436284510d72)) (q (w 0xf9c1fd83f9126a 0x1e1e241836e8d0b 0x1e8605b82a51139 0x1ebc3d0493584de) (w 0x1a7435c82cf04de 0xfe42258b710d0a 0x192a342c3e7095e 0x17d45bd47a18bde))) (q (q (w 0x2e4630886450bce 0xd1c1918a1d16f5 0x17e42f78569111a 0x2c1c54e4a1d86d2) (w 0x287417d800f0026 0x2e56228877b072a 0x2e5e2ad82530cc9 0x192c2f385f916f5)) (q (w 0xddc5ca4b99895a 0x1d141f384130066 0x156c21f8b90972b 0x134626880a11732) (w 0x192c2f6843f172d 0x1ccc2ae872e887f 0x1c1c2b086e69723 0x76c0a68190972f)))) (q (q (q (w 0x170416c82c3034e 0x17bc2ad856d0aee 0x18dc31a8623095a 0xc1c19480a10c5e) (w 0xcc1bb888d1306 0x1e8c1478b6c8c47 0xa3c5bb4b9b88a2 0x196417f85fa973b)) (q (w 0xca45b985f305ff 0x74c0fc82051736 0x3c00981970326 0xc8c268465986ee) (w 0x1964311831f068e 0xcc1bb83e7172e 0x4c0c944d188a2 0x290c19181671306))) (q (q (w 0xbec18f87d48c47 0x271c5c98b90972f 0x2a741c683950d7a 0x134406a8623172e) (w 0xddc1788b9508a2 0xcc18e83f907f6 0x1a743a283e70826 0x10fa268cb710d0a)) (q (w 0xbec5cb85b30b5e 0x3543118a4307ce 0xcba21fc3770066 0x18ec17d8013160e) (w 0x1dec1ca8645143a 0x1d141f384130066 0x248c5bf86f6943b 0x2dc4e682a50382))))))) (q (q (q (q (q (q (w 0x706167826f0f5e 0x1b9436b82690591 0x27220e0c1c10dbe 0xa8c17642c98f12) (w 0x4cc164859905de 0x7b435c8b9104de 0x188c4c18013032e 0x28740e080d5087e)) (q (w 0xcc1bb844b0192 0x11443a283e70826 0xe543bd81c08547 0xd1c521888d01aa) (w 0x134422882a3001e 0x112c0648b710d3a 0xcc1fc83fb06ee 0x1a143a283e70826))) (q (q (w 0xca40b187a28383 0xb264ed85fe8547 0x22342e8800301b1 0x10fe22683771436) (w 0x24d2268c00f16bd 0x11540e04623824e 0x1a320e0c3e707f2 0x17cc5b946858262)) (q (w 0xe341ca85308dcb 0x1ebe0f885fe8f13 0x248e09c82930485 0x24d609c81b70485) (w 0xe544e4c56f06d1 0x65a4e6c5910b1e 0xc8c5b949db8372 0x4e43a94a1d868e)))) (q (q (q (w 0x19023a9c1410456 0x16ac2c58b6f072a 0x17d45b94b078aa6 0x64c2ff82a316bf) (w 0x260c2288b9696df 0x2dfe1bb813f0282 0x28744c185790c59 0xfec1bb85a70be6)) (q (w 0xf9c209803307f2 0x2dba50ec2430e8a 0x65c49a81d308a2 0x8b450e800f0326) (w 0xfec1bb8b7f0482 0xf9c209803307f2 0x190432a49358e8a 0x2dfe18f8323143b))) (q (q (w 0x223431783290959 0x15dc2ad8b7f060e 0xf9c2288b9186ee 0x8bc120823f0282) (w 0xfe41fd89350006 0x24d60e083e70826 0x17fa5c9c26901f5 0x19125cac1fd03e6)) (q (w 0x1eba5cfc45908a2 0x29ac0c941fb83f6 0x200c2ff81fb03a6 0x1ebe1488afa83f7) (w 0xc8c1b485f902e9 0x19544a44afb863e 0xfec0a08377172e 0xf9c115877d07f2))))) (q (q (q (q (w 0x232c0c84ba18646 0xfec1bb89829197 0x4fc3be4ba387f2 0x28645d08ba2974b) (w 0x2e865d285af07ce 0x2e825d3c3790b01 0x15ea5d0c0d701aa 0x2e840e04ba98aa6)) (q (w 0xf9c49a87450826 0x24d60938a168383 0x2e861798325172d 0x2c2a4cdc4311335) (w 0xac0c94b0b805e 0x2c2e58584170062 0x2eae39e85610de9 0xc0c4f1822f0b65))) (q (q (w 0xfe41fd862d0482 0xe4c56149e38282 0x9044f18303045e 0x2c2c0a083e707f6) (w 0x35420b49e38282 0xda45ae8504975b 0x168c2d981ef0ce6 0x90c09f89230cd6)) (q (w 0x230a5d7c23f045e 0x19043d1804b0b82 0x7bc2d648c3911a 0xc428281950ce6) (w 0xe6420b89c70056 0x2ebc4618393071e 0x4fc2a9822d0afa 0xa544918243047e)))) (q (q (q (w 0x260c5cb8ac29187 0x1372491c3e7045e 0x198c0b1847d10b2 0x191430987a30c92) (w 0x13740c583529587 0x2ebe31b864b060e 0x2ec60c7818b03c9 0x18bc256816309b9)) (q (w 0xaf45d88353060e 0x11e45d7862b073a 0x2b0c1c7839b0732 0xa442bb8b910ab6) (w 0x248c120823f0272 0xfe422c88c308aa 0xaf61f383fb133e 0x6540f981f10795))) (q (q (w 0x12c327816106a6 0x223430987a3064a 0x19e45ca8a0c82c3 0x65418386350c66) (w 0x105c015803106a6 0x8ec0b08393071e 0x2c2c09c8553045a 0xc1c31a86548477)) (q (w 0xac018835309ba 0x156c20b838f0732 0xa442bb8b9102c2 0x2c2c09c823b047e) (w 0xfe422c8455057a 0x5861f383fb133e 0xa640e98b6f170d 0x64c0cb8557045a)))))) (q (q (q (q (q (w 0x4fc00782410486 0x267c22c81610002 0x5861f383f907f6 0x11640f7820516d9) (w 0xb6459f847c8477 0x190430986630476 0x8ee22c843b08aa 0x189c09082c305b5)) (q (w 0xaf630181ad0bc6 0x15f428286490ced 0x2dc40b043cb8ab6 0x2dc41f389e30382) (w 0x16cc5d741618382 0x2b0c06a838f0732 0x15dc5c8855b082e 0x115422c81390522))) (q (q (w 0xfec3be899f047e 0x8ac4fc8ba507f2 0x59c26e44ad87ce 0x58425681c08cef) (w 0x2dea0b0c1611432 0x28420b887b068e 0x17b2256c3070b66 0x199418388c38c6a)) (q (w 0x105c015803106a6 0x248e0008393071e 0x12c3328031082d 0x190444685ed064a) (w 0x130a025c0011246 0x354463492389c2 0x278e1198abf118f 0x64c1978253082d)))) (q (q (q (w 0x16cc00982fb001e 0xf9c32a89e30ab6 0x3c0c949e388f2 0x283651c85b30026) (w 0x59420b802f0cc9 0x2afe2f485a701ae 0xcba5b6c2050a6d 0x249c2c94b6f82ce)) (q (w 0x19dc26d850d0aae 0x237c2e9492782ce 0x1b8a2e9c2b3118e 0x9bc35146e39336) (w 0x7cc29b426f84c2 0x236a46fc5310a46 0x1dbc34e48db8ada 0x266e2ca899a96e3))) (q (q (w 0x278a5bdc59b043d 0x278e506863b02ce 0x1a72506c1ed05c9 0x2e4635c8b878e9a) (w 0x2e7c320804b13c5 0x11dc0b083e71706 0x15a40c381c108f2 0x4145c849e388b2)) (q (w 0x2ebe0c386bd02c2 0x2ec620b8393146d 0xbfe06c82ff0b91 0xa3c2bb8abd0bfd) (w 0x4842f185c0957b 0x2af41e582db0ada 0xb7a129c25304aa 0x16c0ed8bb38242))))) (q (q (q (q (w 0x18d40a683070322 0x19540f785ef0bca 0xa5c5cc8abd0c96 0x2eca55ec5770ab6) (w 0xb0c1a9805b031a 0x18dc2f18627060e 0x58c1ce8603035a 0x1c0508abd09ba)) (q (w 0xe4c1c78399082e 0xa5c147804b146e 0x7bc10182bc8c4f 0x48402d8306857b) (w 0x5342f685e30c6a 0xb220a6c191032a 0xb64170814d03b6 0x5361e5856d057a))) (q (q (w 0x16c0c6812105c1 0x179431a830706a6 0x15f4282867b0cf2 0x53426b84dd0a9e) (w 0xc1c5a48120829b 0x189431486310bc6 0x7e416c82e10586 0x2840a681a9034e)) (q (w 0xe6420b89c7000e 0x12c51b8393071e 0xfec08281610c4e 0x116450581c1133e) (w 0x61c5d783e707f2 0x7e410282fe829b 0x19640cb841703de 0x12c0018013001e)))) (q (q (q (w 0x267c1fc845907f6 0x4140e08161175e 0x2b0a161c3e7030e 0x482164c28f052e) (w 0x6f4170819700b6 0xb2411d857d03f2 0x18cc256855b16fe 0x22342f785f90bca)) (q (w 0x11e42b48b830c8a 0x58402582c3029a 0x7044cf83fb020a 0xf9c1fc84591416) (w 0x180a0a6c187175e 0xb7c14b823b8562 0x236c09085c114e6 0x29042ef865500b6))) (q (q (w 0x12c5d18abf0b5e 0x3541cc867702c2 0x278c51b8393082e 0x1164505899f07f6) (w 0x2ebc0e0810507f2 0x12e0a683e7030e 0x7bc0fc820304a5 0x4c00781970326)) (q (w 0x105c33b89c70096 0x28dc1c9838f0732 0x282c4cf83fb13c6 0x5341f383f908b2) (w 0x61c08281c1175e 0x1b6c3d586e28097 0x2b2c14d414d8d42 0xa8e151884a84a7)))))))) (q (q (q (q (q (q (q (w 0x1ab436f86230dfd 0xb2621d8a368587 0xbfe0ef81db0f19 0xf2e2b488ff0322) (w 0x156c11a82a30c05 0x12ac25d85750a06 0x12b62ba88c48547 0x53636c859b0299)) (q (w 0xb045b882a505d1 0x53435e826f0b36 0x28425685311756 0xe4c1c78399082e) (w 0x11640e0846b0592 0x115416183e707f6 0x584257875f0896 0x5360258187020a))) (q (q (w 0x9be0c38a370381 0x105c00381691169 0x10ec0a6826f0726 0xfec18184590382) (w 0x4143af845507ce 0xa8a0a6c04b030e 0x94c20b857d096e 0x12ac2ad82350142)) (q (w 0x2a3c588860284df 0x1840c882071226 0x12d41e58b7302ea 0x284256855b0afa) (w 0x141378a9d082e 0x9be32086810ad2 0x156c2be827f046d 0x16cc58584b5096e)))) (q (q (q (w 0x17e42df862104de 0x53423c85691706 0x11641fd830305f2 0x7041f3875f0876) (w 0x12c0c3810502c2 0x99421886e8829b 0x1a7405b889d01f2 0xb7c11bc1150d72)) (q (w 0x2dcc0c8804303b6 0x61c2fb85c10c06 0x18411b809284df 0x24e0c381970086) (w 0x80c2ff806116bd 0x170c041809303de 0xa3c14b826f0b7a 0x12ec2a7857d0516))) (q (q (w 0x20e17c8303095e 0x1bdc374899b0de9 0xb8408a8b8b0d46 0x156c2b68577057a) (w 0x1da4041813d096a 0x1b1406480a1095a 0xe6c1cc8417167a 0x141648393071e)) (q (w 0x11ac0b0810507ce 0x282c0c387e50382 0xbe40a6875f0896 0x2ddc15e40838096) (w 0x15dc49985fe8127 0x12dc0f78093051e 0x2c2c5848195096a 0x105c00380310056))))) (q (q (q (q (w 0xc0c0418a370726 0x1f94082816107ce 0x1d7c21d8a0b0096 0xfec0c381c1029a) (w 0xa8c54e400787ce 0x15f2041c0050c82 0x105c05084ad15a2 0x20e2b483cb0106)) (q (w 0x8d4050885916b5 0x12d459f855b0b1a 0xf9c17c8083027a 0x1f9423c86410ad2) (w 0x61c0e0843b0096 0x1d7c1f383fb000a 0x17f2041c14d000e 0x12dc2ad857d051e))) (q (q (w 0xc0c4018b0b096a 0x15a4322808307f6 0x1d7c21d800708f2 0x1f940b081c107ce) (w 0x1e0c3814d0096 0x2462041c9e5146d 0x2a7417c8083027a 0x231c20b81670726)) (q (w 0xf9c00280d51472 0x115402580070fca 0x24e0c381c10876 0x236c0a6c1fb1195) (w 0x58640184b10a06 0x5820a6c8030299 0x5320b0c4b71616 0x153c2be828f052e)))) (q (q (q (w 0x7920a6cb0b0976 0xe6c1cc815f0562 0x16bc5cf85ff0b82 0x174c5d841fb9006) (w 0x12d446d81fb01ae 0xbe40b0814d027a 0x1f9408283e70606 0x11545d7804b000e)) (q (w 0x24c0c381c10876 0x1e1f383fb0ebe 0x1e7a025c50f138d 0x2132049c2a5025e) (w 0x166417682e90422 0x1ada082c2670596 0x8ac4fc414d800e 0x28dc1c788e482c3))) (q (q (w 0x273a0e0c4f9164a 0xb1a0fdc07f09e2 0x8d617482ef0432 0x47a022c04506a5) (w 0x141c265423783ee 0xd4a0a8c4ed02a2 0x8dc2ff426f8056 0x9b435c42378bc2)) (q (w 0xb1c3cc82ec8547 0xb0e30589e6857b 0x8f2164c4b70295 0x98c5c6439b8aa6) (w 0x139426343cb84ca 0x15d62698172896b 0x15de14682930c05 0x7ea2dec1db09b9)))))) (q (q (q (q (q (w 0x14342c941fb8862 0x174e092868c8b87 0x1aec310c3e71341 0x10ec51b83930d3a) (w 0x14ca311c75f08b2 0xddc1fd46278af2 0x188e50586228c63 0xf9c32cc631146d)) (q (w 0x1a86505875f0876 0x1afa36dca3f0da9 0x21407b80431482 0x2dc36d814d04e2) (w 0x1ec4003840907ea 0x1a841c989e10192 0x68a311c6231416 0xb6a113c22709e2))) (q (q (w 0x55425a46db851e 0x1b8e50586c4896b 0x3f2311c5610c45 0x1a8207ec07f0862) (w 0x1ae2310c6210726 0xa9c15e46238c46 0x8d62cc8235053e 0xa1614280d316f1)) (q (w 0x1af214fc43b0cb1 0x41435e42a7825e 0x1aec5c686e3054e 0xaf62f3814a820b) (w 0x15f42d184b7037a 0x8fc12185530026 0x1c06880cd0f6a 0xa544f0869d0cb3)))) (q (q (q (w 0x10ec51b8393020a 0x1164371848b0c46 0x8d437341058ebe 0x122c3d885610da2) (w 0x1b8c08280070ef2 0x1bc427184ca8d43 0x13dc25b86f30dd2 0xac2be84d706a6)) (q (w 0x27cc2a98557026e 0xfec11f824305e2 0xe4c1c78399082e 0x122c21d83e7146e) (w 0x1164371810501d2 0x1a8431182950ebe 0xa7e59c829e820b 0x155c2b284d70d91))) (q (q (w 0x28dc1c98399047e 0x414371848b0876 0x188c14a875f08b2 0x7044c141058d42) (w 0x1df41fd87050026 0x3fc25182730b2a 0x11ac1a1807f0862 0xa6415e41c18916)) (q (w 0xbec4f9877d0b46 0x70435f829f05f2 0xe4c20b80c901aa 0x10ec2258007146e) (w 0x11641f381610916 0x414310869d0252 0x534371875f0c46 0x70414a823e8383))))) (q (q (q (q (w 0x41631181050456 0x2a2a0e0c5750ab5 0x12ac4f3429f82aa 0x41608286cc857b) (w 0x9b61e5826d0dcd 0x9b436b82670db1 0x15d6590869c84db 0x1cb2310c2ab0fc1)) (q (w 0x1aea311c6df0cde 0x15ac22146a18ac2 0x4142ba86a08daf 0x1b543d88b448d43) (w 0x1b4236ac40907ea 0x157437946d18ac2 0x3f42b086e90646 0x1b3c05b80070da2))) (q (q (w 0x1afa368c0c9000e 0xf9c07e83fb172e 0x114422c80330192 0x53405b86d101aa) (w 0x1b4413886b68da3 0x104c06480070daa 0x1ae43af874507ce 0x1b460828a0b0d42)) (q (w 0x2e842be84b71745 0xfec2a9822f0026 0x245c1f3823f0486 0x1b562098033052a) (w 0x4a435e82730469 0x1a8437180070d6e 0x8d436a8744846b 0x1b3408283e70da2)))) (q (q (q (w 0xac40fa82de820b 0x9ce0ed8172846b 0xd42350ca39118e 0x26245c146d185f6) (w 0x26fc13e82528dab 0x1b545ad42538956 0xa4365886b04a6 0x2c5bd82f90606)) (q (w 0x1aec14f86c50d8e 0xf9c15280af0182 0x11e4320861f029a 0x12f423b85691686) (w 0xfec34e89a5020a 0x1a72057ca0b07ce 0x2be35e80af050a 0x1ae2053c0a70015))) (q (q (w 0xa143c140af815e 0x2bc13686b9000e 0xae40e040af829a 0x70612c825b0b0e) (w 0x12b42ad84cf0ca9 0x162c4858b770506 0x133c54e42538ad2 0x162a136cba10ab6)) (q (w 0xa0e1f384131712 0xa0c06a825104d9 0xcc1ca864104a6 0x11441fd84130b16) (w 0x1d0c3af874508b2 0x2bc08283e70ad2 0x1b2c2cd8092815f 0x1b1c35f82f910da))))))) (q (q (q (q (q (q (w 0x269c09b86c5010a 0x11cc152876f049a 0x173c0a680b7020a 0x1ae435e8007015e) (w 0x94609380ae8127 0xa94126819b05c9 0x1d1415580c901ee 0x24c12881050e86)) (q (w 0x53405780070b9e 0x1ae435e80af016e 0x2be21889d28127 0xd40b985f91705) (w 0x1d6412e84d503be 0xfea0cdc3e7082e 0xbec548425185f6 0x184c18085a684db))) (q (q (w 0x13540ef81730be6 0x1644562856f072a 0x1c159879301aa 0x1d141f384130066) (w 0xc0c5b54173820a 0x11dc5b2800707ce 0x15a45a183e71706 0xfec0498283820a)) (q (w 0x19bc3638a8907ce 0xf9c0a6869d0d76 0x12b60da82e08603 0x173e0aa84ef098d) (w 0x9b418186e90de2 0xf9c36a83fb05e2 0x334082847908ee 0x534351861f81a2)))) (q (q (q (w 0x252c15e46558602 0x1b1a15ec6af0d62 0x1b5418186d98cde 0xfec5c185f9057a) (w 0x1044082800707ce 0x195418085650cde 0x1c0cd42bd829a 0x1a720cdc1050566)) (q (w 0xaf4049819b01a6 0xa0c1a380ee857b 0xa0e1f383fb082e 0x5f4113859f0949) (w 0x1a64459807d07c2 0x1f6181872d1032 0xa2c2be84f70991 0x45c03e8155053e))) (q (q (w 0xf2c00780f3022a 0x1a74141861f1312 0x11ac16785830ad2 0xda4178844b08e6) (w 0x11e423b875f06ee 0x1f608283e707f6 0xc0c35385cf0d5d 0x231c06b85b304da)) (q (w 0x1f4159819b050a 0xfec178837706d2 0x24c1f382bd0ebe 0x41423c8477029a) (w 0x89e28b858c80fb 0x1aea042c0850d7d 0x3f2141c2f90db2 0x1a2436286bf0f76))))) (q (q (q (q (w 0xa0c35d828584e2 0x41423983e707f6 0x1f405b814d00fa 0xf9c13683fa853f) (w 0x24c08282b3118e 0x3f439642bd81ae 0x82434243018e1e 0x1fc07f86cb022a)) (q (w 0x1b1435f878b03f6 0x32415e83fb05e2 0x9c414f82b30336 0x11cc23b847900fa) (w 0x534082809307ce 0x66e1b9835480fb 0xfea0fdc6230ddd 0x2dc0a683e70506))) (q (q (w 0x19bc07e86e88413 0x7ee138830103f6 0xa1437780fd1021 0x9c406481fb095e) (w 0x7fc56582dc81fb 0x12ac2c8851b10b2 0x16140b8885083f7 0x1edc0fd4171856a)) (q (w 0x284255855b02e2 0x11341bb80d9087e 0xe342e585f5153a 0x10cc08a849913f6) (w 0xddc07e848b089a 0x10241fa875f07f6 0xcc0648945000e 0x1f43a283e70826)))) (q (q (q (w 0x9c407481050126 0x36605b8209029a 0x3f635185650d61 0x2624300864b1425) (w 0x33417d82f91742 0x251419180fd0c0a 0x1d141f384130066 0x364082809300fa)) (q (w 0x156c0508b0681b3 0x1d7c2288a9d099e 0x15a43bd8b43072a 0x1d141f384130066) (w 0x5cc03e80d9020a 0x1f635c809300fa 0x8f2042c26b0109 0x14b416c4093837a))) (q (q (w 0x15f404c8b3f0b1a 0xb6206cc569052a 0x52a07ec58d151e 0xa54121857d037a) (w 0x5c62cd87f0829b 0x2e2a0b9c87b1715 0x10440b886cb12f2 0x53435e81730192)) (q (w 0x1c1f382fb05f2 0x536082856900fa 0x27640578869014d 0x53435f878b010a) (w 0x17bc13584730f62 0x11e423b837706d2 0x23fc16c4085820a 0x1d7c0428604814f)))))) (q (q (q (q (w 0x1aec08284730d8a 0x6f400982c8810b 0x2be14a857d0486 0x296a0a6c5170a65) (w 0xa444df850f0b7a 0x104432c80991716 0xa9c0b88b790d96 0x21434e86bd0512)) (q (w 0x2e0c2f780af1686 0x1f430281050ad2 0x41423986c5000e 0x1c05786bc810b) (w 0x15a45c185ef00fa 0x2141338605020a 0x21600386b70d76 0x189412980af0575))) (q (q (w 0x2e7c30986410bd6 0x78c2b48b4308a2 0x104c3bd839507f6 0xf9c3a183f907ce) (w 0x21403e8105000e 0x17ec31282ba810b 0x5c60a58240815f 0x8fc0b9c1bb0295)) (q (w 0x2a2432541fb8482 0x9642fc85870ab6 0xf9c20883230382 0xdcc1a641ff8456) (w 0x16cc13683690413 0x7fc20b825101aa 0x2141f38161000e 0x41423c847700fa)))) (q (q (w 0x156c269832e83ff 0x9642fb85870c7a 0x11e420881c104b6 0xddc00987d48383) (w 0x105c06a83fb0482 0x11dc23c81ff0382 0xf9c0b0822b000e 0x1e042807d020a)) (q (w 0x200c2ff82b91399 0x242c00981bb0b66 0xfec1bb89f30482 0x1c3f5874501aa) (w 0xf9c0b0822b01d2 0x1f6042807d020a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,52233044156501),(10,8412530502476195242009),(12,564565947324812474808181899412),(13,972894627433619589),(15,5704917069),(31,999917878961823879),(34,360328107061813255),(37,4685981958110337048617),(51,72846340893919642727358599),(55,936832844864536709),(62,84118881362005),(64,247720521641435143),(65,237713202851774116047855476780),(66,5839167542),(69,5476443726140886613743508215889926),(72,33853944789827131569438764),(73,490925348289396781),(76,67077793030189),(83,4686022469615054454831),(87,2361467000100808409132),(97,990910679573143685),(99,990909029164687493),(108,1819524076029878325),(126,7423676388582859890083266424193084),(166,572019282331172911),(168,1085493417432424617),(180,463926292795170823),(184,88255274419400942658322436),(185,10773348932546904498180),(191,8523260544995784310824),(205,418877101442629640),(213,33853944789827131569438781),(214,220455974060076),(225,9445602264933327028384),(227,101167217877140),(229,1080991469287342276),(230,131957301805245),(231,16108069005),(235,6174416941),(238,30239925592079),(240,8117540287063462060180),(244,968391031027835033),(253,10773348928149529100292),(260,418877101442646084),(263,15053047628335000698926),(270,9445818460806795624557),(271,9445818439364641202336),(275,572024230469156911),(282,508942495712141344),(283,980482665629869768148489871384),(285,14905261980171605827628),(303,55617339782617703767531593),(310,27203967239142594794635270),(311,360328107061862407),(313,10847144917140509089798),(315,55529699713069),(317,69826370846779),(320,572024229395554366),(334,1013428127551529110),(337,106115288604724),(339,15100813376),(340,12685058222),(352,106115690905654),(353,88859848212345678522023959),(354,77378373745326616365760657),(355,140200686117036),(358,77380661164109754017374368),(369,454889953395154949),(371,77380144655278989490192553),(383,8523210791),(390,8449622213886123122823),(396,70427898945368676967424148),(408,4021845122763840700453),(415,8892371098750474723463),(436,224306412503116),(438,1144037465621381325),(446,8560262140434176327816),(447,1044961021658767556),(448,495452590436966473),(452,1031445275377049801),(459,38387453479846891496267846),(461,67623992074276),(462,224854020571180),(463,572019280922140745),(478,53331481591825),(486,123709689569481),(490,123709689569425),(491,423386197889835033),(505,120960574849205),(514,391847256133115929),(538,240188478356786131135161884676),(546,1144037465621504206),(575,1761406),(591,77380144799411771899814089),(598,292766964148117536),(601,59380406452284),(602,1040457421158785193),(606,12953329760),(608,495452590638293065),(616,37936372719621),(676,53332622876704),(678,6174761020),(697,69823350923296),(698,684598826245988407),(699,1819489987679658030),(721,213856219611140),(722,247715573369208839),(723,216055242866692),(724,1787951593732325385),(725,69825297104947),(726,213858904293420),(727,222652312633348),(728,3318039),(729,224851335888900),(730,59380406575172),(733,3252489),(735,3350793),(736,1819489987478298665),(737,1153061707239112815),(738,3318031),(739,3186967),(741,3252503),(742,571992890830938144),(744,3350807),(745,10805780496),(746,3219739),(748,3318043),(749,3350811),(753,3318049),(754,3350817),(756,3219749),(757,3252517),(760,3186983),(762,3252519),(764,3350823),(765,216057927548972),(766,14646976032994075500562),(767,217707194990636),(769,222105241501740),(770,5839167556),(772,972895727079120967),(773,56631425687559),(774,56631627227183),(775,59380540940324),(776,213861052039244),(777,216060075294796),(778,15053115173532311601228),(779,490947890895298597),(780,571992890025566240),(782,436892599463755784),(784,105007051874342),(787,508967237274017840),(789,3350847),(790,59380406329385),(792,51132995616845),(793,3252549),(794,3318085),(797,3252551),(798,3318087),(800,222657145061452),(801,14647120165776485146642),(802,217709342736460),(803,14757823148216879308818),(804,218259904036963),(805,224307217989731),(808,3318097),(811,314465183056012789434441646124),(814,3318109),(816,3318111),(818,88255274414892394825711620),(819,1148541615004664012),(820,2213848004917117108228),(821,2213848004917117394950),(822,140202833862860),(824,32946549349750620708782124),(826,250093509938992619872183500836),(827,495452588557656105),(831,14647138180724011745284),(834,123705863905296),(835,824242854582960260),(848,88859811269309687924940806),(871,833250047327371304),(872,382846105198592005),(873,192970331111500),(875,423388948615282714),(877,35738289135648),(878,84122639433780),(880,6174548021),(882,118478493701241618152095750),(927,463922444504809545),(928,463924093772251215),(929,8523595838),(931,59379802611780),(932,69825297276990),(933,4026982453),(934,12953493657),(935,463922444504735766),(936,8560320682271260876838),(937,2576009637333004807194080471728132),(938,47832447057945),(939,572024230469492798),(940,572017629976780822),(941,51682885394454),(942,34088551882774),(944,8523579452),(945,9408924968811891458255),(946,968391031363379333),(947,9371635122109512581172),(948,60480052568134),(949,1013430876733087897),(950,4649007398023202455628),(952,77077323035185857238147232),(953,977365238222061640),(954,454910297179234340),(955,8006751703236677795904),(957,8523726942),(958,3691421732),(959,572017632124526614),(960,55529901023268),(961,833265441161150488),(962,1013428677710029001),(963,1148541615004565708),(964,62129655373895),(966,8523726910),(967,7969714099905612644361),(968,8006706667240404090934),(970,10805780544),(971,25993934493259411985842180),(973,106115288473640),(974,30240126607365),(976,161085299392611),(977,3320765255823988736044),(978,15089679859869974413318),(979,571992890495336480),(980,1026904285508378648),(982,56631627382820),(983,3959857188),(985,69825498669118),(986,46733808074805),(987,572019281996005438),(988,118207768879236),(989,100615582834820),(990,72845197092194933510815880),(991,972894631259349140),(992,65289410570967669760229521),(993,571992890495352870),(994,7969822190145161461893),(995,1044961021927170212),(996,5570527285),(997,201766424133708),(998,33854018585810625662386222),(999,314473646348514927369418973228),(1000,4685909891719199383577),(1001,900803498021822473),(1002,3320765255821304053764),(1003,2140029502323630850052),(1004,32989040255012),(1005,178676679950412),(1006,508966138299252772),(1007,572010484829143110),(1008,34088551882790),(1009,463926291520200745),(1010,6778691661),(1011,103366442524819),(1012,454892702644117542),(1014,8523710556),(1015,571992890495377446),(1017,9445602264932790042685),(1018,4169401060404647960601),(1019,35737685065760),(1020,4685909891719534927897),(1021,67077793128493),(1022,4686022496003333521457),(1023,454914145604223049),(1024,8255144021),(1025,218254266122244),(1026,50583239565348),(1027,1080989268317151304),(1028,184665178586136593),(1029,328801260268757017),(1030,201764276387884),(1031,10133700633),(1033,67076383940677),(1034,52232909922372),(1035,4169401049959085973529),(1037,8254881845),(1038,508960089106333764),(1039,463901001477644326),(1040,7248511061),(1041,108312969494662),(1042,53332018757692),(1043,46733808017444),(1044,30240126844950),(1045,391851654179504150),(1046,1044961021926867077),(1047,47833453846550),(1048,67077793423452),(1049,454892702174330888),(1050,6174507061),(1051,3726571094801937383449),(1052,292766963879641105),(1053,127558718095469),(1054,508929300297359377),(1055,328789163828887577),(1056,60480052420678),(1057,495452589698629654),(1058,508946894765105169),(1059,572019281996005414),(1060,106115691372716),(1062,12953559214),(1063,129757741350981),(1064,60480052568102),(1065,454903699236519941),(1066,117110941868213),(1067,9445746381770670342318),(1068,38387490413869084560539692),(1069,508960090515800137),(1070,9445602261634725052576),(1071,67627347927110),(1072,77379554481080115515695264),(1073,77380144799411771631329440),(1074,77380144799408473029337248),(1075,9445746396066469306528),(1076,7969898764533436194949),(1077,67077793423420),(1078,62129185521700),(1079,508946894630821896),(1080,463926292795432998),(1081,56630687752199),(1082,14832099388),(1083,846777897163235461),(1084,463922444504735782),(1085,463918595878494230),(1086,69826572509278),(1087,8302021240249378193558),(1088,360328106927792145),(1089,454896551270432809),(1090,508966136420106257),(1091,495452589698654246),(1092,828762946816958503),(1093,572019282331623472),(1095,8117414159882596286597),(1096,56631627399206),(1097,8117526740522062389318),(1098,8855337954475728314409),(1099,8855337958878606925848),(1100,508962287257034793),(1101,14315051745353585434628),(1103,463901000940683272),(1104,3136320334185749331972),(1105,508960089106317320),(1106,31131979875570177766735876),(1107,1787959290313760772),(1108,7121289990348714803263),(1109,4685981958111746252841),(1110,1837530776884428881),(1111,4685896383670841393178),(1112,283757015711555592),(1115,3173083187703512612868),(1116,4648863265240792809516),(1117,19042611016973841802141704),(1118,508942496047636512),(1119,8412688192242478907524),(1120,59929558425677),(1121,2662693),(1123,47832917008403),(1124,34088551653395),(1126,45633893752854),(1127,1824027674583752780),(1128,1783495277937418316),(1129,122604070322238),(1130,117110136283270),(1131,463924642386993193),(1132,120960776315061),(1133,53881573171255),(1134,69822679752751),(1135,906210194089666827543739220009),(1136,247725470047715335),(1137,12953329680),(1139,463924644199129120),(1140,40134926139417),(1141,572019282331623504),(1142,62129185767492),(1143,69826572492860),(1144,2361457992901419450412),(1145,508963389318750249),(1146,4648867771589467684908),(1147,4648867771589669011500),(1148,14905216937577322717223),(1149,6174507067),(1150,30224768984008543076139012),(1151,69827176046639),(1152,68916889244802979571605664),(1153,118209714831414),(1154,360328107062009881),(1155,906210194089666827543604756526),(1156,62129185620016),(1157,69825297096763),(1158,633898146602546530435076145214),(1159,22542136057873),(1160,33853465129440271045066768),(1161,6778396717),(1162,33853243727977340482420752),(1163,6107603004),(1165,167679415926828),(1166,33852284393686771224117264),(1167,2576143337577404545406726624821264),(1168,7248511067),(1169,1085497268072390852),(1170,22542136057861),(1171,77380661294669605875671081),(1172,972895723387936791),(1173,4685936903971114770473),(1174,35737349496864),(1175,574473094970082794893887996036),(1176,30239858483222),(1178,1153054008711504025),(1179,247725470584791078),(1180,59380540940356),(1181,972894630655205523),(1182,55531578957860),(1183,6174548027),(1184,463901001410486308),(1185,67103352950434537419497510),(1186,69825297129531),(1187,6778658893),(1188,441403896880578610),(1189,56631627014151),(1190,126452360945775),(1191,572024229395554336),(1192,117110337872046),(1193,69825297080375),(1194,14631403599),(1195,3800484178484821090336),(1196,463924644064911433),(1197,55531914502217),(1198,12027664488512367419431),(1199,2990405),(1200,277331515718200808123054522372),(1201,463906499438460975),(1202,463901001544548359),(1203,2089231806845254059076751080964100),(1204,56631426162767),(1205,14462814868921438027822),(1206,292766964148076561),(1207,55531511914501),(1208,67077457584181),(1209,33853944789819433645621292),(1210,65289410679069454651039877),(1211,55531511914569),(1213,508960090515644448),(1214,508966138030718993),(1215,508963389319012425),(1216,463918595744276548),(1218,10268876934),(1219,572019281391935567),(1220,1842020078028251140),(1221,232759931426677612220204130308),(1222,161084493905996),(1223,1031445275444158665),(1224,1031448024491663561),(1225,1013430876867567764),(1226,508946894630887441),(1227,53332421566496),(1228,50581897322528),(1230,77380144799411771564171424),(1231,6376087637),(1232,391858252256043033),(1233,53330676228118),(1236,1031443076219478164),(1237,8707908163812835532964),(1238,77379554490087314904318097),(1239,4685909894469454929945),(1240,436884902143926289),(1241,69825297129527),(1242,8302007727800557535380),(1243,4362526773),(1244,328780366661992465),(1245,572010484829003831),(1246,91813382119446),(1247,69826572509246),(1248,7969714099905477402633),(1249,571992890830938160),(1250,571992890495352854),(1251,508967236401635369),(1252,1837538475210555468),(1253,70126220906302428560302216),(1256,65289410679057909309161607),(1258,13503584177088541343783),(1259,959367887847719065),(1261,490917101146767368),(1262,436884902144024601),(1263,423386197419933718),(1266,38386715538020300621275180),(1267,88859848212345678522023942),(1268,79171347292193),(1269,83569393803297),(1270,14832804046),(1271,67076383744045),(1272,4543789653634645879776375574003857),(1274,16617114660564635238629881849370001412),(1275,50581092057133),(1276,391858251249369095),(1278,7859195782094451318911),(1279,1031442526463664276),(1280,490936345016475718),(1281,4686022496006085025847),(1282,1153061705090981983),(1283,1067469673342738564),(1284,69826371133527),(1286,7121298999747529670705),(1287,1031445275242733716),(1288,9445746396616225054880),(1290,436884902009765913),(1291,9445818439364641030297),(1292,55529028624425),(1293,1837521980522930254),(1294,3763586205431351590988),(1295,55528894382085),(1296,463901001544704022),(1297,2990417),(1298,47833453633555),(1299,463918595274121235),(1300,33539064520742),(1301,47832447000584),(1302,6644531285),(1303,423386199231766547),(1304,1085491219550249153),(1305,255042852133805447216663412740),(1306,67076987822125),(1307,4649011904371877331020),(1308,47832447107091),(1309,67075914219597),(1310,13503584176538181550119),(1313,30225949715258441121996806),(1314,65289927187903518518485139),(1315,423386197419933721),(1316,68009936535594184767242373),(1317,139652338819167),(1318,53332622876752),(1319,62127776063527),(1320,67076383842349),(1321,84023517582450822507331602),(1322,67103352950413652806238343),(1323,69826371084375),(1324,30830486416546749686530052),(1325,38386900045993434027507756),(1326,4027015221),(1327,53332622811168),(1328,240187571441019956135555612716),(1329,117107988676740),(1330,1080990362929848399),(1331,30829305680793252013326340),(1332,70125593703468927116034120),(1333,21761550277852453192908804),(1334,21762140573662811898560516),(1335,17531416839961858464342022),(1336,508967237542551600),(1338,436896997912944708),(1339,9445602264933595480209),(1340,60480052158502),(1341,495452587550883862),(1342,495452587550908438),(1343,572013781216305199),(1344,55528894382121),(1345,77379554481079565961142425),(1346,3542193746401240399948),(1347,572024230469533775),(1348,55531042127945),(1350,1783478785128718412),(1351,13503521126143398363185),(1353,6510256210),(1354,69825498636350),(1355,454892702644117512),(1356,959370087072440473),(1357,391853303446970393),(1358,30830929165428868883472390),(1359,3800484190580187258921),(1360,4095641109555126394930),(1361,463904850171043881),(1362,463901001410486280),(1363,7969822190145161552008),(1364,29017540449518823783596048),(1365,34156176199688195385278510),(1366,216195324652494865),(1367,4685972946511357853718),(1368,3959873589),(1369,65289853400915678338285701),(1370,1071984270166507591),(1371,391843405828792327),(1372,391851654179504153),(1373,549493036447842323),(1376,423386199232012307),(1379,391851654649405465),(1380,4685936913316963606569),(1381,55531914371117),(1382,70125630574459423940616337),(1383,31131795439656287464644612),(1385,436884902143983641),(1386,161082346160172),(1387,7248502869),(1388,1004372540053184550),(1389,463904850170945558),(1390,328789163828871193),(1391,38085295888475773427105836),(1392,279808000370424894123485380652),(1393,508963389520125993),(1394,8523710524),(1395,4685981954812271992864),(1396,572019281995767863),(1397,255045269358156281734655688708),(1398,314470321470447075264389660716),(1399,572010485164728400),(1400,4685981954812607651913),(1401,508966136688746544),(1402,17531453733450004876681220),(1403,53332622925904),(1404,55531847458889),(1405,1825632288867770111421064421892102),(1406,572024229798355023),(1407,314465485176787228646323568644),(1408,6107603012),(1409,55531444805705),(1410,25993897608793307228454916),(1414,69826370871355),(1415,572019282398552126),(1416,69826370838587),(1417,483381),(1418,40134926082070),(1419,360328106927792153),(1420,68010268698602296885641361),(1421,283753167957860360),(1422,143617668984422448746939432964),(1423,508942496182009897),(1425,3800452665381587591190),(1426,7248535643),(1427,1837530776884461600),(1428,7248240693),(1429,14610393325660497461292),(1430,27203708975711765798461486),(1431,508942496182009901),(1432,62126769553453),(1433,62129789599789),(1434,30829748429675369062522886),(1435,67077793497165),(1437,108308271325257),(1439,1819524072808636460),(1440,572019281995808830),(1443,67627347927078),(1445,240189082819664412155060797484),(1446,508950742586228783),(1447,15052980065543490486348),(1448,14647106637931078631428),(1449,56631426015279),(1450,508950742452011053),(1451,11073413173),(1452,47831507476487),(1454,62128782958640),(1456,123616465476733266517180420),(1457,62127776309296),(1459,69825297244231),(1460,69824827506767),(1462,508966136890007593),(1463,807160482324201356930176049158),(1464,106113677393944),(1465,88859811120683203371794438),(1466,29017540436006924584230928),(1469,8892344059559316725920),(1470,4095641094161963606038),(1472,59929625272356),(1474,508958989997170729),(1475,12953493528),(1477,1499238),(1479,140201154904118),(1480,12952436760),(1481,65289115526649130328965268),(1482,1783487578738401321),(1485,2271877491727505767392287643779116),(1486,7248289851),(1489,30226281806193013062418436),(1490,30240126869509),(1491,50582702825532),(1492,7248511027),(1494,391858252256043027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21403e80070ae9 0x23c2003c3e707f2 0x2160f1807d837e 0xb92082c3750699) (w 0xaa412641618256 0x23fc0a641c1816e 0x7fe08380a4829b 0x131c2628025140d)) (q (w 0x144c0b684d8804b 0x94e27d8aaa84a3 0xa0e4348aa70015 0x14ca142ca4f14cd) (w 0x26e2144c5370722 0xad4053429f822e 0xaa602480ee814f 0x1ed215ec50d09bd))) (q (q (w 0x4741e442c98026 0xc060f3818485bb 0x44a1a3c3a706b5 0x11443d143a7839e) (w 0xa2c45443cb88b2 0x96c0ed88f687c3 0x180a21fc4050867 0xf6c254444d8bc6)) (q (w 0x10c18e835c8aeb 0x3fc55386868b0f 0x49c42682ee8b7b 0x17be1958a328b9f) (w 0xaf22fbc16f0fad 0x2b540a542bd863a 0xfe418184348c03 0x8ea181c3e707f6)))) (q (q (q (w 0x1344c4423b855a 0xf4c1ed836e886b 0x188e1e083528c3f 0x1d4a312c2d70a6d) (w 0xed41aa4655827e 0x19be1e088808cb3 0x243a343c1191011 0x149426f46898232)) (q (w 0x1b561178ba28d33 0x1d2a36cc0d30d75 0x1a620b9c77d02e6 0x4242244699866e) (w 0x18608e80608213 0x13120aec15d0579 0xecc24c42bd89c2 0x1b8e02380f08dbf))) (q (q (w 0x14d23a2c22d0f45 0x7d42bb47538b12 0x1dbe2888ae08ebf 0x1a6211ec1390479) (w 0x5b440f469989ce 0x1600286a08ef3 0x290a350c32515f5 0x1543ea478b805e)) (q (w 0x1640794793876e 0x1e7e03583608f33 0x1eae28a850f14b1 0x2a723d8c1bf0a65) (w 0x1e4c1a847d582ca 0x20342914793869a 0x1fae09f82408faf 0xc0a3f8c2d31035))))) (q (q (q (q (w 0x1f7c24c878b071a 0x125c066845301e6 0xf9c08d860501da 0xa3411f430388e6) (w 0x114e117824087cf 0x9dc12181470cd1 0x5d6016817484ef 0x1862302c0070d81)) (q (w 0x1d7c16f478b83de 0x2dca3afcb3f05b6 0x138c3e34809827e 0x6f40da85369023) (w 0x1adc02b868c9033 0x80459f481f81e6 0x223608d8ae69097 0x212e16d884b05c1))) (q (q (w 0x227623b83ed115d 0x51c50f82fd0f01 0x212c0d385768f03 0x175408341a78ebe) (w 0x143455a8ac68ebf 0x34c4de80d30eb2 0x6ec13e8b349097 0x28ac3a581db156e)) (q (w 0x8ac3be840504b6 0x5743bf48a981a6 0xa4c256824282bb 0x96c01a8418895b) (w 0xbc52c48af81ae 0x1b962d386e49167 0x1b8a45ac62f0611 0x4e44fa46e381a2)))) (q (q (q (w 0xabc2e048c58282 0x23122e0c2e105b6 0x11c445948c58456 0x112459c415082e) (w 0xfb420a40458786 0x2caa472c4771197 0xedc29b853509fe 0x2b0227fc645172a)) (q (w 0x57c3f0490f87de 0x35c47049198572 0x24ce0a0824291c3 0x213a107c39d041d) (w 0x8ac441484f89ee 0x260e1158a2092f3 0x21e24cdca190d8d 0x34c34349a582ce))) (q (q (w 0x269e2ac873e8d0f 0x24724dcc5590fbd 0xfb439f49bd83a6 0x1cfc2aa8380939b) (w 0x274e0b38ab8939f 0x27660b383231571 0x2b1c42182ab0b85 0x11ac20c45c381a6)) (q (w 0x180a2e1c0d30b86 0xaac50249e1856e 0x1e7e217879e93c7 0x5d60cb81750321) (w 0x26a2423c167108d 0x78c45c49f3885e 0x27ee5578a4693eb 0x2622502c0bf0d71)))))) (q (q (q (q (q (w 0xca43b44a0780a2 0x46c4744a0b8a22 0x162c0f1851e9427 0x1d262a887490a3f) (w 0xbc427b81370991 0x16c4408537032e 0x177408f44c9840e 0xb0c20c48818c22)) (q (w 0x288639f83230aaa 0x28ce1b4898901e1 0x8fa51fc50f14ad 0x3545a847458e8a) (w 0x184c0ef896a9483 0xc224b5c4c110e2 0x290e1a9834d001e 0x296652186331519))) (q (q (w 0x16e42d383ef1759 0xd341a9800f00be 0x170a02fc32310e6 0x34c4d14a678646) (w 0x3400784be94e7 0x2a464ec86c89517 0x2d4a405c3231015 0x1d9c35a4aa78aae)) (q (w 0x2336466887a8ecf 0x2aae1e783d906dd 0x1062429c05310a5 0x28ba557c0d10656) (w 0x289c5754a2f87de 0x4b458c4ab58646 0x210c12a84dc956f 0x210c2c484189573)))) (q (q (q (w 0xf9a55ec0d3158e 0x14c1a843e7845a 0x28dc33185a705ee 0x10641f6839908fa) (w 0x34c43989a11086 0x1ae2331ca270646 0xacc425415582aa 0x83648d820c957f)) (q (w 0x20e2560c4550afd 0x1f241fc4839823a 0x2b0e00681908f93 0x25c2562c15f1639) (w 0xde42824ad189ee 0xe3c2aa841295ab 0x13e42994ae192d2 0x2bae00386c295cf))) (q (q (w 0xac029822b1609 0x2bee07680f3047e 0x1a32582c02b01e5 0x740444b07822e) (w 0x26b200ec111021e 0xdba044c36f090a 0xa3c52d410f90fe 0x1ec3464485852e)) (q (w 0x8f614c823c90ff 0x22824d6c44f06d1 0xff41fc802b001e 0x264a450c0ed01e6) (w 0x1c3754993818a 0x1c37e4b098dda 0x13261e184c89617 0x8e414586dd048d))))) (q (q (q (q (w 0x15b42b582529633 0x1dbe3b78530963b 0x1cfa0e1c12f0385 0x132a590c3ed08ee) (w 0x8fc09b855315a2 0x17fa568c2950486 0x642595c32d0c76 0x2ce609e860f0372)) (q (w 0x104a59ec29505b1 0x8225a1c3ed0876 0x14bc521420986ee 0xdec5424b4589f2) (w 0x1b4e369847a9693 0x2b9a3acc2b30eb1 0x112c2c04b51840a 0x101e17884b7080e))) (q (q (w 0x13725adc3930f45 0xfe20b7c16f064e 0xe841a04b5f87d6 0xe8623188608683) (w 0x9ea430c91b0415 0x13ec3a3427b856e 0x257426b474785e6 0x113c490491b89b2)) (q (w 0x257622a88209243 0x1206240845d0945 0x264a5b2c4f70fd9 0x1ff44e1499388ca) (w 0x3ba3fec5690566 0x11643a34b6b805a 0x20c62b488308e8f 0xe6a5b9c4f90c59)))) (q (q (q (w 0xe6e04c8299028a 0x104a5bbc50f0701 0x12525bcc3ed164a 0x1dc25bfc3bf08da) (w 0x154420b47718266 0xdfe1bf81ca9707 0x2e265ae85150ef5 0x255e2558b5312ad)) (q (w 0x2ad21fbc77507ed 0x126a3bac0530092 0x2e361da8ab588ae 0x25a18cc3190805) (w 0x213204bc09b074a 0x8140c8409b842a 0xe961028b3c842b 0x3c2426c05d113d))) (q (q (w 0x2b7a44fc0490062 0x12ac26d876903be 0x15d6231857495bf 0x21942ba848106dd) (w 0x6fc0dc82e08903 0x169602485a4972f 0x2b125a7cb4f092d 0xe4c54e4b998522)) (q (w 0x2e7e0ed88b8953b 0x126c24b838f0791 0x2e8e21584a09743 0xc22219c43304b1) (w 0x11842004bab86e2 0x2ebe05c8400975b 0x90a5d1c4651745 0x10025d8c1b7036a))))))) (q (q (q (q (q (q (w 0x7c24d4bb388ca 0xe8c1f24bb588aa 0x112c36e840087cb 0xc4c4da46dd87ea) (w 0xd061a0841c8627 0x1ba05ac0b501f1 0x1be03a83d1068e 0x12021a3c8750949)) (q (w 0x1f2c46f43d1883e 0x21d61188ac48903 0xb3609382cd0b9d 0x23c22e7c2071559) (w 0x14da46fc2b70572 0x26c16249b583fa 0x124401409b90ba 0xacc46f42c580a6))) (q (q (w 0x2ab6159858c91bf 0x23b25dbc6331485 0x182c4b24bb98956 0xa1e118828692cb) (w 0x29da1b5c36b06d9 0x147c2c7436d8452 0x162c1ca834c8a3f 0xcca53bc475075a)) (q (w 0xcce1a68355005e 0x2eee23a83ad0929 0x9f42bd80850ef5 0x2162b487430ec2) (w 0x6a2e6c11b0b99 0x6ec25f401b817a 0x12fe5a9858c817b 0x21624b811b0109)))) (q (q (q (w 0x242c3d182970575 0x15a42c7877b03c6 0x12825dec6410c52 0x16c08f4bbf825a) (w 0x841c283169783 0x13e42da8a888043 0xe34570438585f2 0x1fec2a9823c871b)) (q (w 0x2a263ce80f28b6b 0x12dc56a895f1755 0x20324afc013037a 0x1d0c28f890b03c6) (w 0x242e2b4847714ae 0xb0a570c00f0609 0xb0e20c84130aaa 0x2c0ab882d0015))) (q (q (w 0x2bae57586c0905b 0x1b5e1f484510dad 0x14b41cc843b0f99 0xb642c7858d03b2) (w 0x1d842b4897106f6 0xf641b14bc3852a 0xdd43d1430b8616 0xb8416d858103aa)) (q (w 0x1f21ecc999127e 0x2f162bf807d84fa 0x20ae017802d1055 0x1f2a5e3c5530f85) (w 0x1d842be80fd06f6 0x15a42bf843b0ad2 0x3f63c687430732 0x1f2e44889d50ed1))))) (q (q (q (q (w 0x29824c9c9930d71 0x297c24b8499089e 0x964139825a93ab 0x2a3c46e880c94bf) (w 0x1fb417b8104901b 0x216430182090b5e 0x6e42be41058a36 0x236a17bc29705b2)) (q (w 0x41420682311542 0x1d0c46388cd08ee 0x412206c8730646 0x1624487873f07da) (w 0xc8c439840d056e 0x141417e834c820b 0xbf6320839f0722 0x8243f683751401))) (q (q (w 0xe441378802881b 0xfb41f787a305fa 0x19ec3bd84190826 0x180c1ce85ff14b6) (w 0xbf60f1877a84df 0x10ac3c248c78e86 0xfde17c83f68f0b 0x1ae23bac05d0ee9)) (q (w 0xf4c1d4427184e2 0x2276081889c8753 0x147a500ca1d0ab5 0x18564e486830c2a) (w 0xa6457281bd0fb1 0x94c22d87ec9393 0x15fa50ec6110cb6 0x1c6a21dc56b0876)))) (q (q (q (w 0x2c2c37d4a61800e 0x24de49b8190951f 0x9fe13f827d04b1 0x284425083d30b3d) (w 0x268454e84149543 0x159c3794a9d81a6 0x2f264cf86d29617 0x1dea5b3c39316cd)) (q (w 0x15221c7c391071e 0x46c030439188e6 0x76c0f184dc80c3 0xd4c5d583508a93) (w 0x1d603a80b49797 0x264205ac4650185 0x13543bf4bcd88ba 0x2f3e0698abd08e6))) (q (q (w 0x2c8e06984731645 0x2b32415c02b1055 0x11743b5433b8676 0x24ac18e89428ed7) (w 0xfa41f5826c9287 0x2742136c3fd07f2 0x2a4e8c0e50852 0x15ea566c9d1148a)) (q (w 0x1e8c1298bd188ae 0x1e341478281101a 0x1ecc46e84cd0ad2 0x46c3d381b70566) (w 0x1ffa2e6c6c90b9a 0x20364ad84590aaa 0xda44f285d114a5 0x294e2ac83e907d6)))))) (q (q (q (q (q (w 0x281e0768a0701e5 0x2ad2496c1f91259 0x11c42368369115a 0x2e40804ab5964e) (w 0x140c5658ae4964f 0x2f4e23988c69597 0x127a141c9d10505 0x184444d49d18b2a)) (q (w 0x1e263c484129137 0x22b21a2c3450825 0xd525eac4f91242 0x18725ebc2f5128e) (w 0x20bc12c461d863e 0x2f6622b8640905f 0x2b5a5edc3ad0931 0x2f7633d83690a0a))) (q (q (w 0x1fb25cbcb9715c9 0xda25e2c569178a 0xf6424d4bdf871a 0x12541ba857a87b3) (w 0xe745ee4be188ae 0x15c415b828697c7 0x26d627e89b4850f 0x2f3c4ef4be593ca)) (q (w 0x2f9e2378252979f 0xec45f4c4710929 0xacc0b389428763 0x61601c81849287) (w 0xaa25f5c05306a9 0x11945df42a9819e 0x13ec312857c977f 0x6e44304625876e)))) (q (q (q (w 0x27ea430c5310a6a 0x57c49b49fb81a6 0x218e2438862926f 0x1dc622e84830ee1) (w 0x1632409c3771025 0x2f1e1598167178e 0x13fa5f6c0cb12cd 0x204c3d144ff9006)) (q (w 0x29361df8a4c97df 0x21d207ac0f50035 0x9944eb48758466 0x2fc642c820e93af) (w 0x32c06786550ef9 0x59c3f08983056e 0x1d0c5f089e497e7 0x7925fac5691392))) (q (q (w 0x77428d816d0ef2 0x2a244534bf78572 0x2fee46e81e497f3 0x19043148ab1057d) (w 0x15441f6832917c2 0x5b420284150832 0xafe11580d304b6 0x2582314c29111f5)) (q (w 0x12dc4b048fb86f2 0x1df441083fd0026 0x96c0ed85f692c3 0x7822fbc22b0eba) (w 0x10c405f81e188c6 0x118e4ba8acc817f 0x1ae24bac33906b1 0x8bc55d426184c2))))) (q (q (q (q (w 0x2b361e583f89577 0x1c8205ac42b0169 0x2ffe3958bfd800e 0x2baa10fc21f0d71) (w 0x6bc2854c019462 0x159c60086ca835f 0x78621581e08a17 0x1ef2600c0070e39)) (q (w 0x142c35f47bd84ce 0x204c1f480908a17 0x13444524c0387fa 0x301e59487a2980b) (w 0x90a604c8550d71 0xa645728c0b837a 0xf245118504981b 0x159c5254a2386ea))) (q (q (w 0x1b02607c0850b06 0x1ae4607845510aa 0x142c36286b9170e 0x2e1e2b086cc90ab) (w 0x115c576485590aa 0x1e2c2bb85c095db 0x17062a989708aef 0x12a2607c8cf034d)) (q (w 0xa5c1ce43dd87ba 0x17062e0823e9823 0x1ae2609ca071569 0x13e43ee4015802a) (w 0x6be0d785468fbb 0x9ba2a3c89f0dc9 0x30563e7889f863e 0x232a60bc0b30495)))) (q (q (q (w 0xab436d48cb88da 0x35c19284189833 0x301e04c8c0681af 0x306e15982b10fad) (w 0x21d612c887504b9 0x2e62123c2470d71 0x101c3ee4b998532 0x1b0a203c4f90966)) (q (w 0x20f434847dd81a6 0xf7609683dc983b 0x4b41ee88670111 0x2bde2368af68113) (w 0x1d7260fc51504a5 0x184445a4c21914e 0x128c5088786916b 0x24c2be43dd87ba))) (q (q (w 0xbc456840938532 0x8560b382149423 0x290a611c2a50d71 0x1ae2612c4f909f6) (w 0x2e43df4a999532 0xa943a586b88f7f 0x24c45a642a58516 0x2d3602980ee9263)) (q (w 0x2ef23c1c7830d71 0x1252613c74313ca 0x2a12614c38f08ea 0xae450e4c2b88f2) (w 0x1e3413d8b3708f2 0x295e2b48a570ef6 0x103456081ab0fd9 0x11d4237856908aa)))))))) (q (q (q (q (q (q (q (w 0x2e5e5cb8b3e8357 0x1ae223ec43b08f9 0x11c45ed40c5818a 0x2de05b86b897b7) (w 0xb840ea84ad0e89 0x113c24b474585b6 0x24e2ac8092985b 0x103420c8a2515fd)) (q (w 0x145c47f853495ff 0x102c11781fe985f 0x19fc40185d908ee 0x30bc58985ff0c06) (w 0x15a404c8aff0692 0xb7a0ffc39f0092 0xc8c55e47538ea6 0x16e63af85b8957b))) (q (q (w 0xd523afc3bf1369 0x1ae257fc813076e 0x91435c414f829e 0x92612486b8848b) (w 0x1ae2125c24b0d71 0x30435c424d849a 0x2ae05586b88183 0x1ae2059c0b30d71)) (q (w 0x54c35c40bb8176 0x98e13186b882a7 0x1ae2132c2650d71 0x55c35c42a18542) (w 0x9d611c827482af 0x1ae20acc23902b1 0x7a435c423990ee 0x71e0e386b883d3)))) (q (q (q (w 0x1ae21f9c3f30d71 0x235435c48779202 0x24064a886b891ab 0x1ae24a8c9fd0d71) (w 0x1d9435c40198032 0x27f652286b88ecb 0x1ae2063c0c70d71 0x12d435c474d8e9a)) (q (w 0x29165bd86b8896b 0x1ae20e0c1c10d71 0x2c6435c47e78fce 0x24ee49d86b89633) (w 0x1ae2416c82d0d71 0x275c35c476b8ed6 0x118e23186b893af 0x1ae25bdcc170d71))) (q (q (w 0x236435c40bf817e 0x3c00688268d73 0x1d0c1cc86d2904f 0xd4a46cc5690b1a) (w 0x3ba60bc38f16ce 0xb241214c31914e 0x30ce09c82428593 0x8ac12d891915e9)) (q (w 0x195615b865495eb 0x4e43f082b715e9 0x23fc5964af5827e 0x2a1c2998b2504fa) (w 0x2cdc3bd878d15ca 0xa841254c358ad2 0xd8c01d882c8543 0x2eca01dc93b06b2))))) (q (q (q (q (w 0xa3c6084359885a 0x2ece27c8c349277 0x1d62608c5630d91 0xa740874c378a1e) (w 0x1b2a087c33d084a 0xffc17886c71772 0xa7621283891822 0x14ec22483a906dd)) (q (w 0x127c25083610216 0xdc01e829d07be 0x109419e810f0836 0x1094061800b0f0a) (w 0x119421284010162 0x2b9421d8b48806f 0x57420c403d8ec2 0x27ec53d410b93be))) (q (q (w 0x1624085410f82ce 0x295a085c0d31096 0x155c46b415d9412 0x27943c6429d84ae) (w 0x6440dc8ae48713 0x25821ffc1390532 0x15a422a83fd1026 0x208446089608837)) (q (w 0xa760b3829c8893 0x3e224fc13913b5 0x14ee035842901ca 0x294a3c2c8690f75) (w 0x20861fc83fd06f2 0x2752425c37b0a09 0x253c3d14961919e 0x13ac555836293b7)))) (q (q (q (w 0x295e6178be686c7 0x29ee0ef81e30fc1 0x402555c1f30a6a 0x8cc06d4b49816e) (w 0xa743e1825d0066 0x17fc10785cb02ce 0x5044254c398566 0x212e0d487af1652)) (q (w 0x26a24f9c0b913e5 0xf3c4ba4017802e 0x298c4d4497586de 0x263c234846112ea) (w 0xd8a234c30f09d6 0x263c2308469002e 0x1f743764017861e 0x46434643638db2))) (q (q (w 0x11861f189f30d3a 0xf8c230881f0d39 0x1df40bf446193e6 0x2b944b8828b05de) (w 0x5fe40881370ad2 0x1264239877d0dd9 0x137c0cc817f022a 0x13dc29f85390a7a)) (q (w 0x248c2b281370d9a 0xc3c25a88110aba 0xd5c1d5842109d6 0x5fe2308187002e) (w 0x1a6c0cccc0d15d9 0x11cc50484990232 0xd5e3d786c315de 0x1ac457781991411)))))) (q (q (q (q (q (w 0x27cc3d783570d56 0x5fc1f183ab0842 0x11840aa8137002e 0x164c29c84c28333) (w 0xafc34743578b2e 0x11ac24c81190d36 0xeac163826706ae 0x2b4436186bd02a2)) (q (w 0xf8c27589f30d3a 0x5c210817f061e 0x664366846102aa 0xd5e1878ad082ff) (w 0x1af42cb82c705cd 0x13ac1ab82430516 0x55409b830f02a2 0x5fc0cc86cd08c2))) (q (q (w 0x1b1418784eb098e 0x1b120a8c0170856 0x1f320bfc0170856 0x1fe43bf8b6709aa) (w 0xae422b844f148e 0x34c2398a950fda 0x283c3be80c48333 0xd0c2578a69026e)) (q (w 0x112c00b842109d6 0x1a72163c4f70fda 0x13dc29489f30332 0x136a0ccc17f058e) (w 0xb1e0b381930b0e 0x130a087c0d3021d 0x666275830f0332 0x13ac18782c70d91)))) (q (q (q (w 0x2a72163c6b702a2 0x96c46584d317a2 0x153c2ab80d31342 0x28a459642e78aaa) (w 0x15f40c88457089e 0x59c3a089370af6 0x13dc173869f0d62 0x153c2aa89f90986)) (q (w 0xc3c1a182c70aae 0xb1e4f9817f09d6 0x13ac16381370f8d 0xb9e2ae86cc858f) (w 0x10843618199058e 0x2d5c0aa4199802e 0x6660cc84eb0f8e 0x13ac1878b650985))) (q (q (w 0xb1e2b086cd0896 0x1aea230cbe11779 0x1aea163c199058e 0x11a62b081998332) (w 0x298a25ac9b90481 0x137e27587c70046 0x12d41ab87bd0df9 0x5f4036835d063a)) (q (w 0x1b34283815909be 0x1f1c26181370046 0x5fc0a884eb061e 0x5c21084690332) (w 0x283a00bc2c7141e 0x5e00b80c5058e 0x200c24c83bd1519 0x546239887c8047))))) (q (q (q (q (w 0x27fc3b280b30015 0xca442084128167 0x1dfa0acc4710a22 0x10ac55b419988e6) (w 0xd5e5cb82da858f 0x18ac20a80d30575 0xaee3e6861507da 0x276a1aec93b12d9)) (q (w 0x115c22781b90ae6 0x25c408d80a705c2 0x6e62b482950ec2 0x1eca234c46f1859) (w 0x2442d688cf05fa 0x14145dd86730cf2 0x29ec2c642fd8af2 0x137e01a8a6e896b))) (q (q (w 0x2f8413e81bf05f9 0x1d0c56084550fda 0xf2c2a642fd8ad2 0x28443da45058f46) (w 0x13f42824507852a 0xefc298453995ca 0x14fe5c088048a7b 0x2d1a2a6c84f07f9)) (q (w 0x161e2878c2f149e 0x2444b983991619 0x23fc0e98b468b27 0x1a7e014826c8c57) (w 0x26323b2c51b0f19 0x4c0a583e905e6 0x1dfe40283f907fa 0x9fc12e816b11e1)))) (q (q (q (w 0xc43ae416b819e 0xdc445047bd8fc2 0x148448d47c787fa 0x19123eec6390cfa) (w 0x6fc05e481f94ee 0x55e0ab8316817b 0x6218bc323124d 0x12d200cca0504ca)) (q (w 0x16bc2bb44b58572 0x46c3fb4577924a 0x1fde38286b30e62 0x2cdc58682b514b5) (w 0x1fec28789bf10fa 0x24445db48418ad2 0x11e41cb48a18c8a 0x2f0a1cbc38f0a32))) (q (q (w 0x33c2d149118566 0xb452f40cf8196 0x17c4067882901de 0x2782016c1730bce) (w 0x1baa067c2b91392 0x2ca4301417388aa 0xb6115802c8be3 0xd5c49d88ff0c31)) (q (w 0xef4234864106d2 0x1ada1abc569023a 0x308c12641a5834a 0x246e51d8be28c33) (w 0xbba0aac1550d6d 0x1b0210bc59b042e 0x2ac12442ef8a0a 0x14166148a528157))))))) (q (q (q (q (q (q (w 0x1afa493c5670d75 0xe3c449496d93e6 0x1a603486b692eb 0xf6e23383db1505) (w 0x263637889f30dd1 0x1ada1acc0b906b1 0x103c3c941a18342 0x18bc41483af1756)) (q (w 0x23142d18b991556 0x8ac470813f0282 0x1df414883ed07de 0x2c74483440f8e96) (w 0x1a0c0c4855b0ad2 0x17fc1ce8a390c92 0x50409f822b118a 0x18be1a481948313))) (q (q (w 0x2ab43c9c399041d 0x263e2a985ab120f 0x2362475c4fb11d5 0x2d424d4c45108b2) (w 0x276e5ce89b993ea 0x1b124f0c9eb0d89 0x109c57549e993d2 0x99408a80fb085a)) (q (w 0x3d457549f9816e 0x3d64fc80e70f76 0x10b407b80e715d5 0x2dc08a80f50202) (w 0x208c4a840f584ca 0x1b0c00386c113ae 0x39c07180df0d9a 0x1b12071c2650ac2)))) (q (q (q (w 0xb540cb40e781ea 0x1e436186b7152a 0x97c34a48238086 0x474411869b0d26) (w 0x3ec217842301ee 0x275c09b86cd022a 0x9942b080e30aca 0x27c2073c0e7016e)) (q (w 0x39c4f482650ace 0x38c07a8115016e 0x39e23b8c2a81c7 0xdec1cb8b431509) (w 0x3d63b08ae50646 0x91c215828b0d7e 0x1b0423280c50802 0x159c36486c3000e))) (q (q (w 0x122c2b086cd0aca 0x24e207bc0e313c2 0xf2200c5011026 0x1d0c28d8519090a) (w 0x200a34dc5690b1a 0x296c2ff82e3145e 0x1a6c15a82d5055e 0x15a40b48a350802)) (q (w 0xb4c58787ec8d37 0xeac25283470896 0x38c34e4347822a 0x208e4cf847a8757) (w 0x1c4a8c5670d85 0x6f456e86be93d3 0x1b2c363897302fe 0x18541b3845a82ff))))) (q (q (q (q (w 0x28d459f839d0cba 0x2b941bd817f0d36 0xb4c16a82af0ec2 0x5fe3608569056a) (w 0x2b740dec1370495 0xf435f828b05ae 0x1d0c2358479058e 0x3144c986c302fe)) (q (w 0x1adc4f486c108ca 0x2c1c4f089eb04c6 0x3dc2b083ab0d9a 0x21045c5403d81c6) (w 0x1b344f089930d86 0x38e2b0803d01c6 0xb4c15784fb0a71 0x1b244df888b056a))) (q (q (w 0x2e2407186c10aca 0x98c35b803d040a 0xf607b85610d9a 0x1afa071c0370d81) (w 0x14c0ff40f7802e 0x3ba0ffc41102ff 0x191413682c50c16 0x267c4bf83eb05e6)) (q (w 0xb1e51683f907fa 0x195a1d5c43b1859 0x1ada234c94f08d2 0x10ac1d044f189e2) (w 0x26e095809a8743 0x2c62231c42908c5 0x4b41ee4539852a 0x18560ec862a87bb)))) (q (q (q (w 0x1702315c517183d 0x27cc00c45c1852a 0x29e2b480a68033 0x23121cbc329072d) (w 0x13ec5a24657827e 0x222e1b3890a8d37 0x1ada10cc2190d6d 0x53c35b421b8436)) (q (w 0x84610886b6829f 0x1ada111c2230d6d 0x13b435b4225844a 0x139627286b689db) (w 0x1ada277c4ef0d6d 0x99c35b44e989d2 0xa8e15186b684cf 0x1ada109c2130d6d))) (q (q (w 0x1fc35b407980f2 0x1ce03986b680ff 0x1ada038c0710d6d 0x1b435b406580ca) (w 0x54e0a986b680db 0x1ada135c26b0d6d 0x5dc35b426384c6 0x5e60bc86b682ef)) (q (w 0x1ada0bdc17b0d6d 0x1dc35b41818302 0x5f60be86b680ef 0x1ada138c2710d6d) (w 0x68c35b419d833a 0x67e0cf86b68347 0x56a0c1c1870305 0x61c13c415b830e)))))) (q (q (q (q (q (w 0x13d60c384f484f3 0x9d2279c18709e5 0x1c0ae4187830e 0x9d61188c3882bb) (w 0x127e14c849f15c9 0x12fa35bc155098d 0x27cc37d44bf8a36 0x1b32462c7010df2)) (q (w 0x1e6c166490b8b2e 0x15f2166c597044a 0x99454c49e99036 0x155c2bc84ba93d7) (w 0x26f24f8c2410486 0x26f60cb81931226 0x2ba4fcc26705d9 0x1b8c2bb4a0f981a))) (q (q (w 0xa54371866a8aef 0x83647f820c9423 0x97411881df131d 0x2d84341498f84b2) (w 0xc8c4b587cb07da 0xe5415d47cb944e 0x28243fc8be112a6 0x11cc4dd8a9517a6)) (q (w 0x28d44c742bb8ad2 0x263e2b482b3155a 0x4ec56e81fd0a3d 0x154419189e504e6) (w 0x277c20c83d70cfe 0x19142fa841501ae 0x34c47286130cfa 0x3bc006824081af)))) (q (q (q (w 0x9ce2ac86d48277 0xc1e1fd8377060d 0x2daa1ebc07f0345 0x2d7c2d743fb9296) (w 0x123461787a28833 0x147e2b4845708ea 0x86e10d82130365 0x3ec07c818700fd)) (q (w 0x1fc2788360830f 0x186606286188cff 0x34c4d084d31051 0x13ec57944d38aaa) (w 0x197c303845b0416 0x1b3236ac39d0b5a 0x5fc478494b8b32 0x2b9429b827f036e))) (q (q (w 0x2a1427d83b715fe 0x57428b85150ad2 0x9fc315417f91ca 0x23940bf87610fda) (w 0x1aec36586bf02ba 0x166c24582cf1296 0x2bac1b186c307ea 0x1c1ac86c082ff)) (q (w 0x5fc34e86c313cb 0x28a60568b9282ff 0x28a2516c0731491 0xa4411f4a2981be) (w 0x30d459b826f0aae 0x143c1918b770132 0x9be36586bf0ad2 0x25363c6894d0d95))))) (q (q (q (q (w 0x1e3435f83230a91 0x1b0c524c59b04de 0x294e364894b0a1e 0x1ce4137851b1491) (w 0x252c2cd8a530e52 0x1d0c58980ae84df 0x15a404c88c71297 0x10340ff8afe9493)) (q (w 0x2c4c52d41ff8ad2 0x1a740ff85690132 0x15941374a538d7e 0x99c09a822305da) (w 0x76c1e1883f0d1a 0x89c61786bb0556 0x1af452984b511fe 0x7fc362864101b2))) (q (q (w 0x160c20484771496 0x1afc1cf85690d3a 0x9be58987a283ff 0x1b52525c5690132) (w 0x2ca44b8805d00b2 0x13ec5f08aff0af6 0x15a404c839f1496 0x4c1aa4059918e)) (q (w 0xa544b882430a56 0x17fc05782c51006 0x251452446d58132 0x239406b80d10daa) (w 0x1d0c517805906ca 0xe7c0ff877b118e 0x1c34e86bf0ad2 0x16f4034800a80b3)))) (q (q (q (w 0x2bc42278bf481af 0x1aec4f286c508e6 0x1afc2b2839f00b2 0x9a444441ff8d92) (w 0x1af426e894d0192 0x1afc19188411086 0x143c26680590a52 0x57435d405983fe)) (q (w 0x16602c81ff0a1e 0x2cba0ffcb130bf5 0xc437246d58526 0x1e04077822f159e) (w 0x20dc02e81411502 0xbc01980ee8dcb 0xb2e16589f8805f 0x24ca061c9ed0185))) (q (q (w 0x1e3c0ca4781852a 0x2226145824c9087 0x101c435881b1409 0x27e60a989d6929b) (w 0x18263db86091681 0x2cd20f4c31503d1 0x2b644a1431583be 0x2acc2de47b782ce)) (q (w 0x2ec0a9824c9493 0x54e0aa82488177 0x3ec07f80691309 0x294e03981009497) (w 0xc060d283010341 0x3f21b9c373146d 0x1fa252fc2b30ffa 0x298e0f98ae703be))))))))) (q (q (q (q (q (q (q (q (w 0x23d2540c0130ef9 0xe6e27c839b1652 0x1df43a582910cad 0x105c1c984148caf) (w 0x26d43eb8530882f 0x13ec104857a8a63 0x25ca541c0830413 0x14e445e4a9986f6)) (q (w 0x48229cc03d04ca 0x1d92090c28f089a 0x2d4c5ad42b5856a 0x21642c687690ef6) (w 0x12ea226c5690956 0x23f20a2c503028a 0x53c0d2476585f6 0xe60bc80390366))) (q (q (w 0x53e02d82031549 0x214c1a9838d0f95 0x12ac191877512b6 0xe601c819c8367) (w 0x4cc2ba877106dd 0x120c2524769885a 0x28b406b448388ba 0x10b40998a2904d2)) (q (w 0xfb43f5898a81af 0xdba252c73f0ab2 0x4cc432886707b6 0x128c22e83cc87b7) (w 0xe84336842b094e 0x1176039800a8743 0x6dc5aa406980d2 0x19b62af86c2894f)))) (q (q (q (w 0x1f2e3608771800e 0xff2432c4ad17d9 0x10f44a4486785e2 0xe422e81a4887b) (w 0x2dc0e082a10426 0x55413880ab09da 0x23f6096868c8543 0x1a5a4a4c1df14dd)) (q (w 0x13c437412b8256 0x2a043ce88a28d2f 0x115c2bc876e8f3b 0x49c3e2476f889e) (w 0x8ac4fb84488f8b 0x21be5fc80ec8893 0x17024c5c3eb0149 0x16f2514cb1312e6))) (q (q (w 0x4a403f826b10d2 0x2a9c45c44318862 0x1eb22decb13047e 0x219c2654869801e) (w 0x4a45a444cb89ee 0x684020830090cf 0x58611181608083 0x5541518c230489)) (q (w 0x3b421a80f2945b 0xbb410881c2886b 0xa6430041c3825e 0x8463a5877d1626) (w 0xa163ce83bf0509 0x941c181cd0499 0x13940aa84c5098e 0x1b403b800a85db))))) (q (q (q (q (w 0x84c0bd81a280ef 0xc94022417b89d2 0x17d40028802808b 0x2e34546897a800b) (w 0x52c11b89088347 0x1d2c58985ed0376 0x13a648785af0efa 0x1d74498839b0421)) (q (w 0xe0c0e6439b9482 0x24c64db86bc839b 0x23da54ec18b0ef9 0x15b456048f7894e) (w 0x18a42ff456d8522 0x2e62553cb5f1006 0x2aae58a883f0196 0x2e52559c9310d75))) (q (q (w 0x2c4c58a8aab114e 0x2ade4cf876c9557 0x2572567c74d0d79 0x2b5a2a6c4550a9a) (w 0x92a427cb01109e 0x1aea060c0c1111e 0xf445e488f8aca 0x221426487a895a3)) (q (w 0xe544e34207840e 0xe5602e83af06a6 0x26045b683791519 0x29ac40183bf134a) (w 0x8545528a39001a 0xde6102816710e6 0x3408e83c50045 0x85455283791472)))) (q (q (q (w 0x8e102816710e6 0x15ea10ac11b1825 0x17bc2a9848f09f6 0x28e412d805101da) (w 0x59c55289d3148e 0x23d21bcc0d31196 0x1ea612e825b0462 0xa242c083730829)) (q (w 0x13f42a8856b16da 0xdce10282970ff6 0x290420acac30329 0x2d7423e455184aa) (w 0x274e0288a2a88fb 0xcbc169805d1175 0x243c5128b5d08fa 0x8140b38165158a))) (q (q (w 0x8ec330863d055a 0x16ba23ec0d306e6 0x11f451c81951056 0x274c06983730476) (w 0xdcc4e98875040a 0xa5c568437381a6 0xf416f447d8b6a 0x27040ca45b5874a)) (q (w 0x165c49a48bb84ba 0x160249ac7030d62 0x209622a882515aa 0xff24e0c55d0d91) (w 0x185c4ae4a6b89a2 0x47c24d461788aa 0x8f21a5c34b00b6 0x6fc2bd4ac38456)))))) (q (q (q (q (q (w 0xeb45ee41bf8afe 0xb5c5da849b1742 0xe743288673104a 0x115449f86030b5a) (w 0x11540eb820303de 0x19ce2b186c283af 0xcea412cc310bfd 0x7bc508433b87c6)) (q (w 0x46c50a83e3925a 0x190423886de9423 0x8ec2ff85511196 0x26c41de828f0562) (w 0x47449682031072 0x258c43289a28407 0xa34544811b0456 0x2a2a8c74b0236))) (q (q (w 0x2a032c06500e2 0x1e62038c0690f8a 0x1ef414246df8232 0x1e8a3ccc8c90fc2) (w 0x1db23e2ca8513ee 0x229c414476d9676 0x6a40488b289073 0xa5408d88bc90cb)) (q (w 0x268e01e88e892c7 0x2eba562c9b70d75 0xd5c1064ad18846 0x1a7c4c24ad78ae6) (w 0x162450685348d3f 0x6ec3bf49858556 0x2eec40287c912ee 0x1dfe2af86cd08aa)))) (q (q (q (w 0x2d7c1fe89770ec9 0x1dfe3bf86be8ecb 0xa1236ac6d51669 0xa341438757013e) (w 0x1fbc01882b30ae2 0x1b0204fc22b138a 0x143c3cc42858efe 0x1642143c27b056e)) (q (w 0x12a2b8c58b0fe2 0x295c526404b877e 0x2eec3658569077e 0xe922c8c56d0fda) (w 0xda21d2c9c713ea 0x5041fb477f8bca 0x1464190885e87ef 0x164423f47c995fa))) (q (q (w 0x2e6401988288b23 0x272417e81ab154e 0xfdc5af8ba50ec2 0x1644294847f1232) (w 0x1afc493828508aa 0x8f444189728357 0x145c0f98a7085fb 0x16465898a0e87ef)) (q (w 0x24431a830914ed 0x1ebc4418679027e 0x8b459482911096 0x113c22b85690352) (w 0x19e630580dc8353 0x13120ecc1d9041d 0x1fc14147f189ca 0x201622a871e8507))))) (q (q (q (q (w 0x30ca425c4550d51 0x7dc29a485f8532 0x1bdc50c873683ef 0x25de22a87209107) (w 0x9044fac0130611 0xbee17d8bea941b 0x2122507c32108f5 0xf4210cc85d0432)) (q (w 0x166c1ed485d8b36 0x293c5fd43db884e 0x17fa52bc2b903ba 0x24253bc2910532) (w 0xff42bd83e905e6 0x1fac47d42f387f2 0xfe41fe857b0ab2 0x2b403443e99002))) (q (q (w 0xf3c19a867e815b 0xa4412943358852 0x58c30a819487fb 0x233c45688ea8c2b) (w 0x6140d2467f88de 0x2d643354185833a 0x23ee0918a069003 0x11dc3a188c7015d)) (q (w 0x34c115843e940f 0x259a56cc299087f 0x11944e849679576 0x309428887da93a3) (w 0x2c9a29ac5370a6a 0x86417447db885e 0x290443a42198b3a 0xe862cc83a095e3)))) (q (q (q (w 0x1d2a034c0df00d1 0x11bc23a8c0707fa 0x15a453f83bf11d6 0x232c2f740df90fa) (w 0x8ac06987f90276 0x1a8a1fec473145e 0xf7434645ef931a 0x23ae2398bce87bb)) (q (w 0x2bce38a80170e6d 0x2962587c0a70cd5 0x11c44b5448d891a 0xb7424a4b1588da) (w 0x2c6615c860085bb 0xcc425b8643103d 0x2b942b48457089e 0xcc63ec822b0ec2))) (q (q (w 0x1e643ce82871631 0x8ac12081bb0d96 0x20e2143c6c50d9a 0x12d453b881f966a) (w 0x287c0dd85690522 0x20e611582a90482 0x7545384b19850e 0xefc3cc88f714f6)) (q (w 0x17fa3cccb190e7a 0x20e4399481f903e 0x295a143c2870f32 0x19023ccc22b14f6) (w 0x180c22b844f150e 0x15a4148883109f2 0x1d2c143869c91ef 0xab42d2881e850f))))))) (q (q (q (q (q (q (w 0x1f6416d81b503aa 0x2cd23ecca8905c2 0x1fbc3d388dd0f7a 0x207a52bc11b0566) (w 0x295c39e85a5046a 0x2a243ec8293051a 0x2444399428d8236 0x1ef436a428d851a)) (q (w 0xacc04f87ef0f32 0x1acc35686b5077e 0x1b2a04fc287051a 0x2832143c6cd01be) (w 0x13e42bc8995058e 0x21f461a8123166e 0x18cc3a5886f0ad2 0x9ec30185e30bfe))) (q (q (w 0xa361158bf70a1e 0xa320dbc1b70f61 0x143c3a581b715d2 0x27c14387310e66) (w 0xa1e33f887c836f 0x1acc35680df0d69 0x37204fc09f036e 0x11cc0778353005e)) (q (w 0x8fc11785ab058a 0x17fc05785cb077e 0x11d42c540df94ba 0x206c61741b78a2a) (w 0x90a149c3bf01be 0xa4e1df82931032 0x16ae024802f06a5 0x1ecc54a8bef0665)))) (q (q (q (w 0xa4453b80af0c76 0x129c28b85150ad2 0x2ba33fc3bf0526 0x2c442b4878d185e) (w 0xefc14984a70cfe 0xcca149c09f0d96 0x303c23a863d06ee 0x1fd4446897b034e)) (q (w 0xa4c365811b077e 0x1241a941a78d9a 0x161c06f4293864e 0x37e1df850f1666) (w 0x37c58880af137d 0xefc28785871666 0xdec60740df8d96 0x143c3fa897b0a7a))) (q (q (w 0x1b3406f86cb0236 0x1a74362809f034e 0x1e74555874a813f 0x1b0206fc6bb013e) (w 0xfdc4a541a78356 0x9ba0d5c3bf136a 0x2bfc5b381ab08de 0x37c1278569136a)) (q (w 0xfdc02e83bf102e 0x284c36586cd013e 0x19aa04fc6c5013e 0x89a06fc83f0062) (w 0x1a720d5c1f31636 0x13e44fa409f813e 0x180c60383330f5e 0x11cc22a86330c76))))) (q (q (q (q (w 0x126c46888cf08de 0x15a41df8b8d12f6 0x157c1b180ec844f 0x2b643a5426f813e) (w 0x46c36186bb0667 0x27c2af858304de 0x9bc2b0809e84df 0x17fc47a8c20813f)) (q (w 0x9be115862913ee 0xd8e00180dd1699 0x241204fc09f0d89 0x2a0a1bbc31f075e) (w 0x2e0c4bf83ed0132 0x101426989a10e9e 0x1a721fbc32301a6 0x8dc29b409f813e))) (q (q (w 0x2a3431489f709f6 0x47c02284e9091e 0x8ac3ce839b0bc2 0x113c5bf4045877e) (w 0x129e18f8a42846f 0x183434d89130be1 0x190429a88b50c66 0x13a61a9800f0c8a)) (q (w 0x207a29ac5631615 0x169454484b51626 0x14d429ec5690132 0x1a5c09145a58d9a) (w 0x180c40f85e31502 0x12d44e48b130552 0x14d424586cd0ad2 0xa6440f45f18b4a)))) (q (q (q (w 0x2c1a306c74b0552 0x1b343b0844b0112 0x17c416782950b3e 0x22636185a5083e) (w 0xfac0a587a10ab5 0x14c45b822f08a6 0xe1407680f30092 0x14f436085690132)) (q (w 0x1bda1f5c09f0112 0x3cc029802d0aca 0xfac39d8721070a 0x2a9a1f5c09f0112) (w 0x30bc2d58b670796 0x2641e1884505f6 0x1dea20fcb130ad2 0x23fc28b8b891792))) (q (q (w 0x107c09185df03fe 0x1b042b480990e8e 0x27c24583eb0112 0xabc5c482ee883f) (w 0x2f0c31280a705aa 0x15a404c841f052a 0xbbe1f5809f0112 0x2c0409183af0efd)) (q (w 0xb4540869705f6 0x139428385650dee 0x1c843a383850e6e 0x122c1f582ef0e76) (w 0x2092016c09f0112 0x8ac3f580899626 0x6ac04c853505df 0x1b34016805d0ad2)))))) (q (q (q (q (q (w 0x81414a80de805b 0x3bc30185e30246 0x1b0a06fc05d1626 0x1804121402d805a) (w 0x15bc50742fb94ba 0x143c1598aad1682 0x135c26f84d8870b 0x8fc1698756875f)) (q (w 0xe141d785570a9e 0x2c342b886030cc2 0xd242a443858a1e 0xa5414680af0b0e) (w 0x26fc58980f315f6 0x52a1a4c5690132 0x17a42e3836386c6 0x48c12085df0bba))) (q (q (w 0x15241e18557064e 0xa34057858716a6 0x13e42b48099137e 0x2c4c1a4850f186a) (w 0x26415a8384851b 0x1b3414683490ad2 0xa36016809f0916 0x2c4c06f8117015d)) (q (w 0x15a404c81ab11d2 0x1b3402e89bf17e6 0xb404f848b051a 0x7d429683ae805b) (w 0x13f42ab85bd167a 0x19b401640df847e 0x17d44048802805b 0xd0c02c86cc822f)))) (q (q (q (w 0x30342a480ae80b3 0xb2146cb13137e 0xd264e0805980b2 0x1aea1c2c5610d1d) (w 0x122c016834907ee 0x4d411182cb013e 0xfdc02c8599070a 0xc8c422809f0916)) (q (w 0x2a1209ac02d0692 0x13ec5a1855712fe 0x1c2e086e1047e 0x122c35e82950646) (w 0xd24016809f026a 0x18a46028886826b 0x2d0c04c852b0a5e 0x129451b856b16f2))) (q (q (w 0x202c1bb8905076e 0xd241918a27026a 0x122c01680590b06 0xbba016c6cb013e) (w 0x1e4c3c640599232 0x1e3204fc0af0e86 0x303442c87a30a92 0xc8c1cb8b21081a)) (q (w 0xb434e41359626 0x2c4c2078188805b 0x24641cf8ac30efa 0x1c6414287168313) (w 0xb2e23f86c28447 0x1c9a1a4c9030dd9 0x151a1c2c73b0abe 0x114c41b805d124a))))) (q (q (q (q (w 0xd9c3a4439f8282 0x18321dbc6430c8e 0x19242ad83b70006 0x1d2c1488a77035a) (w 0x272411581ff0cfa 0xcc20ffc569096a 0x1832198c0cb1072 0xcc45a6875d056e)) (q (w 0xcc41fa81fe8663 0x7fe2b484b507ea 0x1df422a82a90ec9 0x27241a181ff0446) (w 0x7fe01685290d8a 0x88e14c850315c9 0x7fe4a881ff0d75 0x1aec02e849f00b1))) (q (q (w 0xbfc0ca405983fe 0x6a2198c56911fe 0x6e404f86290ada 0xede02e8331093e) (w 0x127c1e1cb13013d 0xfae294805d0662 0x14a412783b70d89 0x1660ff8059005a)) (q (w 0xaa41758b350c41 0xf420ffc2a51626 0x122c35e859b097a 0x166c11281fe854b) (w 0x1af42b484b51392 0xb402c8911054e 0xbc1a840598d76 0x8bc25b82c504ee)))) (q (q (q (w 0x8fc12185ff12e6 0x25c41bd80a7181a 0x7fe14a87610ad2 0xf0a02cc95100b1) (w 0xcc424f852905de 0x9de02c805d005a 0xb541cf42a9958a 0xdec1578973152e)) (q (w 0xa544b88bc30ec2 0xcc4154824f04ee 0x14a402c805d093e 0x1aea02cc569005a) (w 0xaa602c82779152 0xaa2177c5650e05 0x2a6c1f542a99716 0x16601680590552))) (q (q (w 0x1b12154cb1303fd 0xabc0ff439f8372 0xb402c85291786 0x1c1c2af86fc80b3) (w 0x1c8c2af873283ff 0x1b342b08276876f 0xf0e58988b884ef 0x16436643d183aa)) (q (w 0x1b2202cc6c90aba 0xfc422643eb85ce 0x844255895b0ab6 0x27242b48b4d0bee) (w 0x1fb21f8c22b17ee 0xd541da849312e6 0x229c0758a81143e 0x2fdc2ff886f07e2)))))))) (q (q (q (q (q (q (q (w 0xfde55889c90456 0x1fb43bd84cf0879 0xee43208973164a 0x287c1a883550642) (w 0x229c07581231502 0x17fc1f885e310de 0x8ac5fb8b130c06 0xee61fb83559392)) (q (w 0xed4280829306c5 0x1d0c57688cf0fda 0x2bc2d885eb0f1a 0x303458986030bfe) (w 0xb1433c80ee8527 0x12fc30185ff0b62 0xd8e22982410aae 0xa2c17282670d75))) (q (q (w 0x1e342ab82ab047e 0xd8c149851b097e 0xee4112856911c6 0x2c4c36f802d0a52) (w 0xa4e3628059181a 0xd56245852906a9 0x2c9427b861f1219 0x198428c847b0872)) (q (w 0x2bc301878d0e86 0x1fca1b1c48b0ad2 0x2d4c2ab823f097a 0xd8c28d878d0556) (w 0x3034589859b0916 0xb41498355044a 0x1464411429380b2 0x180c3c687430cc2)))) (q (q (q (w 0xa4c35e4355815e 0xb429482a90596 0x1245e542938596 0x179c2f685a30c6a) (w 0x21ec01889488093 0x155c2ac838109b6 0xc6191814b0482 0x1d2c5a681bb0bed)) (q (w 0x2c4c51380d30efa 0xe044a484da8553 0x90c12082990aae 0x402983510026) (w 0x27a2029cb130646 0xc41a8c2991816 0xaa40d980530092 0x289c00383231626))) (q (q (w 0xb414981350a52 0x13543c6403180b2 0x217c48e80af032a 0x17430a8bf31626) (w 0x126474811b0dbe 0x14e09c8bb115b9 0x12448284911295 0x2fcc02988e90236)) (q (w 0x182a024c05d0c2a 0xa4e335823f0aae 0x11ec1b289731649 0x163c2c686610a32) (w 0xa442b48603015e 0x1b940248293052a 0x1740778bf30c2a 0xb429482cb00a6))))) (q (q (q (q (w 0x23ea024c03100b2 0x2c4c4b985e503e2 0x2b544af867b15ba 0xdc4003852916f2) (w 0x28dc5a186e100a6 0x23a402984910dca 0x202c1b884a513b2 0x4d41918905071a)) (q (w 0xb402c80310092 0x6ec3be402d8d3a 0x296c60a40318e96 0x12ac0a240498ad2) (w 0xe5c082838880a7 0x1665908323081a 0x20d411f848d134d 0xd3209ac0070646))) (q (q (w 0x6ee1da8457174e 0x24e2b480930fbd 0x3d614a800701e9 0x15a447f82ff0fd1) (w 0x6a60d486288527 0x17ec30e85df1781 0x28240d489d5041e 0xaa60038bd308e6)) (q (w 0x1c5e981a90c05 0x16c30a87a285ff 0xd8e20688a110ca 0xd8c0a087af0899) (w 0xe5c206864105fe 0xbfe19180071642 0x25cc5218b7917bd 0xe7431b8323000e)))) (q (q (q (w 0xd341a5835286c7 0x178c1b183b508ae 0x22821a5c3230c06 0x14c24f809300b6) (w 0x2c841cb840d05fe 0xb62029c323000e 0x4ea16cc1ef0a92 0x22b429b42ff81ba)) (q (w 0xd9658280ec86c7 0x3720fbc3c503ed 0xd9403140dd8006 0x234424885bb01e6) (w 0x1cdc2af87248703 0xe00182fe8713 0xbfe394855f0e79 0x34c4148a9d1455))) (q (q (w 0x46c5178576876b 0x9cc0fd43b988e6 0x1064051830683f7 0x179c2f685a30c6a) (w 0xfec44841fb83f6 0x14641964273805e 0x180c31e83af13ce 0x9ce13985fb0be6)) (q (w 0x3cc413802b03f5 0x2d1c2c541fb81da 0x1b220b1c51b02c6 0x147c3f643078ce6) (w 0x1e343a187b30c56 0x3b42e580dc875f 0x1244468838106ca 0x30bc59b877b03ee)))))) (q (q (q (q (q (w 0x15a41d780af0a2e 0x1d0a06ecc0d1626 0x22a42398bd30b22 0x1c520fbc1b9060e) (w 0xb2a1c0c70b0abe 0x7de0fb827703ee 0x2221e2c7cb0e41 0x12ac50f896500c6)) (q (w 0xfc64e4822b17ee 0xfc436380170d81 0xa1c08c86cb0836 0xe7430185b710de) (w 0x8ac5fb85ad0bfe 0xb2c35f8ab11392 0xfc627789aa850f 0x9ca06ec28701b9))) (q (q (w 0x5c36384ab097e 0x303458980dd0d96 0x7dc35f8569050e 0x185c6014273805a) (w 0x2a4c22a895d0a7e 0xb460680dd0d82 0x7dc139856915fa 0x6e41e140dd8596)) (q (w 0x2854256855103aa 0x37414a811b13ba 0xff42c840dd83ee 0x11cc0dc874317c2) (w 0x1d52139c56917a6 0x4ec15f826f091e 0x34c414816d0456 0x74c313426f84e6)))) (q (q (q (w 0x144c20884d9092e 0xa642ab839d13ce 0x262400682430482 0x3b407983650bf2) (w 0x26b20e9cb13156a 0x28bc081428788ae 0x11b41f6856b0886 0xafc1298362857f)) (q (w 0x1764303820b050e 0x82e1ce86030b5a 0x1dbc5278a79047d 0xd8e2898b130926) (w 0x1aec13381610d19 0x9cc08c86bd0582 0x82c1b188350516 0x74c0ac8b130232))) (q (q (w 0x74e0fb80dd04de 0x74c14c84fd13d1 0x11c41c6849883a7 0x10442ab89e68417) (w 0xf2400684990482 0x17e421a89890c9a 0x115c22782870c22 0x82c07680d101e6)) (q (w 0x288c5d4824084cf 0xda2026c04d001a 0x1344c48a6d077a 0x126c236841115be) (w 0x9cc1058267092e 0x33406880f31626 0x5c363404d81da 0x99e36580f38d7e))))) (q (q (q (q (w 0x27c2026c26f0099 0xa1c2d98267028e 0x135c28e85fa84cf 0x1d0416185550be6) (w 0x2abc51782670652 0x1c13983c5091e 0xd440268b1304de 0x9be0a3886884cf)) (q (w 0x18c11785b90149 0x102c077826f14da 0x18e195846d0822 0xf2415f85d50c9d) (w 0x18c24a8947122a 0xd44589827315be 0x18c4b48be880c7 0xf1413380f30956))) (q (q (w 0x464365800704e6 0x2d3a026c351009a 0x74c0264063850e 0x1360fb80dd005a) (w 0x2854256855107a1 0x13414a811b13ba 0x1360fb80dd04e6 0x1b0a06ec2a50e11)) (q (w 0x2d9c19640f381c6 0x4ec31e825509ba 0x2fdc10880cf0002 0xc0a541d38456) (w 0x18fc12085e90ba2 0x2d4c19685570c72 0xa342c88b67005e 0x13e44df835103a6)))) (q (q (q (w 0xe165850f186a 0xbe36280e301b9 0x1af4112859b05d5 0x236408a82ab0d8a) (w 0xa2c228845910de 0x2fdc3a584490bfe 0xbc58983510456 0x37600186cb0d86)) (q (w 0x26742cd85670dcd 0x7ec08a86c50d7e 0x1dec0ed846b10a2 0x3741aa851b0f1a) (w 0x1b0c1a88b13005e 0xc1c16580030d96 0x1b22001c04d005a 0x1bba017c8a9111e))) (q (q (w 0x1b3206ec7330ac2 0x52e35e84bd0742 0x74e35e850b0d75 0xbc00141db8d8a) (w 0xadc09d8966805f 0x34c2698a7f1392 0x7de2b4822b080a 0x10442ab813b02e1)) (q (w 0x17ac1ce828d16a6 0x13e432283691626 0x21f404c8c35166e 0x15a44df8a3f0a1e) (w 0x7dc0ed81f7072e 0x52c5c787148277 0xccc00383c50d8a 0xb4001802f0276))))))) (q (q (q (q (q (q (w 0x4bc1d04003809a 0x4ee28586f7005f 0x239420980d1065d 0x3461b3847707da) (w 0x34422d82c905f5 0x26427d863d0cba 0x1d844778ae501b2 0x36614a8569014e)) (q (w 0x13e409b83f10d8d 0xa542e0824309ee 0x36435f8007078a 0x17041f380de81b3) (w 0x26dc06c8841052a 0x197c068845a81b3 0xf9c1a8839d0c7e 0x2b941bd80a7000e))) (q (q (w 0xc13b82950ec2 0x19a2068c02d009a 0x51c3d18477155e 0xf9c1a8824312e6) (w 0x2b941bd8397056a 0x37e06c82950ec2 0x1b344e887630f0d 0x1b2c0f0842b08ca)) (q (w 0x86c2358108828f 0xce40cf841306de 0xc2c1b0817d063a 0x13c41ef80770016) (w 0x10ac05a86cb0162 0x4dc35f81470d76 0x8fc121844b0ab2 0x1c1e289b70dc2)))) (q (q (q (w 0x34406f86c5052a 0xb4001804d01b2 0x2c607986be80ef 0xbea01bc0370d85) (w 0x1ed412184b7014e 0xa5416483510b82 0xc01680770162 0x1dc165804d0d8a)) (q (w 0x1363e586cc8007 0xde01680370d7d 0x28a41e582051711 0xf9c12180a70282) (w 0xa54370845906a2 0xb40e940778d82 0x2cdc5c28bc88163 0x15a4287887d06aa))) (q (q (w 0x2c46088b1306a2 0x1b0403b86c30916 0x2bd201bc003006e 0x1de3be80890316) (w 0xd4401b8ba5096a 0x1da01bc0030ad2 0x1de1a88ba51232 0x114c4de85a914ed)) (q (w 0x1b1c0a082931266 0x1b2c00b86c50d12 0x2802044cb13073e 0xcb411780a3051a) (w 0x124431d880301da 0x1dec59b846f11a2 0x145c6178051008e 0xd441d780af0662))))) (q (q (q (q (w 0x15a40db8b731626 0xe7c04486c5008f 0x226453188f68113 0x222051c5690132) (w 0x1ecc338408980ee 0x2bc57e87e30c1e 0xa4c11187af013e 0xfa2057c5690282)) (q (w 0x2bc360845506a2 0x1b140dc80470372 0xdc01680030112 0xb435f800300ee) (w 0x281c280844c806f 0x88c31687af013e 0x11e0a087810526 0x1c02044c295161d))) (q (q (w 0x1b2c00b86f10a16 0x2c61a88a28813f 0x1d844b880a706f6 0x15a4023809f052a) (w 0x16bc0288116808f 0x17fc4df864b1576 0x2c4c2c88603073a 0x15a404c8b590112)) (q (w 0x15c59b8aa8813f 0x6ac28b8c2f08f2 0x224503809f118e 0x15a404c8b591626) (w 0xed4245804716e6 0x11e44c38b68808f 0x1afc023860480af 0x11e0168003006e)))) (q (q (q (w 0xee403b85911529 0xdc02386c517a6 0x11e16580378006 0x1de11e85530131) (w 0xf1421f813b0d79 0x1e044998299000e 0x1b1c00b86ca8113 0x1afc00383c50112)) (q (w 0xb40018037008e 0x26623289908113 0xc5b9809f8d8e 0xdc0238007078a) (w 0x22601686bf0112 0x29e14a8a110e59 0x1cc43fb811b07c5 0xb3c3c080a7002e))) (q (q (w 0x29e04480470006 0x1a2434640b58d7a 0x165c160836d0d8a 0xa2c14c843f016a) (w 0xdc00186cd1266 0x29c3658089008e 0x29e36580170d8e 0x1afa05ac7cb17f9)) (q (w 0x11c05a802d014e 0x258c06e40a7806e 0x29c01b8089136e 0xd8c40040d18006) (w 0x1b246098077106a 0x1b1c12181371022 0x2d40538b730d8a 0xc02380370112)))))) (q (q (q (q (q (w 0x15ec15f825281b3 0xe740d682870bae 0x1dc2a9855711e6 0x2e540ca40dd82b2) (w 0x3bc0668803114a 0x22b45b140df96b2 0xfbc05240ed86d2 0x3b42ed85b3020e)) (q (w 0x37c0c780eb1196 0x56406e87eb0482 0x65c08b8b94814b 0x14407588b281bb) (w 0x114c120855901ba 0x204436440dd96b2 0x2d6405280dd026e 0xa443638c1300ee))) (q (q (w 0x1b1406c8077087e 0x29c0168b7301a2 0x11c01b8089016a 0x1a7401686bf0006) (w 0x47c1d98bf08007 0x125c24a877b0dae 0x16b42ee8603119e 0x260c4948676805b)) (q (w 0xd640014037908e 0x226099885c808f 0x292c07080e500e1 0x10a414140718f36) (w 0x2d9c1c7834c814b 0x1c60388002814f 0x1aec00180d70d79 0x34603f87da816b)))) (q (q (q (w 0x1b1206cc0b90005 0x26dc44740dd808e 0x3ec05680fe81bf 0x37436040ad8006) (w 0x1b0a06ec307000e 0x108c03840eb924e 0xe6c0d140ed8d86 0xc07483bf008a)) (q (w 0x11606e879d01ba 0x1f6a079c0df0d79 0x86437b40ff824e 0xd3c5b382868213) (w 0x47c1e0804f15de 0xe7400180e913aa 0x27245e986030bc6 0x13e540847312a6))) (q (q (w 0x13c3bb81870df1 0x1e5400289df0192 0x27243a58a77166a 0xfd400180d917a6) (w 0x254c11588af049e 0x1672002c0dd08e6 0xa2c17282e9044a 0x1d0c3a581270556)) (q (w 0x1e6c23985830916 0x37c002804f8006 0x223c26680dd05ce 0x1c60938070800b) (w 0x1409380ed0005 0x158c575800301e6 0x3664db8702800b 0x1de453d854903c9))))) (q (q (w 0x37e115816d03ba 0x1c4402282cd0e71 0xb3c00280030e76 0x1e7416686ca808b) (w 0x8ac00184331482 0x1d2c3668a77059e 0x11419180df0062 0x70a022c9310d7e)) (w 0x2b4064875d0556 0xc3cd8133085a 0x24c402286c502fe 0x22c6c3049e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1245237),(2,15502581800),(3,712789),(10,8412152194057900466201),(11,132506520821961),(12,65289853477489516387418164),(13,972894627769163909),(14,66498447197157976790220944),(15,5704917069),(16,116561655931021),(17,279805582297411218033504231448),(18,8560320691077555454101),(22,1416249782725830790967569245306764332907053080),(23,1148541614333436097),(24,3691421741),(27,4381532826993217757468535107788841),(28,574460400068223070638363279400),(29,574473397201542205999301558324),(30,100609676443681),(31,999917878961823879),(32,574473698805677192465142054952),(34,64685390563147259513839656),(35,15101239349),(36,172882053798812941124602058176411208106028),(37,38387564200849227488174121),(38,1736830),(39,58335356706297576207851560),(41,38387527307355582510833705),(43,69826572378191),(44,4685936913317500477484),(47,255041945181172799619350069264),(48,653661659850430338636724617220),(49,15052980061144839979040),(50,80274080735272),(51,72846340893919642727358599),(52,824242854582886440),(54,110510113611816),(55,65289632116567778698338437),(56,7969961819875551125544),(57,84121834528808),(58,7969898751338826875013),(59,62125964107817),(60,84122371432488),(62,4021678473083544305710),(63,110511187370024),(64,247720521641435143),(65,237713202851774116047855476780),(66,4685909895569301995545),(68,8892344071655957995673),(69,5476443726140886613743508215889926),(72,33853944789827131569438764),(73,4685909891719534911533),(75,7637744768020833730696),(76,125909182619849),(77,1153027619828457617),(79,123709353959524),(81,4685981957011966173225),(82,7933005276386017091624),(83,69824290562116),(85,828752501658509364),(86,65289853400915678136279080),(87,314470623628114986682450092073),(88,4132521074259480977454),(89,8449577176790337634356),(90,8301994135077924544552),(91,10268876852),(93,6936804518167793008680),(94,55529901105197),(95,8301994212603360124980),(96,990895282853027892),(97,972894631326457989),(98,14295408692),(99,990909029164294196),(103,1819524072674353205),(104,7859218300091178885160),(107,8301994206005082398760),(108,1035933474257035317),(110,6845890613),(113,123709488177236),(115,38386936975519726260879436),(117,704566),(122,38387195234437058347409461),(123,132506520821832),(126,4685977453959947206716),(127,7859218305040591822984),(130,38387490413867435091746860),(132,42207857199131430573048912532310769704),(133,70126220505428727356121113),(135,4685936913316292403225),(144,237704134838071717271615766544),(149,1008912430208385040),(154,255045874817338907612162785333),(162,55531914305581),(163,8301994210400779878512),(166,572024230469533743),(167,3800358077694784905233),(168,572019281996030039),(169,1031425479670136872),(170,125905154768936),(171,69218825511269061469970484),(172,508963389251969103),(173,1026915284114505769),(174,572019282465710135),(176,7121298999747529547816),(177,572013783833501737),(180,463926292795170823),(181,158475065629483205501621837831),(183,495452588758982663),(185,954863183070994486),(186,88859811120687052333850660),(187,100617059360808),(188,96218475716648),(189,8892371076208741384232),(192,127004801294376),(193,819750800901324841),(194,574473698252265859756737200168),(196,2576145824943459151767802097344553),(204,572017632325853206),(205,418877101442629640),(206,8560118009300832780328),(207,8560081975006121230376),(208,8560118003803140194344),(210,8560118009300698333224),(211,968390481539768373),(212,314470623480482492245755732009),(214,220455974060076),(215,596759038582136548216446255279),(217,311994743623349229471658328089),(219,572024230469443663),(221,436891499952128060),(222,103364025548837),(223,8188035117),(224,828757999954894900),(227,101166680801332),(229,1080991469287342276),(230,131957301747901),(231,16108069005),(235,33853612734920256263692329),(236,33854018585804027250221100),(244,8449577176787116400692),(255,105561572687936),(257,3579060199205053472785),(259,5608319145300522631185),(260,549501282114150470),(261,463924093772226592),(262,314473646348316744244521140240),(263,33854018585804027250196524),(265,132503030849576),(266,4169401057655331823641),(267,72846082535912671599255712),(270,9445818460806795624557),(271,9445818439364641030196),(273,69825766793261),(274,132504104607784),(275,21103786597939839464469941369887359008),(282,508942495712141344),(283,508960090314432585),(284,846777894210412596),(285,1819489987813892140),(286,29140413947945),(290,103366442385460),(291,103366442254388),(292,101166076821556),(293,103365100077108),(294,846777896022474804),(296,508963389318815791),(297,4169455102501000265774),(303,55617339782617703767531593),(304,106115288719412),(305,101717106917416),(306,101717107744820),(309,101717107744808),(310,414377900197355526),(312,101715093651496),(314,1416249785051858071799064684793700401908359192),(316,864792845495762985),(317,69826370822199),(319,33539064520726),(320,572024229395554366),(322,7933054824773782511656),(323,224306882388046),(324,62129655373872),(334,463909248687333417),(335,328798508603850769),(336,1085493414545752104),(337,106115287646248),(339,15100813376),(340,172882053656823694498536790402594544885784),(346,69825901109295),(349,38387527302857481381142553),(350,1085497268072390820),(353,88859848194340626935234600),(354,1787969185918369801),(355,34155954861285006193008665),(357,1032278),(358,1148550409083887656),(364,3800344566896238387241),(366,55829847693030856421724327859720822817),(369,454889953395154949),(374,594281042772628935629907329064),(375,105565398024256),(377,302091223198345189334385762348),(379,67074571878445),(382,2271899769509355743586738420170793),(383,131949851967574),(384,574473698252265853157117050920),(385,4685909891720541642777),(390,8449622213886123122823),(393,8449622214436684669076),(394,33551454891329966674599942),(395,633902377325933420680554405929),(396,8597155632979574562964),(410,8892299031260832145448),(413,72846340961481333920702609),(415,8892371098750474723463),(416,569519521424225367047592394886),(418,3468379744110390091845),(419,633893310382394411646989115425),(420,100064014549046),(421,1248981944070203879039581850243891589533736984),(427,572010484225024017),(428,15101239449),(430,15089729411561979904017),(437,139653010940109),(438,9445818439365111021713),(441,311995045596486653606399123481),(443,4169356017261548478489),(444,279805582297411212535476330521),(446,8560262140434176327816),(447,1080991469287383236),(448,109959619199048),(450,126452293746774),(452,125352782102614),(456,572010484829167648),(458,4169319985165457760281),(459,69825901289551),(462,224854020571180),(466,2555863408689903699620115358515241),(467,8855504629451168415892),(468,72846562295392469364818062),(469,53332421345312),(471,4685981954810594148396),(472,508960090381541455),(475,123153758814294),(478,53331481591825),(482,14228111444),(485,3431477246563149266988),(486,123709689569481),(490,123709689569425),(491,70125113957525222973448232),(492,29319845731931171823517728),(493,1085491219684401305),(494,9445881507354093748240),(496,7121271971551084273725),(498,8855446084306689687696),(499,4362559541),(501,1032294),(504,8707894644217054789672),(505,120960574849076),(511,571986292754423846),(512,67077122334797),(515,7969952787934600798268),(518,69824156344390),(522,26391030841349),(523,47834259382294),(536,1013420429359128616),(537,38083524775852071021019158),(541,6376087612),(546,1144037465621504206),(550,38387195256956705952972844),(558,689131016531525672),(560,314473645795076574162090172470),(561,7933005276386017091636),(564,2576168106353267232478300077391904),(574,824220858578214953),(575,1761406),(576,2555863417153749640113457493278761),(577,77380661308244186030014624),(578,38386900045993434497392686),(595,802215371812528599043928588361),(601,59380406452284),(606,12953329760),(608,495452590638293065),(612,1031386441974095889),(613,8560320664683168890965),(616,37936372719621),(626,128108608659496),(628,153824745484334778713953667798286746558517),(630,132506789388328),(631,128108474212392),(632,132506789158952),(633,1080992019110461481),(634,1080992019110232105),(639,21103786568223535939442643953273323524),(642,21103462054624055964331078158848983064),(645,1013416031312281672),(664,2555863417153749595076360365522985),(668,55314001460008781609336873),(669,7933005263191407755399),(676,56629546967087),(678,125905088028757),(697,69823350923296),(698,77380144799408472895103136),(713,21103766332862303684425424588553699372),(721,213856219611140),(723,216055242866692),(726,213858904293420),(727,222652312633348),(729,224851335888900),(730,6752017273473877803049),(735,3350793),(737,77380660758732454125559833),(738,3318031),(742,4685932415214894374937),(743,508929300431577105),(744,3350807),(745,10805780496),(748,3318043),(759,7859132685512864088088),(762,3252519),(764,3350823),(765,216057927548972),(766,14646976032994075500562),(767,217707194990636),(769,222105241501740),(770,1736791),(772,65289927034751441219412030),(773,56631425687559),(775,59380540940324),(777,216060075294796),(778,572013780679335944),(780,959372835851370548),(783,132506252427473),(785,436889300727111688),(789,4685981962510329921594),(790,59380406329385),(791,2988701341749629755430),(792,51132995616845),(794,3318085),(797,3252551),(800,222657145061452),(802,217709342736460),(804,218259904036963),(808,3318097),(810,314455812589526081664652034054),(811,3209981195945112838162),(812,436891499952111624),(817,38084963779533401053650969),(818,88255274414892394825711620),(819,1148541615004664012),(821,2213848004917117394950),(822,2089046),(823,436889300593090577),(825,1892438),(826,250093509938992619872183500836),(827,495452588557656105),(834,123705863905296),(835,3579060193706555678737),(844,1085494517682479270),(847,5645374773482840768585),(848,222855504012178968679329153063),(859,1044961020785098792),(860,120960776314932),(871,833250047327371304),(872,382846105198592005),(873,3542202753600629358668),(876,100061396803607),(877,35738289135648),(878,972894627768803380),(879,53331213099025),(881,391835709717291015),(927,463922444504809545),(929,8523595838),(930,27203708975713964955967520),(931,62128111853641),(933,4026982453),(934,12953264180),(935,463922444504735766),(936,8560320682271260876838),(937,38387564164811084083363872),(938,47832447057945),(940,572017630178107414),(941,51682885394454),(943,508960089106128937),(944,8523579452),(947,9371617095063800545304),(948,633902378027459203914215727257),(949,1013430326977044532),(950,59544245623418510056718409),(952,2089045),(953,977365238222061640),(954,31133455808768451700531209),(955,8006751703236677795904),(957,8523726942),(960,55529699713065),(961,833201118925619224),(962,65289410679070554162667671),(964,4169450601101000327247),(965,571992889958408224),(966,8523726910),(967,7969714099905612644361),(968,8006706667240404090934),(969,33854018585813373099032620),(970,10805780544),(971,25993934493259411985842180),(973,106115288473640),(975,70125556787483129102409863),(977,3320765255823988736044),(978,15089679859869974413318),(979,571992890495336480),(980,38083524748825525051768854),(981,314470926228392185669124931588),(982,56631627382820),(983,3959857188),(985,69825498669118),(987,534855081420025466296696496169),(988,118207768879236),(989,100615582834820),(991,972894631259349145),(992,65289410570967669760229521),(993,571992890495352870),(994,1947334176547951975436590399242286),(995,3394583760066339667993),(996,572013784035090505),(997,2089172),(998,33854018585810625662386222),(999,314473646348514927369418973228),(1000,4685909891719199383577),(1001,900803498021822473),(1002,2069028632356399463574783756935207),(1003,38085258954455229361668140),(1006,7951016559375078141905445860212782),(1007,572010484829143110),(1008,34088551882790),(1009,463926291520200745),(1010,6778691661),(1011,103366442246196),(1014,8523710556),(1016,1062976521021718568),(1017,9445602264932790042685),(1018,4169401060404647960601),(1020,4685909891719534927897),(1021,67077793128493),(1022,572019279445590071),(1023,454914145604223049),(1025,218254266122244),(1026,1080980466318450781),(1027,1080989268317151304),(1030,55531042086985),(1031,10133700633),(1032,1040457422299799716),(1033,8187912261),(1034,52232909922372),(1035,4169401049959085973529),(1036,62127776047141),(1038,508960089106333764),(1040,2576135918400793430707230954848280),(1045,47832446869511),(1046,8560320691623687143476),(1047,391851654649405462),(1048,69826572492892),(1049,454892702174330888),(1053,127558718095469),(1054,508929300297359377),(1055,328789163828887577),(1056,572019281995948097),(1057,534838459649448171789720297510),(1059,4685981958111276490793),(1060,106115691372716),(1061,954846690396577816),(1062,3800358072196287201305),(1063,125905087979605),(1065,454903699236659205),(1066,869295340913229876),(1067,9445746381770670342318),(1068,38387490413869084560539692),(1069,508960090515800137),(1071,3557138473),(1072,279807697290302658488111005712),(1073,77380661380305078804144288),(1075,8302007711854148780084),(1077,67077793423420),(1078,62129185521700),(1080,463926292795432998),(1081,56630687752199),(1082,2287643987311497232388),(1083,68916889244802979571433524),(1084,463922444504735782),(1085,463918595878494230),(1086,69826572509278),(1087,110511187370000),(1088,27203708975713413387976720),(1089,9371972910223506972713),(1090,508966136420106257),(1091,495452589698654246),(1092,828752501322260532),(1093,38387527302854182846308396),(1097,8117526740522062389318),(1098,8855337954475728314409),(1099,8855337958878606925848),(1101,27203930345656096844718084),(1102,85233956170207278378991634),(1103,2576135916889377861236767328682028),(1105,508960089106317320),(1107,1787959290313760772),(1109,4685981958111746252841),(1112,283757015711555592),(1114,30226466282644251840389124),(1116,4648863265240792809516),(1117,4381396661448205249019374645616678),(1118,508942496047636512),(1119,8412688192242478907524),(1120,59929558425677),(1121,2662693),(1122,7084238830028674629696),(1124,34088551653395),(1125,53332421566486),(1126,3800421132488084480022),(1128,1783495277937418316),(1129,122604070322238),(1130,117107988676660),(1131,463924642386993193),(1132,4685905389770248912958),(1133,53881573171255),(1134,69822679752751),(1135,4685756755037546512428),(1136,391843407506776071),(1137,12953329680),(1138,69825095983126),(1139,463924644199129120),(1140,40134926139417),(1141,38387195238940656766492694),(1142,62129185767492),(1143,69826572492860),(1144,2361457992901419450412),(1148,14905216937577322717223),(1150,15100813328),(1152,117110337814580),(1155,21103969164386584899639153138088656940),(1156,62129185620016),(1157,141303418986622),(1159,51682885427219),(1162,33853243727977340482420752),(1163,6107603004),(1164,571987392802971689),(1165,2474731300440585523099456342704172),(1167,2576143337577404545406726624821264),(1168,7248552027),(1169,1085497268072390852),(1170,22542136057861),(1171,1761334),(1172,972895723387936791),(1173,4685936903971114770473),(1174,35737148137504),(1175,574473094970082794893887996036),(1176,12885352501),(1177,55529364168745),(1178,77077913367004664346181656),(1179,247725470450524196),(1180,59380540940356),(1181,224854490456110),(1182,55531578957860),(1183,6174548027),(1184,463901001410486308),(1185,549710667369639997507639894057),(1186,69825297129531),(1187,6778658893),(1190,7969952790683379867708),(1191,572024229395554336),(1193,69825297080375),(1194,14631403599),(1195,463926291318824992),(1196,463924644064911433),(1197,55531914502217),(1200,8214690355568160367837084209479712),(1202,463924641380319239),(1205,2555860939762476901350322098241609),(1206,125908376821832),(1207,55531511914501),(1208,67077457584181),(1209,33853944789819433645621292),(1210,66498779058382574019223622),(1211,1144030862041161821),(1212,454896551404675113),(1213,508960090515644448),(1214,508966138030718993),(1216,463918595744276548),(1217,463901001746030614),(1218,3914970574576034927200992120930367),(1221,382833457862197267),(1222,7859132714651801419830),(1223,38387527302859678928003094),(1225,123709488275508),(1226,508946894630887441),(1227,53332421566496),(1228,50581897322528),(1229,125348016988201),(1231,6376087637),(1233,6751837129488111837209),(1234,3800452665382795665449),(1236,4685905391419516428350),(1239,4685909894469454929945),(1240,436884902143926289),(1241,69825297129527),(1242,62127776047145),(1244,2555863415036764275117115752939561),(1245,572010484829003831),(1246,277329096538314923719679672328),(1247,69826572509246),(1248,2089062),(1249,571992890830938160),(1250,571992890495352854),(1251,508967236401635369),(1252,69822679785517),(1253,70126220906302428560302216),(1254,463922444773285961),(1255,495452590168531017),(1257,391843406902665221),(1259,959367336950964276),(1260,3800421132487614603289),(1261,2555863417153712634025971930202153),(1264,123155503390753),(1265,1153061699789250623),(1266,15100747863),(1269,959370087005102132),(1270,14832804046),(1271,67076383744045),(1273,125908377215129),(1276,7859137218253643218984),(1277,4685972942113311342617),(1278,65289927187891973176582196),(1279,1031442526463664276),(1281,4686022496006085025847),(1282,117108257234996),(1284,69826371133527),(1285,508963389520404559),(1291,9445818439364641030297),(1292,55529028624425),(1293,1837521980522930254),(1294,2576145823130181102813050780991534),(1296,88859848194340627136561192),(1298,47833453633555),(1301,47832447000584),(1302,125907033817128),(1303,51682885181459),(1304,1085491219550249153),(1305,222855504085979434330626260996),(1306,67076987822125),(1308,47832447107091),(1309,67075914219597),(1310,13503584176538181550119),(1314,8892344059559316553780),(1315,423386197419933721),(1316,65289853400928323191906440),(1318,508960090515742793),(1320,67076383842349),(1321,65288783381669163501133864),(1322,67103352950413652806238343),(1324,2028481149447986733830678185058374),(1325,38386900045993434027507756),(1327,572013232131637303),(1328,125358553464919),(1329,508962286787223593),(1330,1080990362929848399),(1331,77380660758732454326886425),(1332,70125593703468927116034120),(1333,414377898183827461),(1335,17531416839961858464342022),(1336,508967237542551600),(1337,436896996973273113),(1338,436896997912944708),(1342,495452587550908438),(1346,3542193746401240399948),(1347,572024230469533775),(1349,59380405968901),(1351,117661972824128),(1352,8485894127209840713753),(1354,69825498636350),(1355,454892702644117512),(1356,33853944789828779494457388),(1357,391853303446970393),(1359,3800484190580187258921),(1360,628941550225671781946043662496),(1361,463904850171043881),(1362,463901001410486280),(1366,572024230267854903),(1369,12886392885),(1371,4649007395824112091212),(1372,4058747614811174461495),(1373,549493036447866899),(1374,4685936913317500477465),(1375,70126220505415531740192793),(1376,67076719550524),(1377,30240126902313),(1379,391851654649405465),(1380,4685936913316963606569),(1381,69825767161901),(1382,3136315830584914329644),(1383,10268180532),(1384,120960709206169),(1385,436884902143983641),(1387,21103969164385073115175331396954947616),(1389,463904850170945558),(1390,328789163828871193),(1392,11953868503918762827785),(1393,508963389520125993),(1394,8523710524),(1395,62129789771824),(1396,572019281995767863),(1397,1753300),(1398,38387490413872933992087596),(1400,119989097609474187471429636),(1401,9372031474061093404744),(1403,53332421566544),(1404,55531847458889),(1406,572024229798355023),(1407,549501282114150408),(1409,55531444805705),(1412,117661972742198),(1417,483381),(1418,2555860939762476932879918140325961),(1419,360328106927792153),(1423,508942496182009897),(1424,572013783632502857),(1425,38387195238940656766623769),(1429,212949263467218826628199448582),(1432,62126769553453),(1434,30829748429675369062522886),(1435,67077793497165),(1436,463926289976598566),(1439,1819524072808636460),(1443,67627347927078),(1445,240189082819664412155060797484),(1448,508967237810921513),(1449,56631426015279),(1459,8523472967),(1460,69824827506767),(1462,508966136890007593),(1463,807160482324201356930176049158),(1464,106113677393944),(1465,62129185398825),(1466,29017540436006924584230928),(1469,959370085729984564),(1470,4095641094161963606038),(1473,67625804152854),(1475,1499262),(1476,69826572312624),(1477,1499238),(1478,53331481927712),(1480,12952436760),(1481,65289115526649130328965268),(1485,2271877491727505767392287643779116),(1486,7248289851),(1487,4648863265240792793127),(1489,8302034749398523125920),(1494,120411020501140),(1495,120960776315033),(1497,69826572566629),(1500,62129320009796),(1501,572010485164662857),(1503,8302034751048126169233),(1506,4685887361076544569390),(1507,4685968447310448222249),(1508,3542202751401538994252),(1510,1031448024424554697),(1513,69825498636335),(1514,1837530777152921681),(1515,55530505183240),(1516,1824011181640859726),(1517,436896997912944672),(1518,123314566121771383975936044),(1520,67076719624269),(1522,2576145821316423411486934679609385),(1523,314470926154717812563137478702),(1534,139652204838999),(1535,139652339761278),(1536,126458065109079),(1540,117110941868084),(1544,1761382),(1547,69824290562056),(1548,35738087776288),(1549,274853519207739438184538759212),(1550,58033752512737373753475097),(1553,12953559092),(1555,38386863166017186210226220),(1559,572024230469304367),(1562,69826572566636),(1563,4685981958109330333718),(1564,1416249785051858071799064795492179242675150872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fa06cc00501b1 0x1fc49880df8f36 0x2b2022c003008a 0x1a60018a4900d2) (w 0x2c52056c0050d91 0xc8c3a78b8310d6 0x8fc1168a6e81db 0x256c0ef80ed0c16)) (q (w 0x12ac0a284c110e2 0x4d2076c2950d7e 0x1afc079c3230376 0x1af4056829501da) (w 0x4a403440ed808a 0x10b435d826b01ff 0x11407686c50006 0x45e02286ba81db))) (q (q (w 0xa541ec84570e89 0x12641d985d2826b 0x4544cb813508e2 0xc135842f00d2) (w 0x4ee21886c4826b 0x45c07686bd026a 0xb3400140ed8006 0x4220a2c0ed0d9a)) (q (w 0x2e340dd81150516 0xefc0ac881d09d2 0x1c5439e8323046e 0x140a285610e76) (w 0x1b143cd804507ea 0xc076811701ae 0x11403f80de808b 0x116361800301da)))) (q (q (q (w 0x1b9c37c89c90209 0x1e8a06bca090e06 0x3cc1cb85031642 0x2b44b889450dd2) (w 0x2f8406b89bb052a 0x15a4002847317a6 0xc402c40d7808a 0x3b637386f90063)) (q (w 0x1d843a1837b01cd 0x39e159829515ca 0x3ce06e80ed07ea 0x3b407980f50dd1) (w 0x35e02280d701ba 0xb0c2f98b210c25 0x1dec1918519081a 0x11cc02786f30dd2))) (q (q (w 0xc435f404f800a 0x13c06e86c5016a 0xc606b82cf008a 0x2bb461385d91139) (w 0x1d2c4a980cf15fa 0x282406c89c9121e 0x13e23985690b1e 0x25141118aed0ec1)) (q (w 0x1bcc373898d052a 0x11cc5048be1009e 0x162b480050006 0x141fa80e70d79) (w 0x1aec02280310686 0xc018807f01be 0x9ac12f86be800b 0x10b407f40318006))))) (q (q (q (q (w 0xc4362800304d6 0xc60028045015a 0x10bc03481350f29 0xc409d800304d6) (w 0x2bac3618003000a 0xc2148070800b 0x1c40014031800a 0xa142118045800a)) (q (w 0x2acc00180050062 0x11421386c48063 0x2acc01880050006 0x2aca002c0050ace) (w 0x72426240318ace 0x1fb4088801d09ee 0x217c3358aed0516 0x49c002877b1626))) (q (q (w 0x13ac03380290062 0x1074235800502c6 0xc214833d01ca 0x11141b5847f0d92) (w 0xd841d18489088e 0x10742af806b09d6 0xc214833d01ca 0x11ac42386ba803b)) (q (w 0x10a419e80e5083a 0xb2c36580050006 0x1b1400e86c90812 0xaac3f9866a803b) (w 0x15042a1874310be 0x2e4497831b06b6 0x2401881270a76 0x11ac1b5806b0052)))) (q (q (q (w 0x10a419e80e5083a 0x742af80050006 0x1074235800502c6 0xc214833d01ca) (w 0xe2450c83488013 0x7400284090012 0x211c37840098d92 0x220c36480050fc6)) (q (w 0x1b2c279835f05e2 0x1074235801d0012 0x10a4072806b067a 0x26002855f0006) (w 0x286c24a801f0059 0x19dc0818afd0b12 0x259401985d70a9e 0x19540d6839d0d82))) (q (q (w 0x2a8c0c982b70272 0x3a4115898302ce 0x14a401882cf0006 0x1e3a00ec0050c2a) (w 0x2c04e801d0152 0x1aec4c180c900ea 0x142148031024e 0x1200ec00313e6)) (q (w 0x7600e86bb1336 0x7e28780370009 0x10a400e86cb0d76 0x1b2420482cb0006) (w 0xf6c2b186c50012 0x1b22004c0030062 0x243658429003e 0x102416586bb0006)))))) (q (q (q (q (q (w 0x69c004c5670ac6 0xbc432c8972803b 0x3e420187ed0086 0x28641ce80c9050e) (w 0x2e43e481a91306 0xc09386bf0d92 0x246456180090062 0x1b12004c3f5000a)) (q (w 0xc400180090112 0xf6c36240098a52 0xa60188003003a 0xc01484230011) (w 0x1b2a004c4090596 0x2600486c9003e 0x108c213801d0d89 0x102416580030012))) (q (q (w 0x262b385630d76 0xa1a00ec9bb0d79 0x1f7c5b480330f4a 0xbf42ac822f0eb6) (w 0x2f84157844f0c56 0x2824239876115ca 0x3a45e98569152a 0x7e14a80050006)) (q (w 0x1b0a014c9330009 0x243c32b40098012 0xb6002891908e6 0x1b1c018c96d0005) (w 0xde0028a190067 0x8ac21980d50cad 0xb43a580051586 0x2e345ed8062805b)))) (q (q (q (w 0x17740ca805b023e 0x4fc2d985a303aa 0x57c49b8a390fc2 0x238400180e9005a) (w 0x2401b80050456 0x27cc363402d859e 0x28c435f40378d7e 0x2aec32b40458d96)) (q (w 0x246458985ff0c92 0x1456180590ad2 0x140444f87c4809f 0x25e431687af1116) (w 0x11402c804f0282 0x1b14561822b07ea 0x240028919005a 0xdc02c8188808b))) (q (q (w 0x145b98ac307ea 0x11600480450006 0x166c36688630ed1 0x1b2c001842d0266) (w 0x2acc022802d0d8a 0x1c544f98736809f 0x132423283dc80b3 0xc21680050d8e)) (q (w 0xc01b86cd0b32 0x140278b73008a 0xb6559802d0d8a 0xffc4f7844f0d41) (w 0x3a402982a90126 0x2f4c2b480050006 0xb601686ba808b 0x2c4c2ac823d0695))))) (q (q (q (q (w 0x89a027c87903be 0x5440db8be11102 0x3a42b48bd308e6 0x1411b80770006) (w 0xb4302800880a7 0xc4403780c2805b 0x18e03d80f90f76 0x9a421787851725)) (q (w 0x2c2033c0b9024e 0xa5419182d90376 0xc41f580050012 0x93c362801f095e) (w 0x1b1a034c009005a 0x1a614a80690052 0xe92035c7810009 0x7c01983bf07ce))) (q (q (w 0x1dc035802d049e 0x1400486c500d2 0xdba00fc00306b2 0x165443185750906) (w 0x1ae2cb8a1680d3 0x15a42398be10089 0x116004802d049e 0xd4c2ae83231269)) (q (w 0xc07483c100b6 0x1be0048005005a 0x1b34037806b0d21 0x1b2c0018795005a) (w 0x1b1400f8031008a 0x1c602286cc80df 0x3a439f804f139d 0x13e00480050006)))) (q (q (q (w 0x3a4038855d1269 0x12bc0278003005a 0x1c62b0873c809f 0x13e0168045009e) (w 0x494366806b0d79 0x13c23986cb0006 0x24016806f0062 0x1a32027c6c5003e)) (q (w 0x1425780330992 0xc40298b868067 0xb40278033011a 0xc600486c5003e) (w 0x165c38780af0e29 0x1e5435e8a1700ce 0xb412780030d96 0x7c43504033800a))) (q (q (w 0x2bdc54b88330c46 0x19bc1e0805b05ea 0xb412786910e02 0x285a027c0050012) (w 0x1b2c001802d1216 0xcc0228795009e 0x18a019c01f0006 0x49405c86f90eee)) (q (w 0x24cc1f08a94809f 0x19c2cb870f0e2a 0x13c134809b0452 0x1c01680050d96) (w 0x14e00181250012 0x884089809713d9 0x7c35e405b810e 0x10c02d884880c7))))))) (q (q (q (q (q (q (w 0x1ebc14589bd05ca 0x165c39b81410052 0x1405c801f0452 0x9a404d8125011a) (w 0x114038802d0006 0xb4019805300c6 0xa601886c5003e 0x1a4c44a880712f9)) (q (w 0x14a400286bd00ce 0x18b2019c003005a 0x13c033870f100e 0x1c01680030066) (w 0xe29480050012 0x14c42aa84710f11 0x298c57187af0976 0x140a080a309f2))) (q (q (w 0xc36383bf0012 0x1b1400f80310052 0x2c8442c4003808e 0xc36040058982) (w 0x1eda001c009000e 0x9c412440098566 0xc5028155003f 0x7e420a85a68053)) (q (w 0x28406d8c390b92 0x1f0c12e83270462 0x14640b3892b0a36 0x1eaa016c2b3178e) (w 0x145413f803509fe 0x239456388c904ba 0x34c15987591386 0xea018c20513a6)))) (q (q (q (w 0xc3c21584e306fe 0x235412440338006 0xcf4036835e806b 0xc3c059842109de) (w 0x13bc26340458006 0x11e0018155061e 0x7a027c0031345 0xc0aa869d140a)) (q (w 0x14e00182a0803f 0x1b1402dc3590d39 0x19e0018b9080c7 0x2f3421583cd0075) (w 0xee001830f09de 0x174c52a8b7b0015 0x1d844d8846b0516 0x108c36e8a050e86))) (q (q (w 0x158c1a0406b8006 0xc6452a87b90a8a 0x11ac28684f70ba6 0x1e343f689b100d6) (w 0x7a44f98a050e86 0xacc00184230dba 0x250c315873880d7 0x11ac237828f0ac6)) (q (w 0x1d0c3c687ed0ec2 0xc21186dd0566 0x168400f86c300d6 0x1ae35e85830916) (w 0x250c037c9930e5d 0xc159874308d6 0x2a82038c4230ac6 0x1d0c235812908ca))))) (q (q (q (q (w 0x10b43b5831306de 0x160c15980710e46 0xc0358a05003e 0x2d9c4ba406b8d7a) (w 0x1e8c3af87cc80e3 0x2f14225844f00e2 0x269415b82b917c2 0x26ec4628a950ef6)) (q (w 0x15a41fa84af08e6 0x64203ac003140a 0x764107815f037a 0x3f417b828b051e) (w 0xacc2b4878d1592 0xe2c29480778006 0x2814189876b06de 0x14da03dc003085a))) (q (q (w 0x270c1a3828f04a6 0x11dc28b820505be 0x1d0c3c6807708d6 0xe2c2c1807b0b3e) (w 0x2814189876b06de 0xacc03a86c5085a 0x7c03586bd0006 0x1c43e6401f8d3a)) (q (w 0x7e033801e80d7 0x13943f881cd098d 0x6ea038c00302aa 0x19f434186131276) (w 0x11b414e82b10a42 0x2694191888708e2 0xb2c1f5807582ce 0x1f42bd40778a52)))) (q (q (q (w 0x19f430984570376 0x235c2a4854f0a42 0x221c238846d053a 0xc0b389a50646) (w 0x1ec2ae870280f7 0x1d3429480770e0e 0x2bc203bc0030596 0x191432080550476)) (q (w 0x224a02aca751146 0x22d41d8831f0896 0x2db427d805509a2 0x8141df8237136a) (w 0x28141fa84af0d96 0xa4165896d00ee 0x2b3a03bc003003e 0x1de03b807b8006))) (q (q (w 0x53c34280690d99 0xdbc1f583d3085a 0x1dac502842d0626 0xc5c381407d8006) (w 0x1c1c243855d0b2a 0xc4c1b7874d00fa 0xc3b58a05085a 0x1a341ea8bbe80fb)) (q (w 0x3240af8842810f 0x2c7c16f882f0242 0x1b1434282051662 0x1b2c26480868113) (w 0xc4c1b786cd090e 0x1f43b58a05085a 0xb2c03b86c512da 0x1a74001801f0052)))))) (q (q (q (q (q (w 0x29642a78812803f 0xc8c4d2898111ae 0x18d42534077877e 0x2db411d8c1b09f6) (w 0x1f615689b5138e 0x21e12e88f904b1 0xbdc1ab86db0419 0x15a41598ad30236)) (q (w 0x1ca40228712811b 0x6dc5f3409381ee 0x25e2b4870d186a 0x25c1f884f71869) (w 0x143c43e82b70572 0x25e0018155137e 0x11602285630e21 0x11438584ef14d1))) (q (q (w 0x24c0aa84af012e 0x1af2022c2cb0006 0xd2046c01f011a 0x8940ce818502f2) (w 0x93c276808d0546 0x2bf4365800302aa 0xd636284cd0ad2 0x1c0c046c2a30c31)) (q (w 0x5542b185cd0127 0x25e0018035003e 0xd404b85630e5d 0x173404686fc812f) (w 0xd404b87230137 0xd6001801f02aa 0xbdc1408ad715a5 0x25e2b482b30236)))) (q (q (q (w 0x218201ac0350595 0x143c15982b70dbe 0x15a41df8c2f137e 0x24e0018092813b) (w 0x55404e85cd0ac6 0x28602286c50006 0x284391809d0135 0x7c022803502aa)) (q (w 0x1db41f9409b8006 0x25ec5c6844b089e 0x276001811b0fea 0x7fa046c0030119) (w 0x26c1db808d013a 0x7c0aa8045006a 0x23ac15d40358006 0x3dc365404581a6))) (q (q (w 0x6940218a2a8137 0xa8c0aa84ed044a 0x23435e40438006 0x7c01a815514e6) (w 0x1c2a01ac6c50006 0x264c361409d9326 0x31412540a18006 0x2a605080348147)) (q (w 0x20bc12e84d50e21 0x15a41598aad157e 0xec38940ad81a6 0xc9418a40af81ee) (w 0x20bc17b825d0462 0x2af41598aad138a 0xfaa058c0d30ad2 0x122c05780b10cc6))))) (q (q (q (q (w 0x28e14580a28167 0x1c0c3f884f715ca 0x2d60018155157a 0x15742ca8a670e05) (w 0x10c05980b50e0e 0x7c05486cb015e 0x28c3fe4043806a 0x28e165800302aa)) (q (w 0xc4c9808d0df9 0x28e00181550146 0x30dc05684e50e21 0xe9a054c0d30162) (w 0x3140aa87f100e2 0x119447e86c90006 0x1afc33180d3053e 0x28c294803b0152))) (q (q (w 0x42c0ae40a98916 0x23604686f8815b 0x14440418a85037d 0x2ae45c1820907da) (w 0xc8c3a788cd10f6 0x19415186908107 0x7140c0819f0072 0x142441689950362)) (q (w 0x1adc1c18b7b05e2 0x55427287f100e2 0x24a01cc0030a52 0x23401c83f50106) (w 0xec05180d30152 0x7c01a848b0086 0x2caa01ac00302aa 0x24ac3c5857316ce)))) (q (q (q (w 0x24b447483810e22 0x241c4d940398102 0xee2b4878b0ae6 0x24b401d88e90701) (w 0x10e00b8039099a 0xec4ff84cd0071 0xacc16d8297018a 0xc02182ff0e52)) (q (w 0x15fc54c857c8073 0xb5c12b85530462 0x2a940da81ef05aa 0xee02e8167109a) (w 0x1afc01d806f0e4d 0x20fa01dc0030236 0xa3c16b820f02be 0x297c5568c1705ee))) (q (q (w 0x17416585690566 0x5c01d84cd0d7e 0x264c398403b895e 0xe408d803b0e52) (w 0x1e9c16540398006 0x1b2201dc039040a 0x10e16585691406 0x1c32032c03313c1)) (q (w 0x2222037c003013a 0xc1db89c3018a 0x1bc56e81370142 0xec08d804300ca) (w 0x9e401c8529040a 0x3a401a824f059e 0x105c5b74039803e 0x200c1f78a39144a)))))))) (q (q (q (q (q (q (q (w 0xdca01dc0d30c76 0x3dc36580318062 0xfaa021c7550236 0x276454884e1157e) (w 0x46c01886cb0086 0xd400f80390eaa 0x18540da891e8073 0x1740b3884d154a)) (q (w 0x23a408c86c90087 0x230c18440658136 0x2c5c00988130cca 0x21345528043011e) (w 0xc2b4805d02ce 0x10c4c987268087 0x26c47480650d8a 0xb2c00184af07ea))) (q (q (w 0x10c47440658ce6 0x3144ff86be8087 0x30d2037c6c30006 0x213428781371076) (w 0x14a427a80650d92 0xe4032806f0686 0xb2c339801f006a 0x2a14409819a80cb)) (q (w 0xdd44098b1680df 0x15a43f681bf0122 0x17460b804500de 0x15a41fa84af0136) (w 0x1f52037c0d311ca 0x1fe423989fb17c2 0x2062b480d30332 0x20e38684e30159)))) (q (q (q (w 0x20c019c0330d7d 0x15c04085290d92 0x43c06988e500de 0x2a541df8be48107) (w 0x13240788aff16ea 0x1bc02b808300ba 0xe401a856911ca 0x15e00f806501a6)) (q (w 0x2b6c53e89e3148d 0x15742cb871102ce 0x1b2c00b8af30df2 0x15c54d80d3095e) (w 0x7c03280350072 0xde40fe87a8802f 0x34c0b38a7d0a26 0x73c1c3811280df))) (q (q (w 0xc3c27184c30396 0x1afc041c003018a 0x1b2435e88e31846 0x19401a868700de) (w 0x15c00b8529003e 0x1782037c0030072 0x3bc02881230076 0x59c43985cf0eaa)) (q (w 0xbc397403b81a6 0xbe388873b0e06 0x4dc041883d0255 0x1c3437f88111846) (w 0xbc01980030a52 0xe403785290076 0x5c02b801f00ca 0xd40328a9b006a))))) (q (q (q (q (w 0xa43514017803e 0x11c353401f8ace 0x55425785ef13ae 0x28843e640298006) (w 0x2f4c143844f0bf2 0x28245f0849717b6 0x22d2017c56908e6 0xd4c4c081bb001e)) (q (w 0xefc0ac82370646 0x14c03886f50de6 0x275c12686c50516 0x12bc50286cf06b2) (w 0x1a74001815507ea 0x3e00f86c30052 0x2db200fc01701d5 0x5c35d402984a6))) (q (q (w 0x2cfc5ec83d88067 0x82c1d582db00b2 0xf42b0828b125a 0x27cc46289eb0e22) (w 0x15941fa84af0e9a 0xd6007869d0006 0x112c227853900d5 0x97c3b08be10e06)) (q (w 0x15a45048bd308e6 0x9943a68a0507ea 0x2e1c00189eb0516 0x1b1401a869d0aca) (w 0x7c00b8033001e 0x25ec017400f80b6 0x3140a9403588e6 0x1b2a01cc00304c6)))) (q (q (q (w 0xe400f80f7042a 0x2b9201dc00f0066 0x1b2a023c7611532 0x1cc2028c6c91082) (w 0x64202bc7130132 0xa3c1258137173e 0x81445e85b50516 0xec07b805100ae)) (q (w 0xe42b2803d125a 0x31400f80170066 0xcc60486bd0006 0x302435e40178006) (w 0x5c027801f8006 0x3e00780330072 0x5e00184650d71 0xc02019c4cb0fd9))) (q (q (w 0x1fb201cc00b00e6 0x14c35a884b1076 0xc2768155001e 0x1a7201dc00f0f96) (w 0xf92027c00304e2 0xfc1b0837d012a 0xe40d281a10082 0x158c277807f08c6)) (q (w 0x10a400181550156 0x5cc3fe8804807f 0x153c4ac40418ec2 0x15fc2c0885b04a6) (w 0xe1439e884f127e 0x10439089770702 0x70412681d10516 0xbb4001800f016e)))))) (q (q (q (q (q (w 0x13c01f8155001e 0xc24586c30076 0xee34e800f0f96 0xfe27580330595) (w 0x1c84384802d0e39 0x294457e8c38809f 0x24fc2b48bc7056a 0x14a402784550596)) (q (w 0xa5c4104051801e 0x1c4452f87ed1776 0x13c22a8051070a 0x1b22027c00f0a52) (w 0x174431f40518012 0x8cc305832d01b6 0x1f0c12e8519099e 0x59c5e3802d1256))) (q (q (w 0x2504364402d8566 0x11540eb803f026e 0x158c3608529095e 0x13a01fc6bb001e) (w 0x3c01f87cb0ac6 0xfe361803b0d76 0xb2c214856300a1 0x18aa027c03b0d3a)) (q (w 0x11543f6878d127e 0x13e02786c280a3 0x1c7c40282f30e25 0xa0417b828f075e) (w 0x12bc15985690082 0xe6455b4041801e 0x8145388a4d0e8e 0x104390873d0702)))) (q (q (q (w 0x1b02020c00f0f96 0x13c0204057801e 0xee35d803f0076 0x154c5a3858504ad) (w 0x1a7401d807a807f 0x3c4dd8b088077 0x3c3e58bfd0812 0x1d3454740418076)) (q (w 0x1a74001800f0812 0x1c8201dc0410076 0x10600387cb0fa2 0x10437583030ded) (w 0x11d43e340418f96 0x46c22a84970936 0x10402b82cb009f 0x15a020c00f0076))) (q (q (w 0x2304048405988aa 0x1fb446f87b30502 0x12bc2b48ac1037e 0xc02c80570a52) (w 0xc0aa854c80b3 0x136007804c80b7 0x8e4005405980b2 0x1960018c230fce)) (q (w 0x15a02cc0590d75 0x14b4535405b80b6 0x23243c6816b1006 0x13ec04288df11a2) (w 0x15a43b087ed037e 0x16c22a80030d96 0xec020805900ae 0xee00787cb0d9a))))) (q (q (q (q (w 0x1aea020c0031459 0x1b4012403b8076 0xa8c12681a500ca 0x5540078c23044a) (w 0x22012c00309da 0xa845648717084e 0x1aa43a686fb078a 0xec38c8003001e)) (q (w 0xa843544059801e 0x128202dc003001e 0x1c243b983df11a6 0x15a43a686fb0566) (w 0x3c38c8129078a 0x843a840658006 0x764107811302be 0xe64145828f052e))) (q (q (w 0xd0c3c680fd0e86 0x1bec1e282b300ca 0x1c7c38e84e10e9a 0x3c01d87190252) (w 0x152a010c003016e 0x7ac0f383a9093a 0xcfc19b86990306 0x248a032c52507a6)) (q (w 0x1fb427b82bd02ae 0x119c22f836f00ca 0xec38c80210896 0x1c7c38e84e1078a) (w 0x16402d8003001e 0x8600786a90e3e 0x92202cc0030489 0xc123405b8006)))) (q (q (q (w 0x1ae001826080cb 0x932036c0030495 0xc062406f8006 0x1ce001829a80e3) (w 0x1e0a041c0030291 0xc10f408d8006 0x24600181c6811f 0x21da049c0030bf9)) (q (w 0xc00a40958006 0x2660018900802b 0x31a04dc00313f9 0xc522409d8006) (w 0x2a600188f08147 0x264a056c0030ecd 0xc46f40af8006 0x21600180848163))) (q (q (w 0x275a059c0031789 0xc42a40b58006 0x2fe00180be8173 0x1ae2061c0031811) (w 0xc3b540c58006 0x33e0018264818f 0x281205bc003016d 0xc61140d58006)) (q (w 0x366001816a81af 0x1d3206dc00302a9 0xc13840dd8006 0x39e00182a281bf) (w 0x98a01ec0030079 0xc00c40eb8006 0x2ae00180aa8033 0x2ea076c00313d5))))))) (q (q (q (q (q (q (w 0xc43340bb8006 0x3ce001853881df 0x30207ac00313f1 0xc3401c40038006) (w 0x36c06f80ab09de 0xcc22c8b9a8073 0x1e3428d851905ee 0x1f2c35a8569095e)) (q (w 0x1ad406d82b3001e 0x14c00784ed0f96 0x9435240ab8042 0x1b12055c0530156) (w 0x2423f40c18076 0x9d207bc07b084e 0x146c28c87c305ee 0x2a3c2b482b3178e))) (q (q (w 0x59c3e5800717fe 0x30407b800f01ba 0x246a055c0210156 0x2d9c17b85590462) (w 0x24ac15987c3056a 0x65207bc56902ce 0xdb417587d303da 0x3fe2cd812f01ae)) (q (w 0x164a055c0ab0d39 0x2f7449d8ae5122e 0x116434f805a8207 0x146c53282f70206) (w 0x15a415987430f1a 0x102401c871305fe 0xec39884cd095e 0x37c06d80dd0e0a)))) (q (q (q (w 0x1acc01080070d86 0x3dc39e405b8156 0x1c1400784af0f96 0x2ac02d86b301ba) (w 0xa5c3c9405b8042 0x3f43a1878d051e 0x4a405b88ba8157 0xacc05581ef02be)) (q (w 0x16c0608053084e 0x1af401080070596 0x8400386c301ba 0x1c2b186aa80a7) (w 0x16c01080530d62 0x18c41fc40218d96 0xadc058804680a7 0x15641188acc808f))) (q (q (w 0x26a4019405b84ae 0xacc01d800f0d82 0x13b406d840901fb 0x16bc16286d08207) (w 0xf2c30185ff0642 0x40e081847e820b 0x1b042b180f70d91 0x11fc081800f095e)) (q (w 0x40e0078aea81ef 0x4262ac8a3b1791 0x1af207bc0f70205 0xa72012c0f7004a) (w 0xfc2c7825d1252 0x12f4254403f82ce 0x166c059810b8896 0xae435e842507be))))) (q (q (q (q (w 0x158c3648425007e 0x3dc060803b0596 0x1c2201fc0250812 0x10e00784af0086) (w 0x18540da804700b5 0x1744268c17154a 0x1464084404782ce 0x15a43c6874304ae)) (q (w 0xaac07f410982ce 0x10c02386f90212 0x30401d84af02ce 0x3a401f840901ee) (w 0x1c0a021c021004a 0x11645e440478ac6 0x16a084c16504da 0x6540c988dd036a))) (q (q (w 0x17460b87430212 0x3a445880fe80b7 0x16c155871100ba 0x15c02385630e22) (w 0x1024012803f0086 0xec01080c101ee 0x1b2c08184090596 0x1b4c3e6877a8043)) (q (w 0x1aea012c45908a2 0x35c03240218042 0x155402986d2807f 0x19dc26c899f0726) (w 0x10e0b3850f108e 0xe606080390d39 0x1ff414580b700dd 0x1af406f80db0042)))) (q (q (q (w 0x225c4c2404781ba 0xaac29480d702c2 0x1a9404689bf16e2 0x1ac42878ae90ef6) (w 0xe4010803b008e 0xa9c25140398ac6 0x167c37d80330896 0x11ac0208583001e)) (q (w 0x84294850f0ef6 0x13bc07e80c1084a 0x1c0a019c40901b6 0x102407e80330082) (w 0x82019c4ef01b6 0x10ec22d404195d2 0x16b405880b30cb6 0x9ec01d8c3509fa))) (q (q (w 0x143c2b48b370ef6 0x11e01089bf0572 0x41c06582331315 0x5bc4cf82c7020a) (w 0x13f435f81ad0bae 0x143c3bd827b186a 0x10402389bf0572 0x1b2401c80330042)) (q (w 0x10c36440338ac6 0x102401d800f0d82 0x1a72007c0210066 0x158c007402180f6) (w 0x159c35d804d0206 0x1c02b400f8d86 0x374354400f801e 0x2435d40338df6)))))) (q (q (q (q (q (w 0xe62b186c90d7a 0xee34e80df0846 0x6c05d810d0201 0x108c06a8335117e) (w 0xe40078ad113da 0x1b2c01d869d0846 0x139c19d401b8d86 0x6e00d86c08073)) (q (w 0x3c00a80970d75 0x6e362801b0d7a 0xee5c689610c05 0x6e36185670035) (w 0x3ec020c10d00c9 0x2c0868a528087 0x10c07280e100ca 0x37c2118ad101aa))) (q (q (w 0xdc45586c88017 0x1a7400585630d76 0x12c60840378036 0x6c34e800b006e) (w 0x108430485cc8017 0x203c35d86bf0566 0x15cc01d40378236 0x25ec3a9820103ea)) (q (w 0x2c08d8037077e 0x1b1436186c10036 0x2e36185670d7a 0x1afc1ab85d30149) (w 0x37c2b48af90502 0x3c15986c70d3a 0x28d428287fe8037 0x1afc406856908aa)))) (q (q (q (w 0xb434686c90072 0x1aec159801b1362 0x3c34e86cb0d8e 0x1f9446c401b8016) (w 0x6c362402d9606 0xacc3d980508037 0x1b1435d800b0036 0x6c02786c48037)) (q (w 0x200a005c6bd0016 0x6fc05888d101b2 0x25bc2b487610fca 0x6c05888c88037) (w 0x6e2b48761037e 0x2a01bc00f0d8d 0xfa005c6c30ace 0x1b0401cc0e700e2))) (q (q (w 0x54033403b8016 0x1b14007803b0016 0xfe033800a8077 0x6c0df80b10e85) (w 0x1b1c2b484551582 0xfc005800f059e 0x2e435d400b8076 0x1b1400589268037)) (q (w 0x186c46d80728017 0x110440a88a70962 0x2c43a188d910ea 0x1d844b7857b037e) (w 0x1b0a01dc7e50ad2 0x10bc5d7400b8016 0x10e0bd8098807f 0xf5a00ec01d0015))))) (q (q (q (q (w 0x5dc109804789e2 0x1bc412f80990e1e 0x125a025c00f01be 0x2bb4002865105ba) (w 0x14645658be1167e 0x12ac3a1877b055e 0x1c6a002c56908e6 0xf41c886af0096)) (q (w 0x3c00287350de2 0x1ba408e802e8097 0x10c03c807f0d1e 0x11a021c0df0de6) (w 0x1594388404781be 0x5dc1098047005e 0x37c021803d0132 0x1ce42b286f4805f))) (q (q (w 0x1594600402f805e 0x12c34e802f0d76 0x3d43dd8018805f 0x1c54786f90eee) (w 0x1b9c177840904be 0x2c017808d0d4a 0x113c48a4019803a 0x26bc24c803506ae)) (q (w 0x11cc08d8be1129e 0x7435e85690016 0x25543e740198032 0x1451a8bad0f7e) (w 0x11cc37886a30f22 0x1c44dd83f50ad2 0x11a2017c00f0686 0x15a45f08bd3125a)))) (q (q (q (w 0xbc374403588e6 0x2b940028a350092 0xd401e82d30de2 0x2f4c3a1894517c2) (w 0x15a400584731376 0x9c04e4005801e 0x33c05a809102b6 0x2cc225801d0dce)) (q (w 0x3543a1877b03c6 0x6423980050d4a 0x2a002c00f0016 0x1af408d8027806a) (w 0x2c22002c019000a 0x10244dd8027007a 0x10240028a8f0016 0x19c002c0190016))) (q (q (w 0x6a00cc00b008a 0x10dc062401b8686 0x1d0c059844b0036 0xb3c239840917a6) (w 0x2c002801901ba 0x6e0078a608033 0x6c57c85650e39 0x2c2405c806b04be)) (q (w 0x6403380450812 0x1182002c0050016 0x11cc54388ef1242 0xdc00cc4f90ad2) (w 0x6e002800b003a 0x1c0435780f30de1 0xe400d401d801e 0x113c28a8080804f))))))))) (q (q (q (q (q (q (q (w 0x11cc54d808502ba 0x6c03380271646 0x1bc2013c00b000a 0x9c00c800f0186) (w 0x181400d80050016 0x2df44c740058016 0x34c1598759105e 0x1600286c48017)) (q (w 0xb8c2ad83ed0ce9 0x662d780930286 0x3c420b805d065d 0x1b8c06683ef144a) (w 0x9e038806c8037 0x3bc52a809b08b9 0x109c06f80b70252 0xacc002874308d6))) (q (q (w 0x1e5a017c6c3124e 0x6443e1800d0056 0x263c0f7815f032a 0xdc15980090156) (w 0xbc0028427124e 0x1a7403d869d0d86 0x122c3f28bc88013 0x1e343a18399000a)) (q (w 0x1b02006c2b3006e 0x36002800d015e 0x249a015c0e30009 0x284360400d801a) (w 0x8743f6402f800a 0x122c2cd810b044a 0x109427886bd000a 0xea01ac00507be)))) (q (q (q (w 0x122c35e859b0216 0xd400283df084a 0xdc00680090056 0x236415b844c8013) (w 0x15a420080050916 0x2ca015c4ab1596 0xae4053802b004a 0x1afc01682f91606)) (q (w 0xbc01b80050916 0x23a2004c00d0012 0x24493400d822a 0x35c10b88568013) (w 0x894073859b025e 0x243614025800a 0x279400240098d96 0x2b1a015c69d0012))) (q (q (w 0xacc4fd898f09aa 0x1b6401b86bb0eb2 0x22016c6bd0012 0x156a005c0370016) (w 0x17fc1f68a2f0126 0xad41cb87a314b6 0x15cc36484ab0802 0xb3c016803d0aca)) (q (w 0x242b48a350016 0x94016402f806e 0x4544298a32804b 0x28c3ba83231642) (w 0x2400286bd0a16 0xe5c01b84ab049e 0x2401b85690802 0xac01780251716))))) (q (q (q (q (w 0x296c5178018804b 0xdc2558401072e 0x180c2ff80090ad2 0x6c49288028033) (w 0x17fc31f80190037 0x6600486e3073a 0xe742ff863f0035 0x15cc00c401b8dc6)) (q (w 0x15a451a803d0f16 0xb3c016800b006e 0x1eb2005c0250056 0x16bc0a1819315c2) (w 0x661ce86030c6e 0x56a015c00b0041 0xe001806d0392 0x119406b8a310129))) (q (q (w 0x14007848b097a 0x1904043402d805a 0x23c006850a805f 0xb400286bd0b36) (w 0x1c40018112801b 0x343604003801e 0x24003800b0056 0x20a004c6cb004a)) (q (w 0xda005c5ad0bce 0x3044004850f1766 0x2cd43e1400d8d86 0x12e400585570002) (w 0x145c52d8813127a 0x1e343a1828f052e 0x3427c87ed15ca 0xacc0048ae90ad2)))) (q (q (q (w 0xd1c0144025806e 0x11dc58f82df051e 0x1d0c5c4851708d6 0xacc01282050f1a) (w 0xb3c2cf800d000a 0x1aec2c180090a52 0x4008808a804b 0xd141e3830515c2)) (q (w 0x17143a182d10a6e 0x155424286370ca6 0x12ec49e893b0c06 0x14003848b10da) (w 0x15a40a68297051e 0x6004800d09f2 0xa2c000813700b1 0x13e43f68ae5150e))) (q (q (w 0x15a400480eb006e 0x1aa2000c025007a 0x4dc02c80cf004e 0x17fc00d85f502ea) (w 0xa2c147878b1082 0x4102847d05c2 0x24012824f007a 0x2f2000c00d000e)) (q (w 0x122c50e80a91026 0x5345438005000e 0x2400684f90ad2 0x406988e504fe) (w 0x3400484f915ca 0x1b9c01c8b088023 0x102401b80210022 0x8200dc001001a)))))) (q (q (q (q (q (w 0x4600080370022 0x2c24012c12f0005 0xa2c22580110dce 0x6c01b88ef1062) (w 0x342048009000a 0x1c403240118002 0x2b9414586c101d6 0x1c004803709f2)) (q (w 0x1a9200dc011001a 0x9e01980ed0186 0x1b409681371839 0x1406180710006) (w 0x1c01386c10012 0x23bc14580110002 0x6c01b88310896 0x92000c009001a))) (q (q (w 0x342001c0d708ca 0x157c35a400581be 0x416540098d56 0x260008008801b) (w 0x1f72008c3711135 0x1b3200dc5fb0002 0x10401f40258002 0x1603880df000a)) (q (w 0x113c143835d0f45 0x125c4cc8b4a804f 0x255c47383bd004e 0x1a72013c4ab1832) (w 0x3400383c5000a 0x47401340058002 0x1600286be804f 0xefc4b58b151399)))) (q (q (q (w 0x256c013805f075a 0x1403180010956 0xdc0068007078a 0x1b12002c6bb0002) (w 0x45398071028e 0x15ac4a38a84804f 0xa5c3fd88190b02 0x4c27c8b9d0016)) (q (w 0x23b43078a0b04a2 0x1c255802709f2 0x29cc33186bf14e6 0xf1400286bb0002) (w 0x40068037000e 0x1e2b08024800b 0x1af401289c1000a 0x1600083c50072))) (q (q (w 0x23b405e85570865 0x2e00084f90966 0x1601287710009 0x6a013c0010789) (w 0x1f0200dc2b1055a 0x26c40648695024a 0x59c59c801b04ba 0x6e002870b0956)) (q (w 0x1e7c0c181e7035d 0xe142738699066e 0xe2c1e785270036 0x10bc5d687bf06de) (w 0x157c03881ff0e16 0x6e0008005001e 0x59c12e8b530f51 0x3e2014c0050002))))) (q (q (q (q (w 0x174c217807110fe 0x154c20080188057 0x97412d82b1055a 0x1af4101802b0192) (w 0x5a40b38a391672 0xdc00d86bf000a 0x80c0024019804e 0x139c4e5402d8d7a)) (q (w 0xdbc1e786c910fe 0x10bc3df8071175a 0x6c00c802d0d7e 0x1b2c34e8027006e) (w 0x1aec03386c5004a 0x199c5d14019800e 0x4a406380bf079a 0x1c4c30f80688037))) (q (q (w 0x1dcc06381290036 0x1a7400c80250916 0x29cc00a4019804e 0xa2016c00f000a) (w 0x29f426786c71672 0x157436481670b86 0x34c01686bd0b2e 0x1aec0078005002a)) (q (w 0x1b2c36280250032 0x10ac00b4007800e 0xf1435f8007002f 0x1d44e040078002) (w 0x400286c50cda 0x6601280070d76 0x62014c00f0129 0x8400cc0250ac2)))) (q (q (q (w 0x1454d86ba805b 0xb42af86c30067 0x6400f8025000e 0x1a200cc001078a) (w 0x31c216861f0252 0x6401280270d3a 0x1c019800c8033 0x6cc363401f8032)) (q (w 0x3c000824f0d92 0x1c00c800d0aba 0x1e365801f004a 0xa241dd8c1b005d) (w 0xa5c14780c91242 0xac27c890916a2 0x1a74363842f129a 0x80c0078005040a))) (q (q (w 0x6600286c50046 0x6544158a8b00c1 0x1a042918a3d046a 0xeec5ea86410b7e) (w 0x24245a889210512 0x8c00c870f100e 0x1b1400682050a52 0x1aec0078001000a)) (q (w 0x85400a4019800e 0xeda00fc005001e 0x4002801f0062 0x1bbc10a8348803f) (w 0x7e0008005003e 0x242449080130021 0x282c27c8bb90c1e 0xa2c07686af0012))))))) (q (q (q (q (q (w 0xf4003820505c2 0x1f5a004c005001e 0xa3c299828903c6 0x22f449682df09f2) (w 0xb3c3628009003a 0xf41278007040a 0xf1400280010032 0x6c34e40098002)) (q (w 0x9c35f80250012 0x3c00a83b68013 0x1cb2008c001000a 0x93c10a847d1372) (w 0x22f410282df04fa 0x40028011007a 0x4e003801f001e 0xc435d40158012))) (q (q (w 0x1c245800d0033 0x6e00a8009000a 0x22e40f18ae7013d 0x24b416f82e104fa) (w 0x540008005040a 0x6c01e824f000e 0xf44ed82de8037 0xe0401886e908fa)) (q (w 0x122c00d870f100e 0x1c1028529002a 0x3c00280010012 0xe22004c001078a) (w 0x242400ac001001e 0x1436283bf040a 0x15e41d888b48037 0x1f402a8b1f09a2)))) (q (q (q (w 0x14dc378807709f6 0x81457b89b51212 0x140048007077e 0x1c362801b001e) (w 0x242400e401b8012 0x1c1df8205059e 0x6c12780050012 0x1cea009c0130d8a)) (q (w 0x100c2b182f11272 0x1ad4056872b085a 0x6e0008015078a 0x6a00ec4650051) (w 0x4c00a84f90cda 0x57c317401b800e 0xa5c60d87d70112 0x122c06a842d080e))) (q (q (w 0x14dc5a88b9d110a 0x2a7c10284f90512 0x7e34e8001000a 0x4c44a6828b0039) (w 0x7c351868f085a 0x13e41a18205110a 0x1c00d8037000a 0x41e280130012)) (q (w 0xe543eb8b508037 0x4f40b3815f173a 0x8141a48197032a 0x1400084f900ba) (w 0x122c00c4015802a 0x1c00d8015000a 0x7200ac0130012 0x81c145868b025a))))) (q (q (q (w 0xd0c10282e106b2 0x240038005007a 0x400a83c50026 0xf447480048027) (w 0x2600480150026 0x2435e40138042 0x274c1dd889a802b 0x1c27c89090512)) (q (w 0x6345154019800a 0x640fe81f30f52 0x34c46580090016 0x4c0008005000e) (w 0xdc00980110d8a 0x30c00a400b8d76 0x2c0008015878a 0x4c54d86f08017))) (q (q (w 0x1202007c00f000a 0xc8c00784f917ae 0x17411b83bf102e 0x14003801306ee) (w 0x28ac37740078002 0x2c008805d000e 0x400a80050026 0xc00b86f8800f)) (q (w 0x400383c50012 0x2a6c373400b800a 0x24009800b001a 0x1c1e28003000a) (w 0x400a80050002 0x1f2c012400187ea 0x2 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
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
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h10 h14 h15 h28 h44 h52 h58 h59 h60 h62 h64 h79 h122 h123 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1197,(R (R Z2166 u105 105) u122 122),Z3522⟩,⟨(R (R Z271 u5 5) u14 14),(R u21 Z1456 21),Z2409,Z3824⟩,⟨Z617,Z1730,(R u62 Z2770 62),Z4071⟩,⟨Z972,(R u101 Z1936 101),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z972⟩⟩,⟨⟨(R u65 Z68 65),Z1224,Z2251,Z3604⟩,⟨(R u1 Z420 1),(R u78 Z1532 78),Z2483,Z3923⟩,⟨(R (R Z799 u14 14) u15 15),Z1771,(R Z2830 u53 53),Z4123⟩,⟨Z1039,(R u101 Z1985 101),(R (R Z3313 u124 124) u126 126),Z1039⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3661⟩,⟨(R u78 Z502 78),(R Z1578 u15 15),Z2583,(R (R Z3970 u15 15) u79 79)⟩,⟨Z898,(R Z1814 u97 97),Z2902,Z898⟩,⟨(R u85 Z1103 85),Z2029,Z3373,(R u85 Z1103 85)⟩⟩,⟨⟨Z163,Z1421,(R u78 Z2362 78),Z3750⟩,⟨Z542,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2674,Z4042⟩,⟨Z942,Z1869,(R u123 (R u121 Z3038 121) 123),Z942⟩,⟨(R u21 Z1143 21),Z2055,Z3471,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1202,Z2170,Z3546⟩,⟨(R Z296 u69 69),(R u85 Z1487 85),(R Z2432 u79 79),Z3868⟩,⟨(R u78 Z654 78),(R Z1737 u33 33),(R (R Z2803 u117 117) u126 126),Z4103⟩,⟨Z990,(R u101 Z1941 101),Z3231,Z990⟩⟩,⟨⟨Z88,Z1228,Z2258,Z3611⟩,⟨(R u78 Z486 78),(R u78 Z1543 78),Z2487,Z3929⟩,⟨(R u78 Z816 78),Z1782,Z2859,Z4129⟩,⟨(R u21 Z1046 21),Z2009,Z3321,(R u21 Z1046 21)⟩⟩,⟨⟨Z150,(R (R Z1338 u89 89) u122 122),(R (R Z2325 u105 105) u125 125),Z3668⟩,⟨Z512,Z1584,(R (R Z2592 u113 113) u122 122),(R (R Z3974 u15 15) u79 79)⟩,⟨(R Z904 u17 17),Z1825,Z2909,(R Z904 u17 17)⟩,⟨(R u85 Z1108 85),Z2034,Z3424,(R u85 Z1108 85)⟩⟩,⟨⟨Z175,Z1426,(R u78 Z2373 78),Z3756⟩,⟨Z565,Z1655,Z2680,Z4053⟩,⟨Z946,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u62 (R u57 Z3106 57) 62),Z946⟩,⟨(R u85 Z1157 85),(R u57 Z2070 57),Z3489,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1213,Z2188,Z3557⟩,⟨(R Z374 u136 136),(R u62 Z1507 62),Z2444,Z3903⟩,⟨(R u78 Z721 78),Z1753,Z2812,Z4107⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1961 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1248 57),Z2267,Z3633⟩,⟨(R u78 Z492 78),Z1558,Z2547,Z3933⟩,⟨Z821,(R Z1789 u33 33),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4137⟩,⟨(R u85 Z1062 85),Z2019,Z3326,(R u85 Z1062 85)⟩⟩,⟨⟨Z155,Z1353,(R u62 Z2335 62),Z3694⟩,⟨Z521,Z1608,Z2607,Z4018⟩,⟨Z922,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u57 Z2924 57),Z922⟩,⟨Z1129,Z2044,Z3430,Z1129⟩⟩,⟨⟨Z179,Z1434,Z2387,Z3774⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1712,Z2692,Z4057⟩,⟨(R Z957 u17 17),(R u37 Z1906 37),(R u57 Z3118 57),(R Z957 u17 17)⟩,⟨Z1188,(R u57 Z2083 57),Z3498,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1219,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3599⟩,⟨Z401,(R u62 Z1518 62),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3910⟩,⟨Z795,(R Z1761 u97 97),Z2823,Z4115⟩,⟨Z1017,(R u37 Z1972 37),Z3300,Z1017⟩⟩,⟨⟨(R u65 Z117 65),Z1288,Z2276,Z3644⟩,⟨(R u78 Z498 78),Z1571,(R (R (R Z2562 u52 52) u58 58) u178 178),(R (R Z3964 u15 15) u79 79)⟩,⟨Z894,Z1798,Z2888,Z4150⟩,⟨(R u21 Z1080 21),Z2024,Z3352,(R u21 Z1080 21)⟩⟩,⟨⟨Z159,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u62 Z2346 62),Z3703⟩,⟨(R Z533 u15 15),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4035⟩,⟨(R Z930 u81 81),Z1865,(R u57 Z2928 57),(R Z930 u81 81)⟩,⟨(R u21 Z1133 21),Z2049,Z3447,(R u21 Z1133 21)⟩⟩,⟨⟨Z184,(R Z1445 u124 124),Z2399,Z3816⟩,⟨Z613,Z1726,(R u62 Z2764 62),Z4067⟩,⟨Z968,(R u37 Z1911 37),(R u62 Z3178 62),Z968⟩,⟨Z1193,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3506,Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1199,(R (R Z2167 u105 105) u122 122),Z3524⟩,⟨(R (R Z272 u5 5) u14 14),(R u21 Z1458 21),Z2411,Z3825⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1732,(R u62 Z2771 62),Z4072⟩,⟨(R Z983 u81 81),(R u101 Z1937 101),Z3211,(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z69 65),Z1225,Z2253,Z3606⟩,⟨(R u1 Z421 1),Z1537,Z2484,Z3924⟩,⟨(R (R Z801 u14 14) u15 15),Z1773,(R Z2832 u53 53),Z4124⟩,⟨Z1040,(R u101 Z1986 101),Z3317,Z1040⟩⟩,⟨⟨Z141,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R Z2299 u173 173),Z3663⟩,⟨(R u78 Z503 78),(R Z1579 u15 15),(R (R Z2588 u113 113) u122 122),(R (R Z3971 u15 15) u79 79)⟩,⟨Z899,Z1818,Z2904,Z899⟩,⟨(R u85 Z1104 85),Z2030,Z3378,(R u85 Z1104 85)⟩⟩,⟨⟨Z164,Z1422,Z2366,Z3752⟩,⟨Z546,Z1650,Z2676,Z4046⟩,⟨Z943,Z1870,(R u123 (R u121 Z3039 121) 123),Z943⟩,⟨(R u21 Z1144 21),Z2056,Z3473,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1203,Z2181,Z3547⟩,⟨(R (R Z326 u5 5) u15 15),Z1500,Z2435,Z3895⟩,⟨(R u78 Z698 78),Z1749,(R (R Z2804 u117 117) u126 126),Z4104⟩,⟨Z992,Z1958,(R (R (R Z3232 u59 59) u64 64) u191 191),Z992⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1239 57),Z2260,Z3612⟩,⟨Z488,Z1553,(R u57 Z2490 57),Z3930⟩,⟨(R u78 Z817 78),Z1785,Z2862,Z4132⟩,⟨(R u21 Z1050 21),Z2011,Z3322,(R u21 Z1050 21)⟩⟩,⟨⟨Z151,(R (R Z1339 u89 89) u122 122),Z2329,Z3670⟩,⟨Z515,Z1586,(R Z2593 u122 122),(R (R Z3977 u15 15) u79 79)⟩,⟨(R Z906 u17 17),Z1831,Z2910,(R Z906 u17 17)⟩,⟨(R u85 Z1109 85),Z2035,Z3425,(R u85 Z1109 85)⟩⟩,⟨⟨Z176,Z1428,Z2382,Z3765⟩,⟨Z570,Z1656,Z2685,Z4054⟩,⟨Z953,(R u101 Z1889 101),(R u62 (R u57 Z3111 57) 62),Z953⟩,⟨(R u85 Z1167 85),(R u57 Z2074 57),Z3491,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1215,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3560⟩,⟨(R Z377 u136 136),Z1511,Z2450,Z3906⟩,⟨(R u78 Z723 78),Z1755,Z2813,Z4110⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1969 37),(R Z3261 u125 125),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1251 57),(R Z2270 u124 124),Z3635⟩,⟨Z495,Z1560,Z2548,Z3936⟩,⟨Z822,(R Z1791 u33 33),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4140⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2020,Z3327,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z156,Z1355,Z2340,Z3696⟩,⟨Z522,Z1609,Z2610,Z4019⟩,⟨Z923,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u57 Z2925 57),Z923⟩,⟨(R u21 Z1130 21),Z2045,Z3441,(R u21 Z1130 21)⟩⟩,⟨⟨Z181,Z1437,Z2388,Z3810⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1723,(R Z2695 u124 124),Z4058⟩,⟨(R Z959 u17 17),(R u37 Z1907 37),(R u57 Z3124 57),(R Z959 u17 17)⟩,⟨Z1189,(R Z2086 u33 33),Z3500,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1221,(R u123 Z2215 123),Z3601⟩,⟨Z405,(R Z1521 u14 14),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3911⟩,⟨Z796,(R Z1763 u97 97),Z2824,Z4116⟩,⟨Z1027,(R u37 Z1973 37),Z3310,Z1027⟩⟩,⟨⟨(R u65 Z118 65),Z1293,(R u37 Z2278 37),Z3645⟩,⟨Z499,(R Z1574 u15 15),(R (R (R Z2563 u52 52) u58 58) u178 178),(R (R Z3965 u15 15) u79 79)⟩,⟨Z895,Z1799,Z2890,Z4153⟩,⟨(R u21 Z1081 21),Z2025,Z3353,(R u21 Z1081 21)⟩⟩,⟨⟨Z160,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2351 u14 14),Z3742⟩,⟨(R Z534 u15 15),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4038⟩,⟨(R Z932 u81 81),Z1866,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z932 u81 81)⟩,⟨(R u21 Z1140 21),Z2051,Z3449,(R u21 Z1140 21)⟩⟩,⟨⟨Z185,Z1447,(R Z2404 u15 15),Z3817⟩,⟨Z614,Z1727,(R u62 Z2767 62),Z4068⟩,⟨Z969,(R u37 Z1913 37),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z969⟩,⟨Z1194,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3517,Z1194⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1200,(R (R Z2168 u105 105) u122 122),Z3525⟩,⟨(R u78 Z284 78),(R u21 Z1461 21),Z2413,Z3854⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1734 u33 33),(R Z2776 u53 53),Z4075⟩,⟨(R Z988 u81 81),(R u101 Z1938 101),Z3226,(R Z988 u81 81)⟩⟩,⟨⟨(R u65 Z70 65),Z1226,Z2254,Z3608⟩,⟨(R (R Z429 u10 10) u137 137),(R u78 Z1538 78),Z2485,Z3925⟩,⟨(R u78 Z814 78),Z1774,Z2838,Z4125⟩,⟨Z1041,(R u101 Z1988 101),Z3318,Z1041⟩⟩,⟨⟨Z148,(R (R Z1336 u89 89) u122 122),(R u101 Z2304 101),Z3665⟩,⟨(R u78 Z504 78),Z1580,(R (R Z2589 u113 113) u122 122),(R (R Z3972 u15 15) u79 79)⟩,⟨Z901,Z1819,Z2906,Z901⟩,⟨(R u85 Z1106 85),Z2031,Z3388,(R u85 Z1106 85)⟩⟩,⟨⟨Z173,Z1423,(R u78 Z2368 78),Z3754⟩,⟨Z547,Z1653,Z2677,Z4049⟩,⟨Z944,(R u37 Z1875 37),(R u123 (R u121 Z3040 121) 123),Z944⟩,⟨(R Z1154 u151 151),Z2061,Z3475,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1205,Z2183,Z3550⟩,⟨Z353,Z1501,Z2437,(R (R Z3897 u15 15) u79 79)⟩,⟨(R u78 Z713 78),Z1750,Z2806,Z4105⟩,⟨Z995,(R u37 Z1959 37),(R (R (R Z3233 u59 59) u64 64) u191 191),Z995⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1242 57),Z2262,Z3613⟩,⟨Z489,Z1554,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3931⟩,⟨(R u78 Z818 78),(R Z1787 u33 33),Z2863,Z4133⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2016,Z3323,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z152,(R Z1340 u122 122),Z2330,Z3689⟩,⟨Z516,Z1588,Z2594,(R (R Z3980 u15 15) u79 79)⟩,⟨(R Z908 u17 17),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2911,(R Z908 u17 17)⟩,⟨(R u85 Z1111 85),Z2042,Z3427,(R u85 Z1111 85)⟩⟩,⟨⟨Z177,Z1431,Z2383,Z3769⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1657,Z2686,Z4055⟩,⟨Z954,(R u101 Z1891 101),(R u62 (R u57 Z3112 57) 62),Z954⟩,⟨Z1182,(R u57 Z2076 57),Z3495,Z1182⟩⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),Z1216,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3561⟩,⟨Z399,(R u62 Z1513 62),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3908⟩,⟨Z777,Z1758,Z2814,Z4113⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1970 37),Z3298,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1254 57),(R Z2272 u124 124),Z3639⟩,⟨(R u78 Z496 78),Z1562,Z2551,Z3939⟩,⟨Z823,Z1796,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4144⟩,⟨(R u21 Z1077 21),Z2022,Z3328,(R u21 Z1077 21)⟩⟩,⟨⟨Z157,Z1358,(R u62 Z2341 62),Z3697⟩,⟨Z528,Z1614,Z2613,Z4025⟩,⟨Z924,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u57 Z2926 57),Z924⟩,⟨(R u21 Z1131 21),Z2046,Z3443,(R u21 Z1131 21)⟩⟩,⟨⟨Z182,(R Z1442 u124 124),Z2390,Z3811⟩,⟨Z600,Z1724,(R Z2698 u124 124),Z4061⟩,⟨(R Z962 u17 17),(R u37 Z1908 37),(R u62 Z3166 62),(R Z962 u17 17)⟩,⟨Z1191,Z2117,Z3501,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1222,(R Z2218 u105 105),Z3602⟩,⟨Z406,Z1527,Z2464,(R (R Z3919 u15 15) u79 79)⟩,⟨Z797,Z1765,Z2825,Z4117⟩,⟨Z1037,(R u37 Z1974 37),(R (R Z3311 u124 124) u126 126),Z1037⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2281 37),Z3649⟩,⟨Z500,(R Z1576 u15 15),(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R Z3966 u15 15) u79 79)⟩,⟨Z896,Z1800,Z2899,Z4164⟩,⟨(R u21 Z1083 21),Z2026,Z3357,(R u21 Z1083 21)⟩⟩,⟨⟨Z161,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2356,Z3747⟩,⟨(R Z538 u15 15),(R (R Z1630 u64 64) u160 160),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4039⟩,⟨Z936,Z1867,(R u123 (R u121 Z3036 121) 123),Z936⟩,⟨(R u21 Z1141 21),Z2052,Z3469,(R u21 Z1141 21)⟩⟩,⟨⟨Z186,(R u21 Z1449 21),(R Z2406 u15 15),Z3820⟩,⟨Z615,Z1728,(R u62 Z2768 62),Z4069⟩,⟨Z970,(R u101 Z1932 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z970⟩,⟨Z1195,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3519,Z1195⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1201,(R Z2169 u122 122),Z3545⟩,⟨(R u78 Z287 78),(R Z1470 u157 157),Z2416,Z3866⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1735 u33 33),Z2792,Z4078⟩,⟨Z989,(R u101 Z1939 101),Z3227,Z989⟩⟩,⟨⟨(R u65 Z71 65),Z1227,Z2256,Z3610⟩,⟨(R u65 Z434 65),(R u78 Z1540 78),Z2486,Z3928⟩,⟨(R u78 Z815 78),Z1775,Z2840,Z4126⟩,⟨(R u21 Z1044 21),(R u101 Z1997 101),Z3319,(R u21 Z1044 21)⟩⟩,⟨⟨Z149,(R (R Z1337 u89 89) u122 122),(R u101 Z2317 101),Z3666⟩,⟨Z505,Z1583,(R (R Z2591 u113 113) u122 122),(R (R Z3973 u15 15) u79 79)⟩,⟨Z903,Z1822,Z2908,Z903⟩,⟨(R u85 Z1107 85),Z2033,Z3422,(R u85 Z1107 85)⟩⟩,⟨⟨Z174,Z1425,(R u78 Z2370 78),Z3755⟩,⟨Z548,Z1654,Z2679,Z4050⟩,⟨Z945,(R u37 Z1879 37),(R u123 (R u121 Z3041 121) 123),Z945⟩,⟨(R u85 Z1156 85),(R u57 Z2067 57),Z3488,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1206,Z2185,Z3551⟩,⟨Z373,(R u62 Z1504 62),Z2439,Z3902⟩,⟨(R u78 Z720 78),Z1752,Z2811,Z4106⟩,⟨Z1001,(R u37 Z1960 37),(R (R (R Z3234 u59 59) u64 64) u191 191),Z1001⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1245 57),Z2264,Z3632⟩,⟨(R u78 Z491 78),Z1557,Z2541,Z3932⟩,⟨(R u78 Z819 78),(R Z1788 u33 33),Z2875,Z4134⟩,⟨(R u85 Z1060 85),Z2017,Z3325,(R u85 Z1060 85)⟩⟩,⟨⟨Z154,Z1341,(R u62 Z2332 62),Z3690⟩,⟨Z520,Z1606,Z2606,Z4017⟩,⟨Z920,(R (R Z1840 u44 44) u164 164),(R u57 Z2923 57),Z920⟩,⟨(R u85 Z1112 85),Z2043,Z3428,(R u85 Z1112 85)⟩⟩,⟨⟨Z178,Z1432,Z2385,Z3773⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1658,Z2689,Z4056⟩,⟨Z956,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3117 57),Z956⟩,⟨Z1187,(R u57 Z2080 57),Z3496,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1217,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3598⟩,⟨Z400,(R u62 Z1515 62),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3909⟩,⟨Z794,(R Z1760 u97 97),Z2815,Z4114⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1971 37),Z3299,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1256 u17 17),(R Z2274 u124 124),Z3641⟩,⟨(R u78 Z497 78),Z1566,Z2560,(R (R Z3963 u15 15) u79 79)⟩,⟨Z883,Z1797,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4147⟩,⟨(R u21 Z1078 21),Z2023,Z3351,(R u21 Z1078 21)⟩⟩,⟨⟨Z158,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u62 Z2343 62),Z3701⟩,⟨Z532,Z1620,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4034⟩,⟨Z929,Z1849,(R u57 Z2927 57),Z929⟩,⟨(R u21 Z1132 21),Z2048,Z3446,(R u21 Z1132 21)⟩⟩,⟨⟨Z183,(R Z1444 u124 124),Z2394,Z3813⟩,⟨Z612,Z1725,Z2753,Z4064⟩,⟨Z967,(R u37 Z1910 37),(R u62 Z3168 62),Z967⟩,⟨Z1192,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3505,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1223,Z2250,Z3603⟩,⟨(R u1 Z417 1),(R u78 Z1529 78),Z2482,Z3922⟩,⟨(R (R Z798 u14 14) u15 15),Z1770,(R Z2829 u53 53),Z4120⟩,⟨Z1038,(R Z1983 u167 167),(R (R Z3312 u124 124) u126 126),Z1038⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3651⟩,⟨Z501,(R Z1577 u15 15),(R (R (R Z2567 u52 52) u58 58) u178 178),(R (R Z3969 u15 15) u79 79)⟩,⟨Z897,Z1801,Z2901,Z897⟩,⟨(R u21 Z1085 21),Z2028,Z3359,(R u21 Z1085 21)⟩⟩,⟨⟨Z162,(R Z1388 u89 89),(R u78 Z2359 78),Z3749⟩,⟨Z541,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2643 u113 113),Z4041⟩,⟨Z941,Z1868,(R u123 (R u121 Z3037 121) 123),Z941⟩,⟨(R u21 Z1142 21),Z2054,Z3470,(R u21 Z1142 21)⟩⟩,⟨⟨Z187,(R u21 Z1452 21),(R Z2408 u15 15),Z3823⟩,⟨Z616,Z1729,Z2769,Z4070⟩,⟨Z971,(R u101 Z1934 101),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z971⟩,⟨Z1196,(R (R Z2164 u105 105) u122 122),Z3521,Z1196⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
