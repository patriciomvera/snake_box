import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211631) (lf 57349) (lf 57349)) (lf 483373) (lf 1679437) (lf 132506789388489)) (node (node (lf 110511187370119) (lf 105565330604086) (lf 110511187370119) (lf 110511187370119)) (lf 132503030849681) (lf 132506252353741) (lf 1007699)) (node (lf 5704458245) (lf 12685107355) (lf 1008925627771322520) (lf 141304291786976)) (node (lf 15101075617) (lf 117111747289221) (lf 53332488618016) (lf 3178801))) (node (node (node (lf 11074084997) (lf 117657408552976) (lf 11074084997) (lf 11074084997)) (lf 3984766962290204639244) (lf 8707854109071898083468) (lf 13429734148748914294828)) (node (node (lf 1207006482650996740) (lf 139650862661696) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 3959873587) (lf 5839151123) (lf 1126035161941164210)) (node (lf 10256777044238822162438) (lf 12953559227) (lf 14698569883) (lf 3227913)) (node (lf 125905692598437) (lf 12027736546106405347334) (lf 1859683) (lf 3350935))) (node (node (node (lf 11208302727) (lf 131951596797976) (lf 11208302727) (lf 11208302727)) (lf 11879702695) (lf 14966972615) (lf 13503584177088541343790)) (node (node (lf 44533509398537) (lf 126458199326806) (lf 44533509398537) (lf 44533509398537)) (lf 12685058213) (lf 120960776315090) (lf 16846119099)) (node (lf 17593863946248) (lf 35738221944865) (lf 15101305045) (lf 3277079)) (node (lf 56627600613383) (lf 1035945575865442438) (lf 128108474179749) (lf 3260747))) (node (node (node (lf 40133315338245) (lf 105564391079976) (lf 40133315338245) (lf 40133315338245)) (lf 62125695688721) (lf 53331750395921) (lf 62129856946257)) (node (lf 7674638256168252833928) (lf 12953510057) (lf 9076770979996205891734) (lf 8523726942)) (node (lf 120958896783500) (lf 55531042054213) (lf 140202833862875) (lf 3227941)) (node (lf 1035927981531652230) (lf 119311039013061) (lf 131407277777095) (lf 3244383)))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (lf 1532077) (lf 6241755205) (lf 1049465172316979368)) (node (node (lf 110510650499205) (lf 123157516910646) (lf 110510650499205) (lf 110510650499205)) (lf 132504104607917) (lf 123709085524113) (lf 679987)) (node (lf 1243039678253383684) (lf 12550824091) (lf 8255152219) (lf 3162371)) (node (lf 1008911880453030032) (lf 1026932878649892996) (lf 141302345490641) (lf 3309873))) (node (node (node (lf 13221798021) (lf 139647641436176) (lf 13221798021) (lf 13221798021)) (lf 11611185293) (lf 7449747535) (lf 130307497500845)) (node (node (lf 13758505101) (lf 125357748158536) (lf 13758505101) (lf 13758505101)) (lf 12282405043) (lf 14295916691) (lf 16577781975)) (node (lf 118207768879239) (lf 12953559213) (lf 53332555817045) (lf 3244301)) (node (lf 99517413499013) (lf 127007486189767) (lf 15436906723) (lf 3260741))) (node (node (node (lf 13355835527) (lf 1490998) (lf 13355835527) (lf 13355835527)) (lf 12819226791) (lf 14966972559) (lf 132507192058031)) (node (node (lf 2951695233922430500872) (lf 126458870415456) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 3691397158) (lf 1761367) (lf 8255152189)) (node (lf 972865490711134344) (lf 35738154827808) (lf 1826911) (lf 3195163)) (node (lf 10846928735012546469894) (lf 44535120453641) (lf 1044961022799544484) (lf 3211601))) (node (node (node (lf 22541666230281) (lf 123156577386536) (lf 22541666230281) (lf 22541666230281)) (lf 35737416605713) (lf 62128917192721) (lf 62129789829168)) (node (lf 679955) (lf 12953493657) (lf 119311441764553) (lf 140204578824383)) (node (lf 53328528744465) (lf 46734412128261) (lf 140202699612375) (lf 3162407)) (node (lf 26940786663433) (lf 8560226109437932765320) (lf 9076870068535266394310) (lf 3342687)))) (node (node (node (node (lf 73733) (lf 3219847) (lf 73733) (lf 73733)) (lf 3288703013) (lf 14832771277) (lf 7584194661)) (node (node (lf 92919001391241) (lf 139650191573046) (lf 92919001391241) (lf 92919001391241)) (lf 132504104607889) (lf 8855378520966094717072) (lf 2023635)) (node (lf 47830433718291) (lf 35738222026805) (lf 6376087579) (lf 3252619)) (node (lf 29139809902597) (lf 56630151028807) (lf 141302345441489) (lf 3227955))) (node (node (node (lf 2617319431) (lf 100065759117336) (lf 2617319431) (lf 2617319431)) (lf 8707709976289488437388) (lf 7449862223) (lf 69826572574823)) (node (node (lf 1216014783430647814) (lf 117661971955796) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12282388627) (lf 981902380739747986) (lf 1040507)) (node (lf 819738705199775878) (lf 140200686117051) (lf 6510321749) (lf 3195157)) (node (lf 810742502202318980) (lf 127007083520135) (lf 55531981545509) (lf 3211591))) (node (node (node (lf 7305658333200028598407) (lf 1753174) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040583343) (lf 53331750412361) (lf 140203773452463)) (node (node (lf 114909770817679) (lf 131956697071716) (lf 114909770817679) (lf 114909770817679)) (lf 12819292327) (lf 51682885648454) (lf 8188035132)) (node (lf 12550627475) (lf 12953460897) (lf 69825498701911) (lf 3326235)) (node (lf 127005875314855) (lf 43985364631560) (lf 61029808365639) (lf 3342673))) (node (node (node (lf 79790579942186610048679940) (lf 109963242962996) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 62125695639569) (lf 132505178595529) (lf 141303419347121)) (node (lf 12013723795) (lf 105565331554456) (lf 119311441666201) (lf 9445881521099733975230)) (node (lf 1297089471455625232) (lf 11953940565911115702276) (lf 1843297) (lf 3309863)) (node (lf 26391030841352) (lf 647245) (lf 9076870068535266164902) (lf 3309923)))) (node (node (node (node (lf 303109) (lf 98965710602256) (lf 303109) (lf 303109)) (lf 3020201997) (lf 15906480325) (lf 7584194605)) (node (node (lf 7379454317793297612932) (lf 123158187999296) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1466419) (lf 5839167571) (lf 2056371)) (node (lf 47832446984211) (lf 4362575925) (lf 14832853147) (lf 3326211)) (node (lf 10773132750418941878276) (lf 56629748359175) (lf 9445746397716005191840) (lf 3195197))) (node (node (node (lf 4764917767) (lf 117657945423896) (lf 4764917767) (lf 4764917767)) (lf 7449485359) (lf 14027448519) (lf 69826572574767)) (node (node (lf 113261375783055) (lf 131955623329876) (lf 113261375783055) (lf 113261375783055)) (lf 3557187621) (lf 6241820741) (lf 8523833403)) (node (lf 2214797335) (lf 140200551866551) (lf 123709890978005) (lf 3326229)) (node (lf 25841275035655) (lf 127008023044231) (lf 55531914428452) (lf 3342663))) (node (node (node (lf 40133315338247) (lf 1966192) (lf 40133315338247) (lf 40133315338247)) (lf 35737416622121) (lf 53331750395977) (lf 1080995317645164718)) (node (node (lf 7674566190327676371080) (lf 139654083887216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 9076653868811560468630) (lf 119311441649815) (lf 69827243663455)) (node (lf 103364831690892) (lf 1613893) (lf 12913153249393756520526) (lf 3293473)) (node (lf 127005338427527) (lf 119311039013063) (lf 60480052543558) (lf 3244381))) (node (node (node (lf 84122371432583) (lf 125356405981236) (lf 84122371432583) (lf 84122371432583)) (lf 91882494649641645491191824) (lf 132505178595473) (lf 9445818464107209818288)) (node (lf 3556974611) (lf 4094124083) (lf 123709622395033) (lf 141304358904033)) (node (lf 12953329817) (lf 125908377215173) (lf 53332555735073) (lf 3244331)) (node (lf 97318121808009) (lf 1695949) (lf 128108608659625) (lf 3244397))))) (node (node (node (node (node (lf 155653) (lf 3244399) (lf 155653) (lf 155653)) (lf 483375) (lf 5436448837) (lf 132506789388457)) (node (node (lf 110512261111943) (lf 109963377180726) (lf 110512261111943) (lf 110512261111943)) (lf 97318390276241) (lf 123709085556881) (lf 1007667)) (node (lf 5704687641) (lf 16845873339) (lf 1794139) (lf 141304291786944)) (node (lf 123705863905425) (lf 125907840311429) (lf 141302345490653) (lf 3211569))) (node (node (node (lf 13221568645) (lf 123154966773776) (lf 13221568645) (lf 13221568645)) (lf 11879686309) (lf 1695823) (lf 132507057823949)) (node (node (lf 1207006484530044932) (lf 116561655005256) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 3691405331) (lf 12470404365078758055954) (lf 17114783975)) (node (lf 100615582834835) (lf 12685107381) (lf 16846119067) (lf 3293449)) (node (lf 99517145063557) (lf 12027736550504451858438) (lf 6913040483) (lf 3178821))) (node (node (node (lf 13355786375) (lf 139648178307096) (lf 13355786375) (lf 13355786375)) (lf 12819243183) (lf 16040714439) (lf 13503584176538181550126)) (node (node (lf 44533509529617) (lf 131955757547606) (lf 44533509529617) (lf 44533509529617)) (lf 103366241173668) (lf 118761551708356) (lf 139654822838458)) (node (lf 10805780631) (lf 4362567728) (lf 15101305037) (lf 3293463)) (node (lf 30239724199943) (lf 1646665) (lf 130307497435301) (lf 3293515))) (node (node (node (lf 22541666164741) (lf 109962437656616) (lf 22541666164741) (lf 22541666164741)) (lf 35737416605737) (lf 62128917192777) (lf 62129856946225)) (node (lf 1204243) (lf 12953510041) (lf 9076798002144061472918) (lf 141304358887647)) (node (lf 120958896832652) (lf 46734143692805) (lf 123710025162959) (lf 3260709)) (node (lf 1384489) (lf 119310502109321) (lf 131407277777063) (lf 3277151)))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (lf 1532079) (lf 7315497029) (lf 1080992019110232232)) (node (node (lf 92919001325701) (lf 125356540198966) (lf 92919001325701) (lf 92919001325701)) (lf 132503030833297) (lf 132505178546321) (lf 67076786634802)) (node (lf 1243039680132431876) (lf 16845856923) (lf 6241869851) (lf 3187075)) (node (lf 1351717) (lf 1026937276964839556) (lf 141302345490593) (lf 3326257))) (node (node (node (lf 882795696314450053) (lf 1245208) (lf 882795696314450053) (lf 882795696314450053)) (lf 15906218149) (lf 6375989319) (lf 131957301805228)) (node (node (lf 13758472325) (lf 126457259802696) (lf 13758472325) (lf 13758472325)) (lf 12550840499) (lf 14698602707) (lf 16577781943)) (node (lf 118209782161559) (lf 12685058221) (lf 6510321755) (lf 3260685)) (node (lf 125906229502117) (lf 113812943986823) (lf 1876069) (lf 3293509))) (node (node (node (lf 11208417415) (lf 1572928) (lf 11208417415) (lf 11208417415)) (lf 11745419407) (lf 16040714383) (lf 140203907735759)) (node (node (lf 2951695242168969052172) (lf 131956428636256) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 3691397142) (lf 52232641470535) (lf 7315628093)) (node (lf 1269787) (lf 12953575613) (lf 53332690034775) (lf 3244315)) (node (lf 10847144907794660253702) (lf 43985364631620) (lf 1062975421309026468) (lf 3244369))) (node (node (node (lf 40133852274697) (lf 126455112319016) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446957) (lf 101553901283135817486237712) (lf 508967238280806448)) (node (lf 1812127763) (lf 12148088985) (lf 119311441764505) (lf 140203773386943)) (node (lf 53330676293657) (lf 55531042021381) (lf 140202699579599) (lf 3211559)) (node (lf 26940786647049) (lf 8560262138234951729288) (lf 9076870068535266394278) (lf 3162467)))) (node (node (node (node (lf 2483101701) (lf 83572547584016) (lf 2483101701) (lf 2483101701)) (lf 4094042157) (lf 15906513101) (lf 62129722662989)) (node (node (lf 110511187435657) (lf 109964048269376) (lf 110511187435657) (lf 110511187435657)) (lf 8855301943827497320616) (lf 8855446076609906933904) (lf 2023603)) (node (lf 30238247673863) (lf 4362575931) (lf 4501428942933745877018) (lf 3260675)) (node (lf 55528894308389) (lf 43435608825863) (lf 123709622460577) (lf 3277107))) (node (node (node (lf 4764803079) (lf 105563317338136) (lf 4764803079) (lf 4764803079)) (lf 1433647) (lf 6375989263) (lf 62129856897103)) (node (node (lf 96216999387271) (lf 123159530176596) (lf 96216999387271) (lf 96216999387271)) (lf 12550824083) (lf 1744981) (lf 1007707)) (node (lf 963853893275631750) (lf 106115691372719) (lf 6510321741) (lf 3227925)) (node (lf 1026915284316102788) (lf 127008023109831) (lf 59930162274341) (lf 3227975))) (node (node (node (lf 1122313) (lf 1835104) (lf 1122313) (lf 1122313)) (lf 16040452239) (lf 62127843434569) (lf 131407143362735)) (node (node (lf 114910844559501) (lf 139653278580836) (lf 114910844559501) (lf 114910844559501)) (lf 12819292311) (lf 51682885648406) (lf 67077457805372)) (node (lf 14698111123) (lf 17248559281) (lf 69825498701903) (lf 3178785)) (node (lf 127004935774343) (lf 43985364615176) (lf 61029808365607) (lf 3162451))) (node (node (node (lf 79791760533807327459983364) (lf 116560312827956) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62126769446929) (lf 114912858284177) (lf 9445818464107210014928)) (node (lf 14161207443) (lf 100067639099544) (lf 123709622493385) (lf 9445881521099197104318)) (node (lf 1297089473536073752) (lf 117111747322053) (lf 53332690051153) (lf 3326247)) (node (lf 26391030824968) (lf 745549) (lf 9076870067985174806694) (lf 3342691)))) (node (node (node (node (lf 565253) (lf 100065222246416) (lf 565253) (lf 565253)) (lf 7315234853) (lf 13758931085) (lf 62129722466349)) (node (node (lf 7379454317793767399558) (lf 125357211287616) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 3691421747) (lf 6107603027) (lf 1859795)) (node (lf 47832446984199) (lf 4362575917) (lf 14967070931) (lf 3350935)) (node (lf 10773348923201055662084) (lf 56630687948871) (lf 9445746397716005126304) (lf 3244349))) (node (node (node (lf 4765048839) (lf 123155503644696) (lf 4765048839) (lf 4765048839)) (lf 3154436111) (lf 14966989007) (lf 69826438291535)) (node (node (lf 113261375774854) (lf 139652204838996) (lf 113261375774854) (lf 113261375774854)) (lf 4094074917) (lf 50583239802948) (lf 8255135803)) (node (lf 1677910025) (lf 140200551833775) (lf 15101305051) (lf 3162391)) (node (lf 56628003282983) (lf 963883583378350214) (lf 59380406452260) (lf 3162443))) (node (node (node (lf 22541666164743) (lf 2080894) (lf 22541666164743) (lf 22541666164743)) (lf 26941189333009) (lf 62127843418185) (lf 1144046262788145326)) (node (lf 7674638247921714299016) (lf 12953510069) (lf 9076798002144061571270) (lf 69827176546398)) (node (lf 120957017735308) (lf 46734412161093) (lf 12913288357932669026382) (lf 3326241)) (node (lf 127005875298439) (lf 128107668906183) (lf 60480052543526) (lf 3293533))) (node (node (node (lf 92918464454791) (lf 126455917625396) (lf 92918464454791) (lf 92918464454791)) (lf 132503030849705) (lf 123709085556937) (lf 9445818464106941382832)) (node (lf 5704458259) (lf 8254890043) (lf 1008925627905638600) (lf 141304358904001)) (node (lf 15100813465) (lf 117111478853765) (lf 53332622934096) (lf 3260715)) (node (lf 15637749897) (lf 1794253) (lf 132506789404873) (lf 3309933))))) (node (node (node (node (node (lf 155655) (lf 3260783) (lf 155655) (lf 155655)) (lf 163831125229612) (lf 6241787981) (lf 128108474212521)) (node (node (lf 84122371432581) (lf 116560447045686) (lf 84122371432581) (lf 84122371432581)) (lf 132503030833321) (lf 132505178579089) (lf 811091)) (node (lf 5704687621) (lf 12819325083) (lf 6376104027) (lf 141304291655872)) (node (lf 123708011454617) (lf 125908377182341) (lf 123710025212065) (lf 3244337))) (node (node (node (lf 11074117765) (lf 126453501706256) (lf 11074117765) (lf 11074117765)) (lf 15906250925) (lf 5436465223) (lf 132507057823917)) (node (node (lf 9731940485) (lf 117661166649416) (lf 9731940485) (lf 9731940485)) (lf 3959840787) (lf 14430150867) (lf 17114783959)) (node (lf 118207768879251) (lf 106115557138605) (lf 9224371956933029675162) (lf 3326217)) (node (lf 125906229469349) (lf 12027736550504854511622) (lf 194620404039779) (lf 3195205))) (node (node (node (lf 10134610055) (lf 1376296) (lf 10134610055) (lf 10134610055)) (lf 11879702671) (lf 13893165199) (lf 140203907735783)) (node (node (lf 1771031555610981269512) (lf 139652339056726) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 1499191) (lf 120960574963908) (lf 8255283293)) (node (lf 14563942553) (lf 4362567712) (lf 14832804045) (lf 3326231)) (node (lf 56628540203047) (lf 44535120453701) (lf 1062977070778040516) (lf 3342667))) (node (node (node (lf 40133852209157) (lf 116559507521576) (lf 40133852209157) (lf 40133852209157)) (lf 26941055115281) (lf 53331750363153) (lf 62129722499121)) (node (lf 188435) (lf 12282306713) (lf 9076798001593970114710) (lf 141304358756543)) (node (lf 1318945) (lf 55530236715013) (lf 140202833862871) (lf 3309861)) (node (lf 26940786663461) (lf 8560262142083443769540) (lf 128108608413863) (lf 3293535)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 12483674284) (lf 7315628109) (lf 1080992018976014504)) (node (node (lf 110511187370117) (lf 126456051843126) (lf 110511187370117) (lf 110511187370117)) (lf 132504104607913) (lf 132506252353681) (lf 2056439)) (node (lf 1237015) (lf 9224227824150620029082) (lf 6376087635) (lf 3195139)) (node (lf 29140078370853) (lf 1630279) (lf 123709890961617) (lf 3162419))) (node (node (node (lf 1105927) (lf 92369177608216) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 7449731143) (lf 130307430383788)) (node (node (lf 13758734477) (lf 131954818023496) (lf 13758734477) (lf 13758734477)) (lf 12148170899) (lf 14430134419) (lf 16577650871)) (node (lf 118209782145171) (lf 864795044787683500) (lf 6241869909) (lf 3211535)) (node (lf 125905692565637) (lf 127008023060679) (lf 59930162520133) (lf 3342661))) (node (node (node (lf 13355901063) (lf 1638472) (lf 13355901063) (lf 13355901063)) (lf 16040452263) (lf 8781650092566125265038) (lf 140203907735727)) (node (node (lf 2951695242168969035784) (lf 139653010145376) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 30239925518358) (lf 52232641470487) (lf 8188166236)) (node (lf 155035032051730) (lf 17248559295) (lf 69825498701915) (lf 3277083)) (node (lf 10847144912193109417990) (lf 360328107062231048) (lf 1062977070777794724) (lf 3260753))) (node (node (node (lf 40134926016521) (lf 131952670539816) (lf 40134926016521) (lf 40134926016521)) (lf 35737416572945) (lf 101553901350691461298487312) (lf 62129789599792)) (node (lf 3422740499) (lf 12953395353) (lf 123709622509769) (lf 9445881521099734106334)) (node (lf 53330676293649) (lf 11953868503918762827780) (lf 1008928926708973774) (lf 3227943)) (node (lf 26391030841380) (lf 8560262142083443769480) (lf 8781695141208057757862) (lf 3195235)))) (node (node (node (node (lf 4630585349) (lf 1179664) (lf 4630585349) (lf 4630585349)) (lf 7315267629) (lf 14027432077) (lf 62129722662957)) (node (node (lf 110512261177481) (lf 116561118134336) (lf 110512261177481) (lf 110512261177481)) (lf 8855301943827497287824) (lf 8855446076609772716176) (lf 2056419)) (node (lf 47830433718279) (lf 4094124085) (lf 14967087323) (lf 3293443)) (node (lf 55528088969221) (lf 56630687899719) (lf 9445746397716005191888) (lf 3309875))) (node (node (node (lf 1543626759) (lf 109961363914776) (lf 1543626759) (lf 1543626759)) (lf 3288719399) (lf 7449731087) (lf 62129856897071)) (node (node (lf 113809185431687) (lf 125358553464916) (lf 113809185431687) (lf 113809185431687)) (lf 1482805) (lf 6241820755) (lf 1007675)) (node (lf 963870385950048390) (lf 140200686117047) (lf 6241820749) (lf 3277077)) (node (lf 1368103) (lf 118211393151111) (lf 59380406698052) (lf 3260743))) (node (node (node (lf 13745036271623) (lf 1867876) (lf 13745036271623) (lf 13745036271623)) (lf 8781505959783715618958) (lf 62128917192783) (lf 140203773255855)) (node (node (lf 97317584773257) (lf 131956831289446) (lf 97317584773257) (lf 97317584773257)) (lf 12282290327) (lf 47834259308566) (lf 7248511036)) (node (lf 119859250946194) (lf 17248559265) (lf 69825364451415) (lf 3211553)) (node (lf 100617059360903) (lf 114912455614661) (lf 56631493189671) (lf 3277139))) (node (node (node (lf 79791760605864921497911300) (lf 117659824472116) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 91880723694654925561987088) (lf 132506252353743) (lf 9445818464107210014896)) (node (lf 14161240211) (lf 105565331456152) (lf 123709622493337) (lf 9445881518900173848766)) (node (lf 1297089473536073744) (lf 125907840344261) (lf 53332690051105) (lf 3162411)) (node (lf 11879653543) (lf 745551) (lf 132506789404901) (lf 3178861)))) (node (node (node (node (lf 4630814725) (lf 105562780467216) (lf 4630814725) (lf 4630814725)) (lf 4094009357) (lf 15906611405) (lf 7315693645)) (node (node (lf 7379454317793767399556) (lf 126456722931776) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 3959857203) (lf 5704933395) (lf 1859763)) (node (lf 10256632912558071889926) (lf 4094074925) (lf 16846151899) (lf 3178761)) (node (lf 10773348927599370608644) (lf 56630687883271) (lf 9445746397715736690848) (lf 3277117))) (node (node (node (lf 9597689991) (lf 125354526933016) (lf 9597689991) (lf 9597689991)) (lf 7449468967) (lf 16040730831) (lf 69826438291503)) (node (node (lf 1187857) (lf 123159664394326) (lf 1187857) (lf 1187857)) (lf 32988906012708) (lf 121510599237843) (lf 17114816731)) (node (lf 18143619768329) (lf 864796144299327662) (lf 14832853205) (lf 3211543)) (node (lf 30239321546759) (lf 1035941177416278150) (lf 130307497681061) (lf 3195211))) (node (node (node (lf 40133852209159) (lf 98967321215016) (lf 40133852209159) (lf 40133852209159)) (lf 62125695688745) (lf 44535388905489) (lf 1144045712428351662)) (node (lf 7674638256168252850316) (lf 12282405033) (lf 8191327264458147414166) (lf 8523825262)) (node (lf 120958896832666) (lf 55530505183301) (lf 12913288357382577635406) (lf 3178789)) (node (lf 819750800968704134) (lf 119310502125705) (lf 56631426072614) (lf 3162463))) (node (node (node (lf 110510650499207) (lf 131953475846196) (lf 110510650499207) (lf 110510650499207)) (lf 106114751783057) (lf 132505178579145) (lf 9445818463007429755056)) (node (lf 5704687635) (lf 549472143847866394) (lf 977398781112287384) (lf 141304358772929)) (node (lf 12953329809) (lf 125907571875973) (lf 53332622934048) (lf 3309867)) (node (lf 8560081976655523119240) (lf 1794255) (lf 132506789404841) (lf 3342701))))) (node (node (node (node (node (lf 141838207991812) (lf 3285391) (lf 141838207991812) (lf 141838207991812)) (lf 1433773) (lf 7315529805) (lf 132506789159081)) (node (node (lf 92918464454789) (lf 117659958689846) (lf 92918464454789) (lf 92918464454789)) (lf 106114751766673) (lf 132506252353737) (lf 811059)) (node (lf 1243022086067339268) (lf 16845889723) (lf 6241869907) (lf 141303352131776)) (node (lf 123708011454609) (lf 954875284611965060) (lf 123710025179297) (lf 3260721))) (node (node (node (lf 13221601413) (lf 131951059927056) (lf 13221601413) (lf 13221601413)) (lf 12684992677) (lf 6376005711) (lf 132507057627309)) (node (node (lf 11611021453) (lf 123158724870216) (lf 11611021453) (lf 11611021453)) (lf 11289668611578937106450) (lf 14698586323) (lf 17114783927)) (node (lf 100615582834823) (lf 12953559221) (lf 1810525) (lf 3178765)) (node (lf 125905424130181) (lf 118211393167559) (lf 15504023779) (lf 3227973))) (node (node (node (lf 11208351879) (lf 1474612) (lf 11208351879) (lf 11208351879)) (lf 16040468655) (lf 16040845519) (lf 132507192058063)) (node (node (lf 2951623176328392572936) (lf 125359358771296) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 30239992635415) (lf 120960776315076) (lf 8255283261)) (node (lf 14563877001) (lf 4362469408) (lf 1008927827197329612) (lf 3162395)) (node (lf 56628540137479) (lf 40136939708425) (lf 1062977070778040484) (lf 3178833))) (node (node (node (lf 40134925950981) (lf 117659019165736) (lf 40134925950981) (lf 40134925950981)) (lf 62125695672361) (lf 62127843385361) (lf 62129789829200)) (node (lf 417811) (lf 12953493673) (lf 123709622509781) (lf 140204578824415)) (node (lf 35736342700049) (lf 55531042086981) (lf 140202833862863) (lf 3326245)) (node (lf 22542605918217) (lf 7969930299079227113608) (lf 131407143297191) (lf 3318163)))) (node (node (node (node (lf 9798992004) (lf 3187075) (lf 9798992004) (lf 9798992004)) (lf 1417261) (lf 14027432133) (lf 1941613)) (node (node (lf 110512261111941) (lf 131953610063926) (lf 110512261111941) (lf 110512261111941)) (lf 132503030800529) (lf 8855446076609906966728) (lf 2023651)) (node (lf 30238247673875) (lf 1548349) (lf 8255168603) (lf 3227907)) (node (lf 55528357437477) (lf 47834058006599) (lf 141302345474265) (lf 3195187))) (node (node (node (lf 1543577607) (lf 98966247473176) (lf 1543577607) (lf 1543577607)) (lf 15906218125) (lf 5302181903) (lf 1957999)) (node (node (lf 918828891648401540) (lf 139651399532616) (lf 918828891648401540) (lf 918828891648401540)) (lf 12550856883) (lf 14698569875) (lf 2056315)) (node (lf 118209782145159) (lf 106115691405495) (lf 53332555767885) (lf 3178773)) (node (lf 125906229436549) (lf 118210990497927) (lf 59930162520101) (lf 3162439))) (node (node (node (lf 13356032135) (lf 1736788) (lf 13356032135) (lf 13356032135)) (lf 12819226767) (lf 1712209) (lf 140203773452495)) (node (node (lf 88520417992841) (lf 126459138850916) (lf 88520417992841) (lf 88520417992841)) (lf 3691298838) (lf 52232641372183) (lf 8188166204)) (node (lf 155037179535378) (lf 141300197744801) (lf 53332690001999) (lf 3293467)) (node (lf 127005338443943) (lf 40136872591368) (lf 1892455) (lf 3293521))) (node (node (node (lf 40134926082057) (lf 100067638165556) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446953) (lf 123709085573321) (lf 62129655382064)) (node (lf 10403111059) (lf 105565331554472) (lf 123709622509721) (lf 9445881521099734106302)) (node (lf 1297071879269580816) (lf 11953940561512800755716) (lf 1144037465621479630) (lf 3260711)) (node (lf 22542538801160) (lf 8560262142083443753096) (lf 9076843046387410583718) (lf 3228003)))) (node (node (node (node (lf 106501) (lf 92368640737296) (lf 106501) (lf 106501)) (lf 4094009381) (lf 14832738501) (lf 7584194637)) (node (node (lf 110512261243017) (lf 117660629778496) (lf 110512261243017) (lf 110512261243017)) (lf 8855301943827363070096) (lf 1728595) (lf 2056403)) (node (lf 47832447000599) (lf 35738221977645) (lf 16846135515) (lf 3318163)) (node (lf 55528894341157) (lf 47833655336967) (lf 8302034753247350751392) (lf 3178813))) (node (node (node (lf 2617434119) (lf 116558433779736) (lf 2617434119) (lf 2617434119)) (lf 3288719375) (lf 4058707078566841466894) (lf 69826572574799)) (node (node (lf 113811198713999) (lf 126458065109076) (lf 113811198713999) (lf 113811198713999)) (lf 4094074931) (lf 5704933445) (lf 8523833435)) (node (lf 1253401) (lf 140200686117039) (lf 12839366271999406669900) (lf 3293461)) (node (lf 30239724216359) (lf 127007486173319) (lf 59380406698020) (lf 3293511))) (node (node (node (lf 22541129293831) (lf 1884262) (lf 22541129293831) (lf 22541129293831)) (lf 1450033) (lf 53331750412305) (lf 1144046262788341966)) (node (node (lf 6493974569610265067656) (lf 139653412798566) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 105015642742935) (lf 51682885550102) (lf 2089087)) (node (lf 12684894349) (lf 9445602264933595480224) (lf 69825364418639) (lf 3244321)) (node (lf 127005875364007) (lf 119310502125765) (lf 61029808136231) (lf 3178845))) (node (node (node (lf 79791760605869319544422404) (lf 123157382692916) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 91882494582086001678942224) (lf 123709085573265) (lf 8892402629997261095088)) (node (lf 945853788618670227) (lf 105565197238424) (lf 119311307448473) (lf 9408965512754617893054)) (node (lf 10805780625) (lf 112713432342661) (lf 53332689952801) (lf 3195179)) (node (lf 11879653541) (lf 181425459019852) (lf 128108608659657) (lf 3195245)))) (node (node (node (node (lf 9463472261) (lf 109960827043856) (lf 9463472261) (lf 9463472261)) (lf 7315365933) (lf 15906480269) (lf 7315693613)) (node (node (lf 1155085) (lf 131954281152576) (lf 1155085) (lf 1155085)) (lf 3557187603) (lf 6107619411) (lf 1728691)) (node (lf 10256777027746147745798) (lf 11658630518499585720364) (lf 14967070875) (lf 3211529)) (node (lf 99517413531813) (lf 12027664488512367419398) (lf 9445746396616225063072) (lf 3326269))) (node (node (node (lf 10134560903) (lf 126454038577176) (lf 10134560903) (lf 10134560903)) (lf 495422350444249102) (lf 14027448463) (lf 13503521126143398363182)) (node (node (lf 26940249612297) (lf 125358687682646) (lf 26940249612297) (lf 26940249612297)) (lf 12148170917) (lf 990910679573217476) (lf 17114816699)) (node (lf 2214797321) (lf 1581121) (lf 123709890928845) (lf 3227927)) (node (lf 56628540153895) (lf 1035945575462789254) (lf 130307766132901) (lf 3244363))) (node (node (node (lf 40134925950983) (lf 100066832859176) (lf 40134925950983) (lf 40134925950983)) (lf 62126769446959) (lf 62128917192781) (lf 1974385)) (node (lf 7674638256168252850312) (lf 12282405017) (lf 9076798002144061571222) (lf 8523825246)) (node (lf 990895282853200012) (lf 42336097181701) (lf 123710025195735) (lf 3195173)) (node (lf 1035923583082487942) (lf 128106595147913) (lf 60480052314150) (lf 3211615))) (node (node (node (lf 92919001325703) (lf 139650057355316) (lf 92919001325703) (lf 92919001325703)) (lf 132504104607919) (lf 114912724066449) (lf 1007715)) (node (lf 3556974597) (lf 12819341499) (lf 1008925627905540248) (lf 141303419248833)) (node (lf 15100813457) (lf 125908377247941) (lf 53332622835744) (lf 3326251)) (node (lf 385069) (lf 14631420108) (lf 128108608430249) (lf 3162479))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134246dc39509a1 0xffa46ec39b0a9e 0x1ac436f48df8ad2 0x238e24c84d291c3) (w 0x239636686810975 0xcc619883370419 0x2ba473c6810dbd 0x15ac26d48e98836)) (q (w 0x1a1c16648eb8d4a 0xe5426b48ed8bba 0x23c60db82c891df 0x1d743bc819b040a) (w 0x1c24387870b0e22 0x18c436e48f3800e 0x1a4434b86ec91eb 0x58c180815491ef))) (q (q (w 0x1a0c16548f982b6 0x23f634484d291f7 0x137a47fc29b0595 0x1ac436849018d4a) (w 0x137434884e29207 0x138e2b183a709bb 0x1dba482c37b0985 0xba4430476f900e)) (q (w 0x168c2ec490785d6 0x242e40887bc9213 0x1662486c18510a5 0x13dc459490f8dfa) (w 0x13d44514911914e 0x22f2488c91109f2 0x2292489c8a709e2 0x244e48984ef09f2)))) (q (q (q (w 0x16e248ac3af00a1 0x181444d49178d0a 0x171248cc8611126 0xeb42f7491b8c0a) (w 0x247e1d684e0923b 0x1b6a490c6b10db5 0x20ca491c4d10d02 0x241e483882d05ce)) (q (w 0x1b72492c373097d 0xebc26e49278d62 0x1d22495c5651253 0x5e442547499022) (w 0x24be39e811e925b 0x212c498c2ed1089 0x8ee11d82c89267 0x167a49ac373098d))) (q (q (w 0x1c5c3a14937890e 0x1d0e318866c8e2f 0xfdc3be87e70f85 0x19341064939840a) (w 0x10bc21a89229277 0x248e1d7800e886b 0x1dfe102871b0efd 0x16e249ec4a50981)) (q (w 0x203439f493f8d0e 0x2174172886e8e7f 0xbac16f885e9283 0x103c1f649419282) (w 0x1c6c3a2494387d6 0xdcc2a284c68e8b 0x251e19c820c928b 0x13124a4c6111079))))) (q (q (q (q (w 0x6941bc82c30d3e 0x25362d185b89297 0x253e0bd81791131 0x522494c55f1251) (w 0x1adc36f495182f6 0x1df63be820492a7 0x19724aac6310dc1 0x105c1ff49578886)) (q (w 0x12bc0a9852492b3 0x239e47384d292b7 0x25760948125001d 0x257e0938123001d) (w 0xd224b0c0930291 0xde42e4496384e6 0x259e36086a092cb 0x25a61fb890b1001))) (q (q (w 0x62c0f6496b8c7e 0x25be34186de92db 0x1b440949718592 0x25d6406870e92e7) (w 0x18aa4bbc0070ef2 0x25e62e285c90456 0x1efa4bdc5270989 0x25d61fb800712ea)) (q (w 0x1efa4bec29b0579 0x19fc2db497f901a 0x260e2a884d09303 0x3624c2c29b0591) (w 0x64c2dc49878152 0x1c6638d87189313 0x16d238dc2ad01ed 0x1a824c5c4bb0d0a)))) (q (q (q (w 0x64c0f6498d855e 0x264635886cc931f 0x264e44d83611125 0x26564458611111d) (w 0xffa4cbc4630b01 0x19ec33a84390c4e 0x19ec11286729333 0x2676339862d1337)) (q (w 0xd224cfc6bf0419 0x45c26b49a18632 0x269630c86ce9347 0x12ea4d3c10d0281) (w 0x183c36649a986c2 0x1c4438780069357 0x92412083568e1f 0x26b618786d08e23))) (q (q (w 0x26be45486111159 0x259a4d8c0690281 0x1bc1e749678956 0x26d63bf880a9367) (w 0x26de44583611105 0x8324dcc40b0d99 0x118c1e849bb839e 0x8124dfc06f137b)) (q (w 0x11942c0497792ee 0x270e23183ca9383 0xb223bcc7790409 0x19fc2da49c58d0e) (w 0x1efe3df83f6938f 0x272619583230419 0x12ec4e5c6810da1 0x273e1b083ca939b)))))) (q (q (q (q (q (w 0xb0a4e8c0a502c5 0x1ac40b49d38532 0x14bc25d49d580de 0x1c2c384800693af) (w 0x1c2e08684d68e13 0x5024ecc3590975 0x25b42e449db8226 0x277614d82cc92db)) (q (w 0xb324efc5270981 0x17224f0c4d50d12 0x1a2426a49e3870a 0x279e30886cc93cb) (w 0x3724f4c19303dd 0x1a0c36849eb814e 0x1d1e407874693db 0x131a4f7c28b01b9))) (q (q (w 0x1bc4f449f1870a 0x12a415886a093e7 0x37c054848e93eb 0x362247c17701ae) (w 0x129426f49f7810a 0xc2c18486a093f3 0x186418e86ce8613 0xfdc48587de93f7)) (q (w 0x27da4fec55d1217 0xc0419649f7814a 0xcb613683488603 0x131a4ffc61110a9) (w 0x12942614a0186b2 0x19ec20986749407 0x281e12580ba940b 0x1762504c06f03e1)))) (q (q (q (w 0x283626a8a0b8d0a 0x832507c6310db5 0x4ca508c32f0666 0x58a509c00b0012) (w 0x19441064a15814e 0x28662b184da942f 0x286e255855f09b5 0x1ab409684ad09c1)) (q (w 0x1bc034881e943b 0xc84194820c943f 0x28862d185da8643 0x1e963e488110f49) (w 0x24e2511c4430cb5 0x1772512c63b0c7a 0x169c2f54a278d0a 0x28ae33f85d89453))) (q (q (w 0x1672516c47b0b3d 0x158c2ce4a2f88ea 0x14ec2cc4a3188ea 0x18443674a338abe) (w 0x28de1c685f2946b 0x131a51cc6110b75 0x119c1e94a3b8a4e 0x168c1ca85dc947b)) (q (w 0x290651384d4947f 0x1342521c4e713f1 0x772513c395144e 0xb5e12482d70096) (w 0x17ba522c39509a9 0x1a543774a478086 0xf4a524c6a30be6 0x1c640034a4b86b2))))) (q (q (q (q (w 0x29362b284dc8e33 0xf4a527c2250b95 0x119c3374a5180da 0x295624480de94a7) (w 0xfb24a3c33b128d 0x15944804a578762 0x2c00481349203 0x296e318866894b3)) (q (w 0x2976137826d104d 0x58a52fc3030d41 0x168c2ee4a61804a 0x29964cf86ee94c7) (w 0x299e46a82711049 0x29a624385fb07d9 0x29ae020804701ad 0x29b64568271103d))) (q (q (w 0x1712537c6310bbd 0x17a2538c62306ea 0x9c444f4a738b4e 0x29a253bc81d14eb) (w 0x19344cf4a698762 0x1e9a53cc6f50de2 0xdbc4bfc3f712fe 0x1bcc34686f494f7)) (q (w 0x9411481b28de7 0x23a601388e88deb 0x138a503c047140d 0x13ac50144e389da) (w 0x24ae276892a94fb 0x10d24fbc17713ed 0x1c5400344358aae 0x1c3638680068e2b)))) (q (q (q (w 0x812003c713000d 0x1ddc10247138eea 0x8163bd82048eeb 0xa9a3bbc791054d) (w 0x1e3c153477b8f26 0x1e463ca82a68f1f 0xfda153c78d054d 0x1ef41fb478d8f76)) (q (w 0x1e563e083f68f27 0xfda3ddc7c307ed 0x1f5425143f78f8a 0x128e3e984a28f7b) (w 0x16923e0c7ef0b49 0x1fb42d247c38fe6 0x1f4e3f885a48f8b 0x1cea2d2c7eb0b49))) (q (q (w 0x203c3b4473b901e 0x1ebe40787ae8ed3 0x1ffa3eac80f0fb9 0x203c38947dd901e) (w 0xa9e40782a68e27 0x128a3c6c80f0f19 0x203c2d244a3901e 0x1cc640887308b4b)) (q (w 0x1e623afc8110ebd 0x20443fb47999022 0x1c36408870c8fd7 0x1e3a3bac8110ee9) (w 0x20443c9478f9022 0x1f1640887c48f27 0x1cca390c80d0e41 0x20343b04733901a))))))) (q (q (q (q (q (q (w 0x1db6406876c8ec3 0x1eca3d3c80d0f4d 0x20343bb47b3901a 0x1f0640687c08eef) (w 0x20123b1c8070ec5 0x201c3d447ed900e 0x1cae403872a8f53 0x1ed23c3c8070f0d)) (q (w 0x201c3e647b5900e 0x1e40380068f9b 0x1e52102c8070409 0x1f9c3914795900e) (w 0x1cde3f387368e47 0x1d623a7c7e70e9d 0x1f9c3d547598fce 0x1ede3f387b68f57))) (q (q (w 0x1f6a3e7c7e70f9d 0x1f9c3f247db8fce 0x1c563f387148fcb 0x1d9a3ddc7e70f75) (w 0x1e843a847678f42 0x1dce3d087728ea3 0x1ce2392c7a10e49 0x1e843cf47398f42)) (q (w 0x1d6e3d0875a8f3f 0x16ea3c5c7a10f15 0x24fc15e47a18326 0x159c1ff47e78326) (w 0x1fc60408a688fdf 0x1804243837d07dd 0x1fde35585ee8fe7 0x120433947ff83a2)))) (q (q (q (w 0x15843f748058c46 0x9cc3088a52900f 0x8542058938901b 0x1c3a407c5b70b72) (w 0x135c2508811872e 0x9cc1a3493f89a6 0x159c23a859494d3 0x2a06254800e94ff)) (q (w 0x2a0e138806903e5 0x1312542c1930579 0x1a0c5424a8786b2 0x18bc36e4a89946a) (w 0x2a3614c82ca9517 0x35a547c16b132d 0x1b32121c243049e 0x25d2548c5b70cfe))) (q (q (w 0xf4a549c49d0936 0x117c2c04a9588c6 0x6ec0e08976952f 0xa1c13e820c9533) (w 0x7cc02980e084fb 0xa1e0f1818b0dea 0x176a54dc10f0e1d 0x2a762d18631037e)) (q (w 0xfda4a9c54d12a5 0x53a54fc45508be 0x6fc51040eb81d6 0x1c3a081209543) (w 0x2a9615089769547 0x1d02553c26f0691 0xdc5514aa9800e 0x5040f8810101f6))))) (q (q (q (q (w 0x2ab616d88489557 0xb0a557c1390595 0x7cc0c58139151a 0x2ac654984ba951b) (w 0x40407d81130e31 0x16c38c4ab38282 0x3ec5598ab580c6 0xa8408782ca956f)) (q (w 0x6f40db877f0e32 0x7cc0f88195031e 0x2aee15182ca9573 0x2ad455c4abd821e) (w 0x16b43454ab5957a 0x2afe0a782fc9573 0x12ea560c1b70ef1 0x15342be4ac38a52))) (q (q (w 0x7340f64ac58a52 0x212419a885a958f 0x2b2e0aa81589593 0x212a566c6890595) (w 0xd1c4254acf82d6 0x2a5e2978a9695a3 0x16d42db819506d9 0x2b562a486de95a7)) (q (w 0x177256bc2a90585 0xe9c4754ad9837e 0x7cc2d9866e95b7 0x2b76037846307a6) (w 0x1c6256fc6830591 0x2b8e1678ae1837a 0x2b96037836107a5 0x199a573c1bd0599)))) (q (q (q (w 0x11cc0704ae98c1e 0x2bae052808907fe 0x212a576c17d1029 0x44c54d4aef84de) (w 0x42a578c2cd1537 0x7bc0ca8af10546 0x1bc0a04af38e66 0x16041ac897a95eb)) (q (w 0x2bde037846307a6 0x16d257cc6310ccd 0x14c42c04afb8c22 0x2bfe3588a3495fb) (w 0x1c4c580c797063d 0x1b5436682fb1607 0x2c1e3088531160b 0x2c2615a82db1116))) (q (q (w 0x1acc17d877f153d 0x2c2e36a86cd0b02 0x2c3630885311521 0x9bc12e82671611) (w 0x2c2416d88849613 0x1a0c09c82cc9613 0x2c3430881e50d9a 0x2a7a587c8550a62)) (q (w 0x160433286cd0d66 0x2c3e5878ab70a62 0x7ac0f28af30ef1 0x2bce33f86b50b6e) (w 0x2c265848b0f109d 0x2c2444d8b071129 0xad4137825d04ce 0xbec3c68b00960f)))))) (q (q (q (q (q (w 0x1b3422a845f0d66 0x18440c7866f0daa 0x2154580c531161a 0xa843be4b09856a) (w 0x10c42bf4b0f836e 0x2c4654f83f70cda 0x2c2619f8b071611 0x19fc359897f15a5)) (q (w 0x2c4e470864292ff 0x7b40c7831f0406 0x1aa41d685f3036a 0x2b4c2d085a3116e) (w 0x1e4c3cf87a31002 0x14ac2b98a9f0f1a 0x18bc4bf8a350d9a 0x19a4451845508be))) (q (q (w 0x22d43088add0cde 0x2c1c15a833f1612 0x5ac580889a916b 0x2c561a38b009613) (w 0x2c2615a8b0910aa 0x225458bc16b068d 0x22d658388b51612 0xf4c1878ad71105)) (q (w 0x19fc0c581eb146a 0x13a41ac85b50b76 0x184425284c1098a 0x106c013838895af) (w 0x13a4583c163098a 0xc3c0b284a5127a 0x2b5c2598af3146a 0x184458285270af2)))) (q (q (q (w 0xad4137825d04ce 0x2c1c0be8a6c95af 0xc3c25284c109d2 0x197c536c97f146a) (w 0x1302579c6110966 0x12944498b0989d2 0x199c2188a6c9633 0x14cc259865f0afe)) (q (w 0x184458585271632 0x29b6137825d04ce 0x11541378af31631 0x2c2c293853314da) (w 0x12943088ad715ee 0x27f2536c26704ba 0x2b5e48186d10d66 0x2152579c6dd13f9))) (q (q (w 0xdb2536c8b514da 0x2bde0f985bb00c6 0x2c4c1018347063d 0x2b4c2d18af7031e) (w 0x1e4c3cf87a31002 0x15e42b98b110f1a 0x25fc51a86cd0a56 0x19bc334845508be)) (q (w 0x1a2a3cfc61115ba 0x1ad4368497f8542 0x2b7638a876495a7 0x1e7c42a4af7833a) (w 0x2c4635286f69617 0x22d42598a6d1615 0x2cc06f48b5856a 0x83400783e107c6))))) (q (q (q (q (w 0xab458384c1098a 0x29c161869f0556 0x5f40b186f5014a 0x149c29888b1064e) (w 0x99c4108897160a 0x95c138826f04ba 0x22fc30881e3056a 0x2c540b58b008167)) (q (w 0x22d445f80b30f3e 0x8e436e40b3856a 0xf8e11c86e087c3 0x1e7e36e862f0cf1) (w 0xbd245ac7930f91 0x7ba536c2c30552 0x2c0602d8141006e 0xb3a585c8b508d5))) (q (q (w 0x2b7c1f04b138272 0x1c4c3c04b15846a 0x16ea58dc2791633 0x7941644b1d8036) (w 0x1aa41d684da963f 0x2c8e1d383fe9643 0x1eb2592c2a10591 0x2c9e00d836d0e32)) (q (w 0x2ca6384872f0215 0x2cae25284e909bd 0x2cb60a081e90599 0x274a58ec1951639) (w 0x1c643dc49d38316 0x2cc634385dc965f 0x2cce097812d001d 0x9e43c5c78b07ed)))) (q (q (q (w 0x1b341f082130c3a 0x1ac4481854d0aa6 0x2cde556884a966b 0x8d41674b3982d6) (w 0x2cf617c868a9677 0x85458d82f9155d 0x2a443418b1e967f 0x2cfc3684b1f8d9a)) (q (w 0x2cfe10a8b1b0d6a 0x65418f870f0f35 0x44c34181ef0da2 0x2af416782c9027a) (w 0x85459f8203046a 0x5ac0b48b39163e 0x24e259fc2b5163f 0xf8459a8b418626))) (q (q (w 0x160421389030426 0x1ac4366861d0a9a 0x16bc2ee863e9687 0x2c0401b803915e6) (w 0x1a40a080fb0242 0x1e543a083e11686 0x18742a687bb1012 0x160421386b10d9a)) (q (w 0x160421383f7156e 0x1ac4366861d0a9a 0x484000810a968b 0x1e543978741168f) (w 0x1a40a080e50f1a 0x160421382b51686 0x1ac4366861d0a9a 0xf845a04b43968a)))))))) (q (q (q (q (q (q (q (w 0x1a2a5a0c2130d62 0x2bcc150863f0b46 0x1ef43dd88091272 0x1a40a080e50f2a) (w 0x2d145a18b41166a 0x1b341f082130c3a 0x2cc35889030a9a 0x11aa579c581084e)) (q (w 0x157430e849b1352 0x1ad43ea87cf0d9a 0x9e458d87810f12 0x84c36a4b35884e) (w 0x11aa5a1c61f1683 0x12ec3ce83610f9a 0x27f456b849b063e 0x262a3e6c581084e))) (q (q (w 0x1f325a2c61d06ce 0x16045a18b350406 0x1f3c23547cd968a 0xc4c25d877d06c2) (w 0x109c4fe8ad70936 0x2d261898ad2966b 0x1f3412c8b350b01 0x1a2a3e6cb451686)) (q (w 0x2c040f78aa3058e 0x126c25d85b30b5a 0x3ec4fe8b050d66 0x9b412d81410202) (w 0x2d0c5a287cd00d2 0xe923e6c581084e 0xd9409089b31542 0x504072810b0002)))) (q (q (q (w 0x18742358b3580de 0x1f743e786cd0c82 0x1ad4398873b0f5e 0x2c6c3c187810f12) (w 0x16042138b4304f2 0x220c59588848e63 0x1f243c7868a8e77 0x2a8c01c89b308d6)) (q (w 0x3940ca85b30b5e 0x1e3e15a814103de 0x11ac3e48799063d 0xe944d947dd80de) (w 0x1c643e587b908d6 0x16cc0898aa10e1e 0x7bc3c7810f032a 0x143436687dd0282))) (q (q (w 0xad44fe8ad70d66 0x1b323c7c581084e 0x1f7630e8403138e 0x80c11c82350f1d) (w 0x1f745a182b50e62 0x2cd2398cb3f0b02 0x1f3c405846b0c82 0x1dfc39b87170f6e)) (q (w 0x16043ee84270efa 0x1e94235478f9692 0x1cc412c878e8f4b 0x1cc659f8b43056a) (w 0x2caa2d7c5af0d15 0x1e3e45788d70d52 0x1e3c3528b2b1099 0x14344fe478f909e))))) (q (q (q (q (w 0xbe43c785a30d16 0x4342a486b50da2 0x1e5c18f8ad68f1f 0x50415a878f0e26) (w 0x1a4136846504b6 0x2bcc3e687dd0e62 0xad459f8581084e 0x15f2398cb430166)) (q (w 0x2cc15a8731163e 0x1e3e01c85dc8e63 0x1f3611c82351441 0x1762510c5a30b6d) (w 0x1e3a56bc42b0862 0x1c3c3c2478f806e 0x2c7e201836c95e7 0x16d259ac6450cf5))) (q (q (w 0x10342dd4b3f8b46 0xb6c4254b438812 0x2d3635c86de9697 0x1c32584c4a51611) (w 0x2c9a5a7c113021e 0x2d3c1664b518972 0x2c6c13c82a10f06 0x2d4e20685b4969f)) (q (w 0x16e25aac6450de5 0x1a1c151806f16a2 0x2d0c5808b2d0282 0x2d5e1d685e8965b) (w 0x1e3a5acc6450bf6 0x12942624b5b8b46 0x2d7e03783d096bb 0x7343b887170241)))) (q (q (q (w 0x6c090c5b90b46 0x1b6a5b0c0e51652 0x2d8e2a9857f0852 0x2d9630f82130d9d) (w 0xd125b3c78d0e5d 0x16cc1e94b698d96 0xc7c21b86cf0746 0x1a0c3ce87b907ee)) (q (w 0xb2408980070e32 0x8dc59d87cd157a 0x2ce45a782030472 0xad40b485790aea) (w 0x7ac108852b0a66 0x1e3211bc19503ca 0x16ba1d1c0c708ae 0x271c36745af8d8a))) (q (q (w 0xdb45b5c5af169f 0x2dbe22883d096db 0x1e34153831f16da 0x28c1d182790406) (w 0x1ea439587870f36 0x44c01c80350946 0x2ca439787350e66 0x8dc0a080e50216)) (q (w 0x14c42958533056a 0xd60ca81eb0422 0x8de4268b09109d 0x1e32153c5270a62) (w 0xe415383d108a2 0x3940858b290e5e 0x65401a816b0282 0x14ac29982b503d6)))))) (q (q (q (q (q (w 0x39459440358a62 0x1cae014800e8747 0x7ba3d4c6cb0b75 0xc031801b0242) (w 0x2c0429882b50746 0x1bc153412182d6 0x4860b581210282 0xe8c00d8b690b75)) (q (w 0x9645808121165a 0xd429882b502d6 0x8da090c0b30e62 0xad41d142a780de) (w 0x9e43b687849613 0x8d42d18215039a 0x6c0f785b90b76 0x7ba584cb0900c6))) (q (q (w 0x2c24034825b16c2 0xa9c0a04b09856a 0x2c2659c8b011612 0xbf43c18749029d) (w 0x8543658b1b04f2 0x16ec11a82c70cfe 0x18c00d81ef0b72 0xf4a5b0c10f0746)) (q (w 0xe8c00d823708ca 0x2c045968b6100d2 0x149c298852b056a 0x187c4c08b649603) (w 0x2c6c15082ca965b 0x5a459681391676 0xd40908b091602 0x2cc39885270a62)))) (q (q (q (w 0x4860eb82d8806b 0x2152398c05b13b5 0x640f74035806a 0x2c2610a8b409603) (w 0x1bc437b86450e0d 0x65403181f29683 0x1294274891e80c7 0x50401b83a296c3)) (q (w 0x18c1538b6583e2 0x2dc62938b6d856a 0x2dc25b9c18b03e5 0x19142f84b71806a) (w 0x1bec1ab4b758d4a 0x2de613f820c96ef 0x213a5b8c53116e1 0x8dc1e9835916ba))) (q (q (w 0x2dc42938579054e 0xd45b642378a62 0x2db62a484dc854f 0x43c44886a50e75) (w 0x15243c9870d0a9a 0x1c3c3e5473b821a 0x16c034846b01f6 0x100c203898a8f97)) (q (w 0x2db61c68b6c96e3 0x16cc3664b7b821a 0x2a4c3df84bb0a1e 0x7c407d80370e1e) (w 0x4043e5814103e6 0x16042be8b71084e 0xa9c11b80350166 0x12ec01b8a9296fb))))) (q (q (q (q (w 0x2dc4228814103e2 0x1bc1b0810107a6 0xd41538b7d16ff 0x2ad43dc42a7846e) (w 0xf3c1e98451074a 0x6dc0de8b050b66 0x63c0f8816b037e 0x206a55ac06f03e6)) (q (w 0x2ab25bec88f0522 0x1b7a5c0c2b5156a 0x1a245574b838aa6 0x2c142d984bb170b) (w 0x7cc0c781f1036e 0x4fc5468aac970f 0xd41538acf064e 0x2a3601a8ad0854f))) (q (q (w 0x1e9658f84030f49 0x1572568c06f16c9 0x157648186d10d66 0x1c341018abd0399) (w 0x16e430f85a3063e 0x1e6403181ed1522 0x1cec1678aac963f 0x18c15a8b1f03ce)) (q (w 0x157416d805b067e 0x1f243e387690faa 0x18c03487a508d6 0x16043ee857d084e) (w 0x79c15a8b6483cf 0x1ae436e41e780c6 0x2a3456881e68abb 0xd405982b500c6)))) (q (q (q (w 0x2b6c1ff41e7846e 0x1e9632285f28e77 0x6dc05880a30189 0x1a40f981f1031e) (w 0x1c24235872d0e4e 0x1cc407d87d10e1a 0x2aaa062c101156e 0x2dc421380c50f96)) (q (w 0x2dfc08085810afa 0x79c11b80350166 0x79e20e83fe818b 0x312140c2810419) (w 0xb6c5be4727959e 0x2134274873a8f8f 0x14f42a2885b094a 0xad45568ab5109e))) (q (q (w 0x4fc5c38b388e77 0xa9c11b82b50e76 0xd439380c502d6 0xffc05a80de8e77) (w 0xb0c156800f00fa 0xd4c2458aeb050e 0x14f42a2884d102a 0xa443cf40b58e02)) (q (w 0x216442688150916 0x1ac4366860f016a 0x5a40b285710dae 0x4fc5c38aac816b) (w 0x2d40b582b5109e 0x1c9c39d8b81064e 0x2cc11b82a7018a 0x239201ac855006a))))))) (q (q (q (q (q (q (w 0x1882059c403080e 0x87c05ac7bb0ff6 0x8de20380b4818b 0x19f2143c80b0c7d) (w 0xc6c4bb42a78c1e 0x1c9e298857c8e03 0x17aa39dc6b30da1 0xd123cfc5fb0c8a)) (q (w 0x98c3be47c98626 0x75c2f547cb84b2 0xd442847d58c92 0x139434d85e8806b) (w 0x2a362fd83ad0c8a 0x1bda555c50109bd 0x17a416b8ab58d2a 0x1aa43228b75151a))) (q (q (w 0x4bc2704ad1875a 0x1bc2575c6ad075e 0x12942724b1f928e 0x2d965a689389673) (w 0xb2a5bac49b0975 0xcc453c4b7d92de 0xcc45324b7f8df6 0x299637d828904fe)) (q (w 0x7ba5c0c365079d 0x17ec5684b87837e 0x2a8421685dc95a3 0x28125c4c1bf0b46) (w 0x191453285fb0c8a 0x125c25d4b8b8df6 0x13a42528b20971b 0x2e3e1c684dc9643)))) (q (q (q (w 0x2e462fd83ad07d9 0x130426184170711 0x4c25cac00b1727 0x2e5e26f84db009a) (w 0x256626089590985 0x2e662a9854d0f75 0x2e6e2a9854d0f7d 0x19ba561c49b1585)) (q (w 0x110c37b4b9d8c22 0x2e862308580973f 0x15fa5bcc28916f1 0xe342724ba388ca) (w 0x262a5d3c10d174b 0x5624c5c5310c22 0x24125d4c2c30dea 0x1acc3664905894a))) (q (q (w 0x2eb618d83489757 0x2ebe1f6802307c9 0x1b5253ac26d14e9 0x6fc0f64bb1861e) (w 0x2ed612886589767 0x13745dbc10d059d 0xddc23f83e69773 0x145c36143778112)) (q (w 0xebc09784dc88ff 0x2ef6256800e9777 0x58a4cec64b1339 0x1a7c1614bbf8152) (w 0x1ee41d246f58dea 0xf2c215857e9783 0x1740a04bc388a2 0x26b635789ac978b))))) (q (q (q (q (w 0xd1a5e3c30f0585 0x1f341a34b3b9676 0xd7430e85b49793 0x2b5e56b857e9797) (w 0x1fea5e6c03b073d 0x2f3e310836f0f56 0xb325e8c1c50591 0x1c5454d8bd3838e)) (q (w 0x17625eac77d0ef2 0x2b5c5ebc429084a 0x2f66400864095af 0x7e06f801f01b9) (w 0xd225edc6450ced 0x15a426d426984d2 0x2f7e10d819897bb 0x1b3a5acc6a516b1))) (q (q (w 0x110c1de4be18632 0x2f9629c83fe97c7 0x18825f3c0ef02a9 0x4725f4c7130fea) (w 0x2e8a5f5c0070e82 0x11bc2ce4bed82d2 0x2fc622083c097df 0x13425f9c081001d)) (q (w 0x18445a74bf58a92 0x29925fcc36117ef 0xf3a5fdc6a30c8a 0x10c1de4bfd86c2) (w 0x291e0208a4697ff 0x2fda600c6230cf9 0x4ac26f4bf78632 0x3016231857e9807)))) (q (q (q (w 0xef2603c4690b01 0xe541e54c098882 0x1c243d1836e9817 0x303e35c8938981b) (w 0x240a608c4a70989 0x6ac2e34c13861e 0x14c44814c158c4a 0x3066231857a982f)) (q (w 0x2d9a60dc5a70b8d 0x18dc36d4b6788a2 0x44408a8718983b 0x1efc1fb893f183f) (w 0x10d621a84369843 0x16e221bc637071e 0xde425f4c2386c2 0x139c49e4c2589e6))) (q (q (w 0x28f60358a3c984f 0x15f2614c24103bd 0xd22615c52b0a96 0x2a92616c31b1612) (w 0xb3c1658abd038a 0x30be243859c954b 0x1a2a618c11709a9 0x13d42604c338d62)) (q (w 0x121c2768594986b 0x30e61bd84c6986f 0x17a261dc48d0b35 0x1a8c3278c3d8752) (w 0x1a8c32286ec987f 0x2ae05588f89883 0x192c621c5670de5 0x311e35484e0988b)))))) (q (q (q (q (q (w 0x247a624c22b0361 0xde4261491f8d52 0x31362d389649897 0x313e26f844109c1) (w 0x314626084170985 0xd1a475c3b311d5 0xc143784c5384da 0x14fc263430b8616)) (q (w 0x136c02684de98ab 0x316602584e098af 0x1bc262dc06b0281 0x23825dac6ed176a) (w 0x6d41674c5d8aa2 0x31861aa814898bf 0x23e2631c47107dd 0x1a5c62b4c658152))) (q (q (w 0x11ec2cb4c678d1a 0x11ec1ba83e698d3 0x31b6318892698d7 0xffa637c379098d) (w 0x1652494c4e31252 0x12a42604c718aca 0x1fce04687f298e7 0x4a41d78c6b1251)) (q (w 0x8bc31549298102 0x31d62548c4a98d7 0x52263bc5a70b91 0x31ee0868c7980a6) (w 0x14962b086bd0a49 0x17c263ec08d07cd 0x269263fc6a9075a 0x119c33649a58636)))) (q (q (q (w 0x8b43154c8184e6 0x32162558c569907 0xaf2643c26f0cd9 0x12b448f4c898632) (w 0x323605480e09917 0x11c433d4c8f890a 0x324e0c585cc9923 0xfb264ac1e30c11)) (q (w 0x10ec1f34c978752 0x326609484dd0102 0x136a64dc64b0cf5 0x13dc6374c9d877a) (w 0x328629884ba993f 0x137a49ec4eb1279 0x31242e24ca38956 0xb62624c69b0b92))) (q (q (w 0x8f43204ca58d5a 0x32a61fd856e994f 0x7324fcc6ad13f1 0x8a40d84cab8eda) (w 0x11b43e78770995b 0x32c618c8344995f 0x1be41fc84751339 0x32ce47e82cc933b)) (q (w 0x137426f83b91779 0x2a40ad4bbd8d52 0x126426a4cb58a86 0x32e635185e8996f) (w 0x32ee206850507ed 0x26325b0c6a916c1 0x1a8c2f8498d8d56 0x8f40e44cbd8c8a))))) (q (q (q (q (w 0x1ffa65fc5d90bba 0x4f42bf47ff8b4e 0x5b440a4cc187a2 0x33160b5882a9987) (w 0x331e07e81050e31 0x1c6a664c5311399 0x11ec1ff4ccb8952 0x23f4165446f88de)) (q (w 0x32ea666c11708f7 0x1b4436780190e32 0x14f41ff4ccf857a 0x2f72669c54519a3) (w 0x1b425eec6a50956 0x13bc26e4cd5863a 0x18a42e54cd78256 0x1ffe2fc87fe99b3))) (q (q (w 0x249634d853f1249 0x1d8408d8ae70335 0x336e3be87790e2a 0xc7415e821b0da9) (w 0xb3401d84d499bb 0x10941d04cdf8236 0x338e207867699c3 0x335a482c4e91209)) (q (w 0x18445484cd78aca 0x28a60eb8a2899cb 0x312a673c06903dd 0x2d5a674c4a509d2) (w 0x102c1e54b578b4e 0x1e563ca87bc99d7 0x33b637b869709c9 0x33be35885510db5)))) (q (q (q (w 0x15ea678c6210d9d 0xde42624cf3878a 0x32463258c9099eb 0x24da67bc4130b89) (w 0x25c0a4493789f2 0x33ee21d859e99f3 0xd22514c6ab1451 0x4946454cfd82d6)) (q (w 0x33fe278891e9917 0x34060c1848d0b39 0x1302681c6af0de1 0x107c6354d058a82) (w 0x31d627b8c7498d7 0x322a492c4f31249 0x13e43f84c8b89e2 0x29fe37c8a7e8fe3))) (q (q (w 0x32d23f9c4f90fe5 0x1a945464cb582fe 0x2d1629a8b44951b 0x2e2a494c4f11251) (w 0x8445964b8b8d46 0x341e1358bac965b 0x2d0221bc557086d 0x2404e4b418d46)) (q (w 0x81c14b409b8136 0xfe4249409d852a 0x1a3c2f84295892a 0x12a45ca42978bda) (w 0x12562028b708927 0x2ca2f6c4050fb9 0x114c21b40b38a6a 0x105c20d815e886f))))))))) (q (q (q (q (q (q (q (q (w 0x14a429783f68be3 0x26262d189888fbb 0x25ce50f89731069 0x7b250fc1bf1309) (w 0x16c0f747cd8f9a 0x1be461d4b718382 0x30ee0df82cc972b 0x1f72684c4890b3d)) (q (w 0x44426a4d0b998e 0x343e1ca8d0d8942 0xb22579caf304ed 0x27142ed4d1185f2) (w 0xe22689c239138b 0xa662880290b82 0x168c68ac3950bb1 0xf2c24b8a869a2f))) (q (q (w 0x1a9c3504a8789a2 0x121c27985949a33 0x15942778d009a37 0x347608884d29a03) (w 0x150468fc1810b3d 0x348637f848709e6 0x156a691c39b12e9 0x16d2692c7930fbe)) (q (w 0x349e342835d0c26 0x1314694c3d70981 0x1a9425584e49a57 0xfdc29684ba9a5b) (w 0x34c638c8c0d1a5f 0x34ce08c82a30599 0x34d629a89b90975 0x12ec368801b0e01)))) (q (q (q (w 0x34de11e86428e03 0x34e6384872f020d 0x2bda69dc2110339 0x844080810301f6) (w 0x2bde03781f103de 0x216a659c1171965 0x216269ec8510aa2 0x260451a4d3f980a)) (q (w 0x1a8c50b85f29a83 0x33ee67d8598942f 0x34e26a1c5310af5 0x351608b81190236) (w 0x351e352856509c9 0x352624085430b35 0x352e283850d0af5 0x353611a823d0cd9))) (q (q (w 0x1ef260ec6811839 0xc6c36847bd8a1a 0x35460b382689a9f 0xb2c1648037023d) (w 0x12c02784dc9aa7 0xfc02184dc9aab 0x1aa41d68a1a9aaf 0x356647d86dc9437)) (q (w 0x24e26adc7b90741 0xffa6aec5550aae 0x13126afc48308ee 0x10142be4d618d36) (w 0x114449c4d638afe 0x1c543b881ca9acb 0x35a628a856e9acf 0x229445f8c4d1181))))) (q (q (q (q (w 0x2d5e2fb8b56989b 0x17aa6b5c3990bb9 0x35b62d381d10bf2 0x19da6b7ccc707ed) (w 0x1c726b8c22b0446 0x2b740cd4d738e12 0x1de43b681c895bb 0x35d6231866c8393)) (q (w 0x35de228838f0795 0x176a6bcc17d06ad 0x35ee0df82cd0d0e 0x167a6bec1c51309) (w 0x58a6bfc18509de 0x5226c0c22f045a 0x27e26abc1291aae 0x1f5c29b49f98256))) (q (q (w 0x142e2858d838f1a 0x2b7615e801915b9 0x199a6c2c23d1309 0x361e31b86db084e) (w 0xe541cb8cc70f85 0x362e27889609b13 0x1efa6c6c0e51a71 0x18fa6c7c54f0a96)) (q (w 0x251c37b4d918472 0x36561ad89749b27 0xdec6cbc4f7098d 0x28de0da8a369b33) (w 0x366e14d81170595 0xeea6b6c6ab1ad9 0x1b40f94d9d8086 0x36862fa85ea9b3f)))) (q (q (q (w 0x17a26d1c19303e5 0xe826d2c5eb009e 0x28fa6d3c7bf0f66 0x174c1644da9837e) (w 0x36ae0df81f08ba7 0x24e2603c169180d 0x6fc6594dad8c32 0x36c603481f09b5f)) (q (w 0xa5a6d9c6a30ddd 0x1c646ad4db5871a 0x36e61878afe9b6f 0x17cc16c838d0e15) (w 0x1a24618470b8d56 0x36f608b8dbb859a 0x1a2a6dfc4a10d15 0x4642694dc18f82))) (q (q (w 0x154408b8b7c9b87 0x37165f584d496fb 0x30c26e3c5410b35 0xb3a6e4c117159a) (w 0x37365318dcb899e 0x16da6e7c0190331 0x1dfa6e8c217043e 0xfb26e9c311062e)) (q (w 0xa7c54c4dd58126 0x2cc41644dd7853a 0x2cbc1cf4b31837e 0x376618d8938965f) (w 0x13c46ea4ddb8626 0x24be386892e9bab 0x35cc0394ddd8546 0xe7408d8a409ae7)))))) (q (q (q (q (q (w 0x377e10b83489483 0x6646f0c7610ef1 0x1acc29686cc9bc7 0x6fc6e68dae9bcb) (w 0x37362a489709b5f 0x7ca6f3c1bf059d 0x3f45f54de980de 0x2cc46e589709bd7)) (q (w 0x13c62c4dcb837e 0x37b64da864098b3 0x24e26f7c04f0779 0xaec1a44df18c6a) (w 0x18440c98a209be7 0x37de35886ce9beb 0x118c1ca8cc109ad 0x37e62a88c049983))) (q (q (w 0x37ee65f87150ee1 0x15ea6fec52b1449 0x38062318dff8aa2 0x2f52701c0490779) (w 0x268a702c0ff01f2 0x14ac2bd49a38aa2 0x16e45ef85b49c0f 0x382607c897497bf)) (q (w 0xe92705c29d0579 0x2c9458d4e0d8f66 0x154c31d86da9c1f 0x384e59689769c23) (w 0x2dd270ac55512e9 0x38661b08e178a5a 0x16e245ac8b508d9 0x298a70dc19506d6)))) (q (q (q (w 0x160270ec1c1073a 0x387e22c83d30812 0x7ca710c661124d 0x14d43664e23827e) (w 0x389e03783d29c4b 0x388a714c4890b2d 0x6f43874e238b66 0x9bc1a14e2b8ef2)) (q (w 0x38be08b88e29c5b 0x38c635985050d99 0x2a7a719c13911c5 0x38d62be857f0a56) (w 0x38de35a83150d9d 0x24e271cc6390ef1 0x443874e3b8426 0xc6c13583429c7b))) (q (q (w 0x19b410a86669c7f 0x390e0b58cb09c83 0x36ea722c52f0b01 0x391e08b80330062) (w 0x199a724c7750ed5 0x392e30b86cd080a 0x3936213842b0795 0x39240e54e4f86b2)) (q (w 0x2a7c30b86669c93 0x18c451588f49ca3 0x395624c8d349ca7 0x176a72bc26d0685) (w 0x18c45078e598cfe 0x396e0df8d32941f 0x2e8272ec54b1271 0x152c1fb4ba18a66))))) (q (q (q (q (w 0x398608d870e9cbf 0x2902731c1e51309 0x7046b54e65838e 0x26140f282bc9ad7) (w 0x354a733c29b0686 0x87c3374aa99552 0x245e1b089169cd3 0x1c3a629c16d18a5)) (q (w 0xec0f84e6b820a 0x39be1d080331cdb 0x39c621884270cd9 0x3632534c16714d1) (w 0x238c2688e738072 0x39465b4e758932 0x1ce43d981071cde 0x7ca73bc3f70f7e))) (q (q (w 0x349273cc011032a 0x369c26a4e7b9c62 0x39fe00e81f29cfb 0x238c740c42b09a9) (w 0x3a160de870c9d07 0x672743c139068d 0xe7426a4ddf9bbe 0x2dd2744cc1f0e32)) (q (w 0xfdc1b78e8b8a0a 0xbc65b4e8d8f5a 0x32de0e0839d03e2 0x1e463c882f90685) (w 0xd9c25d8cbb0b69 0x1354215850f0f7e 0x1a2c24c8e8711c6 0x3a2438a870f0f22)))) (q (q (q (w 0x32dc07d81010932 0x2d4c25d47918b46 0x4e47414b5386ce 0xc4c29687bf068a) (w 0x1c54387877d1692 0x3a0e07d81010932 0x34be3d6836f1a5d 0x2482284c5090d15)) (q (w 0x155c2688e8f885a 0x3a4e215878c9d23 0x1e4413182591d05 0x12642d18e1d16a6) (w 0x39b270ec2b50f23 0x307c38c84d500b6 0x13542158e6e9cdb 0x1ee4743849911c6))) (q (q (w 0x3ec08084991cda 0xe3c29683f69d2b 0xd844d484951366 0x12647368e9515ca) (w 0x157274bc0fb0202 0x3a6e2ab8e999b22 0x3a664018e990ef1 0x36445a9867f0db9)) (q (w 0x1e4a74ec80b07ee 0xbf4400868716a6 0x53c2ae86b90c7e 0x2d4e74e87510efe) (w 0x96413181151d05 0x1de42968b489d3b 0x14b439d4e9f8f7e 0x2d4e5a98d249d43))))))) (q (q (q (q (q (q (w 0x16c0a083411d42 0x13542158db71d47 0x12645a28e9d11c6 0x98c32f80fb0202) (w 0x11b2752ce9704b2 0xe5c1c787190fa2 0x2b941b084951366 0x197c07d81011d4a)) (q (w 0x2162236ce9704da 0x238c7438e9784de 0x2d1474e8e869d4b 0x39b470c83f69d0f) (w 0x3ec08084991d2a 0x3a8c3874e95968a 0x9bc13182591d3e 0x3a1c26a842b1d2a))) (q (q (w 0x3ec0808499168a 0x11b670e846d1d4a 0x15f421285290f7d 0x12642bf84d11ac6) (w 0x1f7424a85808a53 0x1c3c294854f1b1e 0x14a60b58115183e 0x153c02d806f1b6d)) (q (w 0x14a447184d50282 0x11b43c8816b0932 0x11b607d8101056a 0x1ee41fb8e190741) (w 0x11b623688448a53 0x1b3a294c7190a51 0x125429447918c3e 0x4042158db715ca)))) (q (q (q (w 0x6f4167449581f6 0x30c46d7849515cb 0x125608b88e30932 0x732236c46d108a) (w 0x36be0f781f3046a 0x14ec70ec54307fd 0x11b62368b369d0f 0x2cde1fb875b02e9)) (q (w 0x135474ac03b03dd 0x11b274ec11500b6 0x33c2236c845092a 0x24e43fa84958d6a) (w 0x1b3a678c52d0f1a 0x7fc0e64e9f8d6a 0x36bc69d819d03e2 0x377e69d8dde9d47))) (q (q (w 0xc4c35a85350da1 0x6ec13187cb1d06 0x212c6ef81ef03e6 0x1c543b587651d46) (w 0x40409c813b0e1a 0x44408b846d056a 0x3a0e4718ddf822a 0x216c37e82db1111)) (q (w 0x3a96564832706ae 0x3a0a753c7731b5d 0x3a0e4718117155a 0x30345af842707ed) (w 0x3aa62678111183e 0x1252755c0eb05f9 0x60442944958626 0x86c33587c69d5b))))) (q (q (q (q (w 0x27c0f980cd033a 0x3ab4752816304ae 0x109c2188557064e 0xad4293850507ee) (w 0x86c10b86d2813f 0x3a9412b81f3033a 0x3aa428785551d5a 0x12646c7809f0976)) (q (w 0x27e08a8117056a 0x14d44c8840b0975 0xfcc1f884990ab6 0x12ec2018580819b) (w 0x27c1f880cd0fba 0x1c3c3ef87651bbe 0x126438687150e32 0x3ec0808e8308da))) (q (q (w 0x27e09d8139022a 0x39b438c8d3b1d39 0x175c36e40cd8ece 0x1f2c0f786b90f8f) (w 0xd0a6efc7651a76 0x377c0f9819d042e 0x10ac38a8db70eca 0x9bc3b08e989bbf)) (q (w 0x39bc10882591a76 0x10ac6ef839d1d3a 0x377e06687b909aa 0x15741a285d11679) (w 0x36dc1a387cb0d72 0x377c02d813f0e2a 0x1fa42ad884b167b 0x3341fb84051c4e)))) (q (q (q (w 0xad4236810101f6 0x126404f84d50856 0x1f7425c8e830a0a 0x33474184d50856) (w 0x11b408080fb013e 0x3a8a6efc499056a 0x1c3438a876b0eca 0x1bc1ca83971cdb)) (q (w 0x3a662ad83f31d1a 0x15541fb835b1679 0x3ec06684d50856 0x10ac74c84990202) (w 0x3ec06687e909aa 0x36da59ec4990202 0xb3c0de83f706b6 0x135421585551b96))) (q (q (w 0xb1417a4e998932 0x3a0c09b884b167a 0x12ec15a846d013e 0x7ca59ec4991bbe) (w 0x1ad418f82170426 0x3a7469d8e6e9d4b 0x1e743848763073a 0x1e5e06687b90f2e)) (q (w 0x1604037840306dd 0x2cf4425816b0282 0x3ec04f80cd0f5a 0x12ec15a846d0202) (w 0x3a723cec4991bbe 0x36da4e9ccdf13a6 0x2ab419389d31bce 0x274e24c84d50856)))))) (q (q (q (q (q (w 0x274c713840507ed 0x135421584b90a0a 0xad408080fb019a 0x15541fb4aad8932) (w 0x7cc10c80c8967b 0x1a2c150877d04ca 0x2c459e855b0a1e 0x1d940ba8ea3036e)) (q (w 0x2bdc39687550ed6 0x5043e1870d0e2a 0xe541ad83c5072e 0x2ab425d89d300de) (w 0x3343f484d50856 0x126415a810101f6 0x34ec0f840b1867e 0x4fc752472d83de))) (q (q (w 0x102c2c086cd0daa 0x13541b787970806 0xcfc15a80cd0f5a 0x274e1ad83f68f2f) (w 0x152c3ee84bb0f2e 0x10ac066879d0162 0x40407d809f09aa 0x11b415a84991d06)) (q (w 0x541e38c0c813f 0x27e04f88448163 0x19ba066c5d7059d 0x40c423446d84e6) (w 0xfda04fc09f0f2f 0x15542ab86b11caa 0x2ab60b585808f3b 0x1bba3c8c31b0f21)))) (q (q (q (w 0x27c4154af7928e 0x17ec24383e4967b 0x3a0e2b083fe9bbf 0x1f0c3ae87731d45) (w 0xc4c6784e9d8b4a 0x3a7a752c52d1272 0x12543ba4ea98626 0xe3c4ba44958fd6)) (q (w 0xb8c43747eb86c6 0xba4423497585d2 0xe6c0dd89389d5f 0x32ae65587789d63) (w 0x17ba73fc0151cfd 0x445804eb383b6 0x4400c81f29603 0x251c6c086789d6b))) (q (q (w 0x2e5437c82d90dd6 0xaa4353848d02fe 0x210c41888131082 0x22d41e94eb79076) (w 0x24dc4418eb9871e 0x2224447817b0df2 0x14d429682df1122 0x9b413781b51d6e)) (q (w 0x6475a81ef04ae 0x12e42938e750022 0x126426888e3021a 0x1be449b884c9d6f) (w 0x32f249bc17b10b2 0x232c4538ebb8bf6 0x14b475c89371192 0x6fc415885b0a6a))))) (q (q (q (q (w 0x7bc136826f036a 0x39d400880191d6a 0x13441c684b90a4e 0x205249bceb70932) (w 0x1dac6d74eb98306 0x109421686669d7b 0x3b0612d87789d7f 0x12ec268801b1ce5)) (q (w 0x27c761c49911c6 0x3b1e0828dea9d8b 0x1b7c21686b707ed 0x8540f94ec98dc2) (w 0x134401c8dea9d97 0x37ae08288e30932 0x39b600d83611cd9 0x3b361e383951b5d))) (q (q (w 0x35ca767c10517d5 0x3b460f980cb8196 0x23ca10ec213043a 0x23ce0c9829b031a) (w 0x9740f8823d0cd5 0x19142d38cb88cd7 0x1eec3e94ed38bea 0x3b5e1c783951dab)) (q (w 0xb6276cc7d30d15 0xb8c4484edb8d4e 0x1de276ec8431142 0x1efa76fc26704ba) (w 0x3b02770c5350a5a 0x35cc0f7426584ca 0x1c3c3bc8265046a 0x382e18a8e0a9d83)))) (q (q (q (w 0x39b61ca83c71cd9 0x7c2771c0c704f1 0x3b040f640cb8196 0x3b9e18e8ee59532) (w 0x12e43d086cb0fcd 0x39404f8ece9dd3 0x238c24c84d10072 0x9bc2028cae9d9f)) (q (w 0x3ad41e98daf04da 0x12ec73a80110032 0x12641c783951cda 0x3bae0728bea995f) (w 0x238c24c84d10072 0x13e40c189609ddb 0x21dc41788711032 0x3ad425d826d1d6e))) (q (q (w 0x27c6578eed0036 0xe4072810d11c2 0x3b3c471849909a2 0xfdc3b981cc92c3) (w 0x20aa657c38f072a 0x27c4bac84b12ea 0x25864b08ecf1d6f 0x7b2767cac103d9)) (q (w 0x1f2c7674eed836e 0xa6c15e83170622 0x3bc60db89849ddf 0x274c25d4cdb99b6) (w 0x36243458ee10d66 0x274e1c784990536 0xe3c4e98ee11351 0x41438787190932)))))))) (q (q (q (q (q (q (q (w 0x3b8a4e9c1190236 0x5c20f4ced103d2 0x1d5c18c83451cae 0x1ad456080ca9caf) (w 0xfc4217868b0146 0x1c546db8ce10fa6 0x1c3c39487190f72 0x2b0620586d48197)) (q (w 0x1c3c7708d310976 0xe6c73180ca9dc7 0xa6c0c682bb1dc6 0x3b940654e638932) (w 0xaf418a831d1d82 0xa6c72b81731cc6 0x32e38787570932 0x5cc2178ec11da1))) (q (q (w 0x36dc67080a3062a 0x2d1415e8eef19ba 0x32c0c98ee9143e 0x1ee4394875713a6) (w 0x41438c870f0e2a 0x46c08c809f0536 0xb1c11f87788197 0x1a0c36649d38542)) (q (w 0x32c04f8e749caf 0x2584471849909a2 0x24de49b88469cc7 0x212c73aceaf1055) (w 0x6c25d809f126e 0x238c26880cb1cc6 0x32e24c896111c2 0x342a49bccf30975)))) (q (q (q (w 0x134401c8937071e 0x34ba49bc49911c6 0x41466384250806 0x24dc29884bb0af6) (w 0x126447184d10072 0x14c406549378196 0x258449b8ec492c3 0xfdc18a8ea0926f)) (q (w 0x187c2128ce11dca 0x2d1454889a90af6 0x331c07e87b90a62 0x238c2688039020a) (w 0x32c04f84990326 0x14c47614937926e 0x32e49b80cb013e 0x1faa49bc3d106dd))) (q (q (w 0x30ba3f5c35b072e 0xcc74a496189f2 0xdc01781ee985f 0x5c2617cc2f09aa) (w 0x223a670c34504da 0x33ce420889f05c6 0x32b2685c40b0cdd 0x342c1fb4cad804a)) (q (w 0x10ac6e24d0b953e 0x371614e8ee49a5f 0x1f4a731c11909a9 0xa6c287868b143e) (w 0x19146d947d38932 0x3b1673886209d2b 0x6ec2ef4ed187ee 0x2fac76684d49dcb))))) (q (q (q (q (w 0x12e4369840b181a 0x1c343b582b70d06 0x41424c82b9185e 0x34bc77046d381fa) (w 0x41424c8c2f0e1e 0x1b4c25d8d2f81fa 0x3b42369c4990572 0x3a8466e86d50816)) (q (w 0x1ff418c8b490f96 0x3b46287868a9d9b 0x2fac26a87eb1b12 0x1fae24c80fd020a) (w 0x2264449894f12c1 0x19146d0494f9066 0x1bc24b0c6a30b4e 0x1b526c4c6a7066a))) (q (q (w 0x3b9c6db4da18576 0x3b8c26a82bb062a 0x1fac1b783f117d6 0x3f40828cc70f5a) (w 0x22323f5c4990da6 0x2b246c486f10d46 0x188436a494f929e 0x1fec34586b51dbe)) (q (w 0x1e8c3d587a70b4a 0xf440f885df06de 0x10c426a802f006e 0x414692842b084e) (w 0x30bc15d818d0972 0x240c7508ac10932 0x12e43f58c2f0576 0x27c06584990da6)))) (q (q (q (w 0x1fec4de86209583 0x29ec3dd839700be 0x153c2a586d50816 0x30bc0c682bb1582) (w 0x32c08284b90fd6 0x13523f5c499013e 0x1d04560c42b023a 0x1264663800707ee)) (q (w 0xf3a771c0fd020a 0x33c2773c39700be 0xd0c29a825904de 0x1d640b8834499e3) (w 0x1f043fc4ee98efa 0x3a7c3458eef8c42 0x3a7e12c8ee90d6a 0xdc0f885df04da))) (q (q (w 0x10c426a8c87005e 0x1264678842b084e 0x29ba678c5350a62 0x1f0431081c1073a) (w 0x156c358868b0d9e 0x1eec3c987fb0fbe 0x141429884991dc2 0x3bbc3674a6f8a6a)) (q (w 0x1bec6c44ee98d16 0x253a777c8891132 0x3ba43578eef0df2 0x2afc3bc494f99e6) (w 0x1b1434587c10e96 0x177c4a7866704ba 0xbc01b8edd03e2 0x109c218855709aa)))))) (q (q (q (q (q (w 0x3b9c6788a6f0856 0x34bc0c682bb1dc6 0x12ec29885050a6a 0x27c07e86d30fd6) (w 0x1b4e24c80cb0a92 0x2884345861f1b89 0x143c26a8db70b46 0x3b8c5f589a907ea)) (q (w 0x30bc08280fd1a5e 0x12643698193168a 0x177a1fac0cb013e 0x63466d46d3837e) (w 0x1b2415e47eb8536 0x1f0c34586b50fd6 0x3b8421584310da6 0x337c07e870f198e))) (q (q (w 0x1fae08284990536 0x41407e87150fa5 0x1f4e24c829b19be 0xc541328eed0ef9) (w 0x337436a816f0576 0x156c201840b0b02 0x253e3f4829b07ee 0x6340f58ec50da9)) (q (w 0x29be1f8829b057a 0xc7466dcef10ef9 0x1f0c34586b514de 0x10c41b783d10da6) (w 0x253c1f8842b084e 0x1fac25d8ecd0fa6 0x1eb43fe879d0ea6 0x331c38487150e1e)))) (q (q (q (w 0x414065809f01fa 0xfd424c829b19be 0xc7438a8cda8fa7 0x64c15e80fd062a) (w 0xa6c0828cdf0fa6 0x3a8a1fac49907ea 0x1f4e26a8a45078e 0x3b623b7c76f1b5d)) (q (w 0x1d9236cc6d90c62 0x1cb41b787eb8f56 0x1354017803707a2 0x253e000842b084e) (w 0x17c396803709a9 0x1eec53d8765072e 0x1f4a537c001129e 0x1f4e07287650ee2))) (q (q (w 0x12645f58e6d09a9 0x1eec3e98cdb8036 0x126400d835b14de 0x29ee00d8a7b0fa7) (w 0x2aea678c5f50b89 0x540f74abb8232 0x33ce6998719003a 0x21fc43d896110f9)) (q (w 0x441e9487990f2 0x6f4019872c90f7 0x34be137866e90ff 0x33cc3d781bf0741) (w 0xdbc3b387a310fe 0x3a6243fc3f31d1a 0x3514571cabb15c6 0x169c6784cf38036))))) (q (q (q (q (w 0x37165808d3899e3 0x41a736c01b1a71 0x2b9274ccd331602 0x2aec38c4ea38236) (w 0xfdc5378ec58036 0x1352766c54b0a9e 0x337c6a28ec51ab6 0x12641ad8e550d06)) (q (w 0x78c065854f07ea 0x32c24c8ecd0036 0x2b1a6adc1e307ea 0xc7c0ff8b09042e) (w 0x1ec43dc87990ee6 0x7fe6c684d50742 0x1e6639a87630339 0x146178107042e))) (q (q (w 0x395436a86b503fe 0x356c3e98a7b0816 0x153c1fa809f0932 0x12e40f180cb0a96) (w 0x86c0ce41ff8036 0x12640ff8ca0958f 0x1a2c17c877a83ff 0x2b1c3ae87630b4a)) (q (w 0x29ec2878e311d42 0x30bc002801b013e 0x78c06583f5129e 0xf1c74e477b8932) (w 0x39407384d50d16 0xfd404f849919b6 0x1a2a66dc01b03c6 0xdbc07387a30b4a)))) (q (q (q (w 0x29ec2878cdb1a62 0x27c1fa80cb0932 0x336e3bd801b03c6 0x1dec66d8eeb1d01) (w 0x78c04f801b0196 0xbc396477b8932 0x39bc66dc4d5006e 0x13526adcc2f1a76)) (q (w 0x1ed46ad8eeb0742 0x156c3ef87e30ebe 0xfcc1ad840b1322 0x27c24c877b07e2) (w 0x12e40f183f50196 0x3a060ff877b8036 0x1e343b1842b19b5 0x4083872f0e6a))) (q (q (w 0x30cc6924cdb800a 0x39c2158da71dae 0x30ce7758d3909aa 0x1dc43c987171581) (w 0x4400c8daf0ed6 0x1c5e66d8c330006 0x199c321825d0cdd 0x141429a87169583)) (q (w 0xfd424c8e810976 0x7fc0f180cb013e 0x13541cb887e9867 0x32c24c811b14de) (w 0x34e243fc1e307ea 0x1354215887f1576 0xfd406584991a8a 0x6c61981e3013e))))))) (q (q (q (q (q (q (w 0x1ed46ad8ec490ff 0x1f7c3f187e90ebe 0x102c4c8801b0ab6 0x21fc1f883f306b6) (w 0x78c1fa80cb0932 0x1ed625c8c3303fe 0x21fe28285351a49 0x357436e82671b21)) (q (w 0x1a2c69c82a11d6a 0x6f40db88091576 0x1ce474c87bb0f82 0x1e7435885351dc2) (w 0x141404f83f50932 0x21fc537c1e30196 0x12ec0ff81e30196 0x7fe24c8c330f6a))) (q (q (w 0x20f44208961107d 0x1dfa174c2e91086 0x1a2c3e187511d56 0x99c33386c50d96) (w 0x21fc174887890ff 0x6d40db82c71096 0xfd46a28eb51602 0x10c425d8505013e)) (q (w 0x135421387b50aae 0x78c06581ff0856 0x25fa0ffc4991866 0x1d8c69d42e98d6a) (w 0x34e439a8c2f196e 0x27c1fa8499020e 0x3bac26a473583c6 0x1d8e1f8842b129e)))) (q (q (q (w 0x1ed60f183f51d6d 0x78c1fa809f1b89 0x7fc0df8d331482 0x6ec73741ff8f6a) (w 0x1c743ba87af10f3 0x3bac03984d50e3e 0x1c7661781ed03e6 0x1cc26a887903e1)) (q (w 0x1cdc083800501ca 0x1d943d787130e46 0xd0438e819d0eba 0x160436a816d0636) (w 0x29ec3e984030816 0x152c2a783f5013e 0x78c2988b490196 0x1264650801b03fe))) (q (q (w 0x1c8e72d87348e3b 0x2aec16781bd1cd9 0x328400d871d1a8a 0x78c04f83f50932) (w 0x6740dd81ec8e3b 0x1f2c36a831b0eea 0x1f7c3f2840b0ebe 0x32c3bd855b1a4a)) (q (w 0x6c5a4871d07ea 0x12640f181ff0976 0x30bc3cc81068f5f 0x9640f64799800a) (w 0x17543b3877f158e 0x1354522868b1d1a 0x38c407280e71a9e 0x1ebc39a83f30a1e))))) (q (q (q (q (w 0x1c741fa80cb0ef6 0x7fc25d801b1692 0x6c3b1849903c6 0x32c04f84990976) (w 0x34923b1c1e307ea 0x36343bdc4d50856 0x1c7404f83f50932 0x14d40f180cb0a0a)) (q (w 0x47424a873c8f5f 0x9bc752842b09aa 0xc75a825904c6 0x141429a8cdb0f5e) (w 0xfd406584990ec6 0xe0ff81e3013e 0x1f8c3e08ed10ab5 0x34cc0db82050ef2))) (q (q (w 0x10ac3cc8d3901ce 0x349224acd4509aa 0xc6c75086d50816 0x1c8c5a4871d092a) (w 0x6c6a284d50856 0xc04f83f50976 0x78c065849903fe 0x12646a2877a892b)) (q (w 0x1414001871d07ea 0x125429a81e30196 0x1b246e087788e47 0x13541638e9f0626) (w 0x9bc0df8ea50856 0x2c0412c826304da 0x125429a87231d6a 0x78c04f80cb0932)))) (q (q (q (w 0xe001871d03fe 0x135434585d1124d 0x336c39a8d8d01ce 0x1c743588e550e2e) (w 0xc24c83f50aaa 0x12560f180cb013e 0x964131826f1d49 0x29ec25d84951d6a)) (q (w 0x155404f83f50932 0x1ac472a80cb0aae 0x7fe0f181ff0006 0x33cc6e58a6f0975) (w 0x1264001855703fe 0xe0f183f50196 0x5c20ffc1710691 0xbc26a449580da))) (q (q (w 0x374418f471783e2 0x3ac43e689388e3b 0x1cd675887cc8e47 0x135421587231b4d) (w 0x16cc30f8c2f1b1a 0x3a8436886d50d6a 0x78c04f83f50196 0x12ec1b589a9168a)) (q (w 0x34e2391c0030932 0x16b4617868b01ce 0x1d8e2878e310b66 0x1e663a48abf0ee9) (w 0x7c23d7c0e50ef5 0x249a3e6c037005e 0xf840f687d3847a 0x168c6d747e38d62)))))) (q (q (q (q (q (w 0x400880191c36 0x1cd43be47e5820e 0x1b1430f868b054a 0x2ae239ac5a30b6e) (w 0x314c03948798d8a 0x1dfc00281bb03e2 0x1f2c18d81071cee 0xdac39187210e66)) (q (w 0xfdc3dd89a91692 0x152c2988ca11b1e 0xfd406584990a9e 0x78c0018b45013e) (w 0x10ac0dc871690ff 0x1cdc3c687130f96 0x1c5e0838d390e5e 0x1ebc3588ab91321))) (q (q (w 0xc6c3b1871701ce 0x12ec5a4872306d6 0xfd4065809f0932 0x21fc0f18003168a) (w 0x1cd42d785b48e47 0x14143d747378b46 0x1ccc3b687e48ec7 0x443b787408f5f)) (q (w 0x4766178d39023a 0xbc1898ce103e1 0x63c69c8717006e 0x1354484811d0032) (w 0x1d5c770842b0862 0xfd424c87630f5e 0x21fc0018b45013e 0x32c3da87230a0a)))) (q (q (q (w 0x1cd46d3411d83c6 0x1b3a39ac0050f76 0x135407688791bb6 0x1cd635887e30e6a) (w 0xa940768a251cf9 0x63c2d8868b0dba 0x1ac424c83610e6a 0x14140018b450aae)) (q (w 0xa9600281e30196 0x1b2c6ae8e9b0685 0x16ec3f1861f0c22 0x14142ab87bb1012) (w 0x7c424a83468e6b 0xc4c49c87cb047a 0x63c2d78b4f0dba 0x135439b8da70e6a))) (q (q (w 0x1415280e501ce 0x1eec358887f0932 0x14140018b450aae 0x4743ce875b0e46) (w 0x78c3da80cb013e 0x4742ab87bf0f5e 0xfd406587230a0a 0x1ed40018b45013e)) (q (w 0xa9655d811d83c6 0x35141528ae51a71 0xfd424c84bb06d6 0xc08e81e3013e) (w 0xba476089d2892b 0x1c3c2d6861f10f2 0x80c0f48d108e47 0x1b3c10e831f0146))))) (q (q (q (q (w 0x1e6c3c287290cce 0x1c8c2db867f0e1e 0x10cc21884d502e6 0x1d5c770842b084e) (w 0x32c24c8c2f0e1e 0xfd4298811d168a 0x125415281e3013e 0x28e001836106d6)) (q (w 0x6dc16486830d9d 0x1c3c3cd87790e3a 0xdac15281e307ea 0x16c417485b3031e) (w 0x126408e80030146 0x2d4a051c11d1d46 0x2d140f180cb0932 0x5cc06341e98006))) (q (q (w 0x1df458d8759018f 0x1d4c063827882e7 0x3ac3a687470f0e 0x10cc26a817305fa) (w 0x6dc0f4842b084e 0x4400b8e791602 0x1b2c34385a31a72 0x30bc362861f0c22)) (q (w 0x27c1fa85bb0b72 0x78c06585050a62 0x12640518495054a 0x1cba00bc003023a) (w 0x351408384d51d26 0x141415280170032 0xfd40658499092a 0x4745a281e3013e)))) (q (q (q (w 0x3b0476740178006 0x16b430f82e90147 0x1c3c05140c78e1e 0x16cc61780c68147) (w 0xc4c18d80a2818f 0x30bc2db867f0d9e 0x10c40db823e8147 0x3b843bc87cb0866)) (q (w 0x1dea0b9c70f0e2a 0xba40b9811b15c6 0x31c051818f0b62 0x27c24c836b06c2) (w 0x5c001811d168a 0x78c06585050a62 0x1d52051c495054a 0x9b41a281710f32))) (q (q (w 0x1a1c69c8e7904b2 0x27c1fa85b9185e 0x32c2828531002e 0x126405182a503c6) (w 0x1b2c001861f0d8a 0xa8438b40c7892a 0x187c06380190b5e 0x5c5a283f5013e)) (w 0xa940f180cb0a0a 0xc08e8499092a 0x18f 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,54981420556329),(3,220453289377796),(11,47834460586025),(15,7674638256168252850309),(20,70427898945374174727151781),(26,8412530502476195242009),(49,454889953395154949),(77,900812294652559497),(78,1080969475564830864),(79,92364815900697),(81,47834460626985),(85,8117549289861649940613),(88,30225949715258441121996806),(89,5704917069),(90,33853944789827131569438764),(98,33853944789827131569438781),(99,59929222881321),(101,756656420283916329),(102,499956188252135446),(117,155037179535383),(144,74357461157846294518423702),(228,17531416839961858464342022),(243,130306960736462),(255,87046201079882417162092560),(258,220455974060076),(283,33853944789827131770781740),(285,30239925592079),(289,7047444454062500708488),(306,1783457341564592145),(308,292766964148076561),(318,106115355779217),(320,1085469776657350801),(323,15053047628335000698926),(330,1080987069898621072),(331,1071984270166769830),(338,47834460397587),(339,9445818460806795624557),(363,105014636109975),(372,53881573171255),(384,864795044384964763),(388,1108009767241474203),(389,9445881518899099820187),(400,12953559214),(406,292766963879641105),(408,140200686117036),(443,7969916788280344584325),(465,378330957544996868),(496,69827176046639),(497,69825296998447),(506,756652571858739241),(507,224306412503116),(538,38387453479846891496267846),(539,572019280922140745),(566,508966136890007569),(567,123709689569481),(573,51682885427222),(575,139654822863034),(583,4868332964281059952611038222991496),(585,1026939476592099475),(586,50583374045225),(593,14351972260597132320786),(622,999917878962077846),(625,1013428127551529110),(644,441403896880578610),(645,3542193743102302847003),(658,9408852908469007302810),(660,2069055869152957731257123457777668),(686,8523726907),(722,213861857525859),(727,4021845122763840700453),(745,499956190131183666),(758,6778658893),(760,923346238124064922),(821,4169450593401734242312),(873,495452588557656105),(876,1000293939306824141793743487026),(889,1153061708313116862),(890,8412665660499171803277),(896,2474681778305431527296969128165382),(900,213856219611140),(901,4827785482278566801817606686490711),(902,216055242866692),(903,218254266122244),(904,9445602263833211363488),(905,213858904293420),(906,222652312633348),(907,8678669623618059771943208088503922646540093636612),(908,224851335888900),(909,945855437886111891),(912,3252489),(914,3350793),(915,53332622876704),(917,108312969494662),(918,88255274414892394825711620),(920,247720521641435143),(921,3252501),(924,3350805),(925,6174761020),(927,3252503),(929,572019281995890736),(930,3350807),(932,3219739),(935,3318043),(936,3350811),(940,3318049),(941,3350817),(943,3219749),(944,3252517),(947,3350821),(948,3186983),(950,3252519),(953,3350823),(954,216057927548972),(955,14646976032994075500562),(956,217707194990636),(958,222105241501740),(959,224854020571180),(965,167681563672652),(966,213861052039244),(967,56631425687559),(968,67076987822125),(969,216060075294796),(970,27204004159657838140555282),(971,12080291865),(974,1837538473331581013),(975,77078097884011393944461478),(976,486444289657053225),(978,77078097884011393944436902),(979,3252549),(980,454914694219014180),(981,3318085),(985,3252551),(987,3318087),(989,222657145061452),(990,14757823148216879308818),(991,217709342736460),(992,218259904036963),(993,224307217989731),(994,216060880781411),(995,572024229798141991),(996,4362559520),(997,1819489987478298665),(998,26391030718471),(999,3318097),(1001,8523210791),(1002,74357830281905344559374511),(1005,3318109),(1006,1837521980522930254),(1011,454900949786730537),(1013,2662693),(1014,3285359),(1015,1148541615004664012),(1016,8892371098750474723463),(1017,8892362091551219982469),(1019,8560329705973257527462),(1023,1040457421293019305),(1026,77380144857964065217847501),(1027,140202833862860),(1030,508962288129548305),(1031,250093509938992619872183500836),(1032,14647106647829904506884),(1085,43985364615173),(1114,33853465129440271045066768),(1133,463922444504809545),(1134,463924093772251215),(1135,1148540514956067020),(1136,1040478),(1137,51682885672982),(1138,59379802611780),(1139,69825297309718),(1140,108313439240333),(1141,9408879927867479834831),(1142,463909248217432086),(1143,463922444504735766),(1144,30239925592105),(1145,143617669242663352779558404100),(1146,69827176570983),(1147,1153061708313116883),(1148,990911775527551116),(1149,8254840854),(1150,51682885394454),(1151,3691421718),(1152,9408852906269715611798),(1153,8523579452),(1154,118211795820677),(1155,99510097608728),(1156,60480052568134),(1157,192970331111500),(1158,106113677860960),(1159,77077323035185857238147232),(1160,977365238222061640),(1161,977365238222078024),(1162,64987179143083960426365063),(1163,454910297179234340),(1164,8597047484457519939624),(1165,8707894651363880632489),(1166,74357498236005668642955430),(1167,8523368657784919367830),(1168,8523726942),(1169,968384434159108228),(1170,1022440824767094985),(1171,1040494),(1172,8449622213886123122823),(1173,9408852905719019782279),(1174,10805780544),(1175,3172948079714691497988),(1176,12953264168),(1177,10268180520),(1178,990910679573176521),(1179,802215371554238147716746117124),(1180,3320765255823988736044),(1181,1148550412171165868),(1182,120960709206169),(1183,14647138180724011745284),(1184,84116263829544),(1185,8560262140434176327816),(1186,118761551667401),(1187,140200551833772),(1188,1026904285508378648),(1189,69219120699707186621096105),(1190,56631627382820),(1192,1013428673683046536),(1193,8523620443),(1194,69826572509278),(1195,1144045712428294318),(1196,981903480318476494),(1197,1126021967399051411),(1198,118207768879236),(1199,100615582834820),(1200,1148550411634647206),(1201,508942496047562769),(1202,8560320698775009566884),(1203,9076816018191838306482),(1204,201766424133708),(1205,33854018585810625662386222),(1206,70126147164355522254413862),(1207,8523595827),(1208,69825297047590),(1209,900803498021822473),(1210,35187996393496),(1211,2140029502323630850052),(1212,8855482116403384385732),(1213,117112082825309),(1214,32989040255012),(1216,67627213692964),(1217,572010484829143110),(1218,3691421734),(1219,7674768860557446594696),(1220,463926291520200745),(1221,508962289740324932),(1222,9224412492627606724791),(1223,454892702644117542),(1224,8523710556),(1225,8412616123095850721344),(1226,1080989267109191734),(1227,508960090381426720),(1228,633898146676441616215547707565),(1229,9445818464106941382829),(1230,9408924972660719100111),(1231,140204578291884),(1232,35737685065760),(1233,4685909891719534927897),(1234,67077793128493),(1235,83015275585544),(1236,454914145604223049),(1237,15905800284),(1238,16845873244),(1239,1080989268317151304),(1240,184665178586136593),(1241,328801260268757017),(1242,201764276387884),(1243,8412616117598292582454),(1244,67076383940677),(1245,1040433780048076967),(1246,508960089106333704),(1247,4169401049959085973529),(1248,436899746289025041),(1249,508960089106333764),(1250,60480052191270),(1251,67627213692996),(1252,12685058222),(1253,6174695484),(1254,50583239688252),(1255,454910296977907782),(1256,990895282853126277),(1258,756683907134595081),(1259,436895898602676292),(1260,108308070047826),(1261,247715573369208839),(1262,30240126844950),(1263,118761551708253),(1264,391851654179504150),(1265,8560320698775009263749),(1266,47833453846550),(1267,67077793423452),(1268,454892702174330888),(1269,7674638263316085088398),(1270,6174507059),(1271,72845455256526777146785932),(1272,1031445275444158597),(1273,3726571094801937383449),(1274,9224480046622218576019),(1275,936832844864536709),(1276,8191327264458348617881),(1277,67077793030189),(1278,4649007398023202455628),(1279,15301746797),(1280,120960776314949),(1281,118761685950660),(1282,9445818464106941358256),(1283,13825794191),(1284,328789163828887577),(1285,60480052420678),(1286,495452589698629654),(1287,572019281996005414),(1288,106115691372716),(1289,117657945956485),(1290,990895283725664401),(1291,77077544414117043620905126),(1292,74357239914028594649227462),(1293,8523409192380991725769),(1294,972895730301067411),(1295,56628540252201),(1296,59380540940324),(1297,1144046262788087982),(1298,38387490413869084560539692),(1299,463922444504735782),(1300,8781695141208258961583),(1301,67627347927110),(1302,77379554481080115515695264),(1303,77380144799411771631329440),(1304,77380144799408473029337248),(1305,9445746396066469306528),(1306,67077793423420),(1307,9076870067985173766183),(1308,62129185521700),(1309,118761551593565),(1310,508946894630887441),(1311,463926292795432998),(1313,9076811516241478590614),(1314,463918595878494230),(1315,9076843046387410083975),(1316,77380661366797577248817318),(1317,108307264643080),(1318,9408852906269715513494),(1319,8449626707038779580580),(1320,360328106927792145),(1321,508966136420106257),(1322,68009493737162027396350088),(1323,70126220906302428157116551),(1324,117659959222405),(1325,572019282331623472),(1326,1080943079768596521),(1327,9076816013242291151026),(1328,990895283188793477),(1329,56631627399206),(1330,9408947495607329104049),(1331,8855473062466562695209),(1332,62126769250321),(1333,6494006103054195196039),(1334,7084396500551491420312),(1336,8892375604550803497161),(1337,9076870068535266418886),(1338,1080969466973855761),(1339,8855301925678172479529),(1340,77380661402831873436532908),(1342,118211795779737),(1343,9408924968811891458255),(1344,117112149426308),(1345,508929300297359377),(1346,454896551270432809),(1347,66498778815166203975770182),(1348,508962287257034793),(1349,16040059002),(1350,77077913371529712034717846),(1351,4169401060404647960601),(1352,59380406648868),(1353,3136320334185749331972),(1354,508960089106317320),(1355,508960089911697440),(1356,31131979875570177766735876),(1357,1787959290313760772),(1358,4685981958111746252841),(1359,1837530776884428881),(1360,495452590638030889),(1361,3173083187703512612868),(1362,31131869195096938275454980),(1363,508942496047636512),(1364,25993934488755812022927364),(1365,4990027426739226818096376073879702),(1366,436899746759057433),(1367,30239925477401),(1368,27808430148951558582222852),(1369,15089819488501457166344),(1370,9408947493957323702462),(1371,15089819488502061203481),(1373,5838921747),(1374,3691192339),(1376,906210194089666827543739220009),(1377,53332421550148),(1378,572010485097603104),(1379,10773389486384832880644),(1380,106115690905654),(1381,8043627195132630155404),(1382,5570486294),(1383,105559626096665),(1384,77077913371529712034717864),(1385,6174507067),(1386,14966317178),(1387,463924644199129120),(1388,463924642386993193),(1389,9408812373322977894601),(1390,247606143699950350403966746630),(1391,8254840870),(1392,15089684372816524361732),(1395,247725470047715335),(1396,130299712094288),(1397,7969961829224622252167),(1398,12953329680),(1399,105560699969577),(1400,14646962519995230396420),(1401,2271751207637107473949635981131780),(1402,328785314934104086),(1403,77380661420849021798768812),(1404,572019282331623504),(1405,62129185767492),(1406,53332018855968),(1407,69826572492860),(1408,2751774725),(1409,2361457992901419450412),(1410,3984911086274843361324),(1411,68916889244808477935108256),(1412,6174416941),(1413,33853243727977340482420752),(1414,508962289740324900),(1415,14905216937577322717223),(1416,9408965508355497582782),(1417,30239120171033),(1418,69822679752751),(1419,53330676416537),(1420,167679415926828),(1421,33852284393686771224117264),(1422,59380406231045),(1423,77380661420849020725026988),(1424,1040453574143418569),(1425,981902929958609095),(1426,3959873574),(1427,3099395317541934088198),(1428,378330957209452548),(1429,9076798001594171465878),(1430,6778396717),(1431,25994783138088232987705348),(1432,56629546901545),(1433,118209782145156),(1434,77380661380308928101482672),(1435,29017540436006924584230928),(1436,9076798001594171441302),(1437,292764215503224854),(1438,92369177993301),(1439,59380540940356),(1440,77078245412924138787963070),(1441,55531578957860),(1442,6778691661),(1443,688378080897443154994013593618),(1444,6174548027),(1445,12282404928),(1446,8523595835),(1447,59380406452284),(1448,3431436710868706017286),(1450,9445881516150925017278),(1451,9076870067985376272585),(1452,9408924972110828986569),(1453,56631627014151),(1454,120960709206212),(1455,360328107062009881),(1456,1040449725718405270),(1457,572024229395554336),(1458,38386863166017186210103340),(1459,10219933115482406223945),(1460,59929625370656),(1461,30528808408999653504598053),(1462,972895727079120967),(1463,436892599463755784),(1464,463893304023654407),(1465,90712930852872),(1466,50583642480708),(1467,77077913200375332196450464),(1468,132504104681649),(1469,972895723387936791),(1470,572010484828921881),(1471,9408947495606255362220),(1472,454903699236519941),(1473,69827176439887),(1474,45633423810585),(1475,463901000940683272),(1476,463926292258414633),(1477,9408924972109419585729),(1478,116004651442244),(1479,999917878961684551),(1480,72846304000439192561197192),(1481,8412688192243150422148),(1482,77077913344508114605703313),(1483,609133602681357536392912240786),(1484,1824027674583752780),(1485,1783495277937418316),(1486,62129185620016),(1487,77078245480477032680317118),(1488,53331481591825),(1489,436900845800652817),(1490,9076798001593969721415),(1491,9076798001593969074199),(1492,68915708509054978114191514),(1493,7248511067),(1494,35737349496864),(1495,8560262142083443769477),(1496,12684460124),(1497,463901001410486308),(1498,633902378359595187678180262094),(1499,10133889062),(1500,8191327264457340936230),(1501,8191327264457543311495),(1502,8523395679932774531204),(1503,990904630581133457),(1504,15053002578593220976646),(1505,436892599463739424),(1506,328780366661992455),(1507,99517749035069),(1508,463926291318824992),(1509,55531914502217),(1510,12027664488512367419431),(1511,277331515718200808123054522372),(1512,56628540227631),(1513,463901001544548359),(1514,2089231806845254059076751080964100),(1515,56631426162767),(1516,14462814868921438027822),(1517,77077913394053208803508400),(1518,1148538315999994054),(1519,88255311515560969450618884),(1520,67077457584181),(1521,1076486768202145926),(1522,1013431426489106636),(1523,119859250946199),(1524,33853944789819433645621292),(1525,1992356458997280194564),(1526,436900845800595473),(1527,77379554490087314904653984),(1528,1035950524204638342),(1529,905307647540011140),(1530,122601385640006),(1531,508962287794004021),(1532,508962288934920252),(1533,1148550411634352305),(1534,454910296508121096),(1535,1035941177416278153),(1536,77380144830940816776732848),(1537,74357129233564152391721113),(1538,508960090515644448),(1539,508960090381033489),(1540,1035950523265114246),(1541,463918595744276548),(1542,30225949719762040749342724),(1543,38387933077173461364097068),(1544,120960977641668),(1545,12684615772),(1546,8892375604550803300525),(1547,69825498619964),(1548,508960090515800137),(1549,1062977070912282788),(1550,572019281391935567),(1551,1842020078028251140),(1552,232759931426677612220204130308),(1553,454917444139032612),(1554,8449622216635707965641),(1555,123709823836373),(1556,1035925232349929606),(1557,53332421566496),(1558,50581897322528),(1559,391858250309730311),(1560,391858252256043033),(1562,1013430876733325465),(1563,77380144799411771899830473),(1564,990910679573143685),(1565,463901001544704022),(1566,74357719601440902302261449),(1567,9408884439714182586569),(1568,9445881521099398504670),(1569,9445881514501254799550),(1570,9445881516150522241214),(1571,8523368657784919343254),(1572,70126147096801536703266948),(1573,1031443076219551945),(1574,574468863618817452035002777672),(1575,9076770979996205965462),(1576,118761551708365),(1577,53330676359185),(1578,1013428677710028996),(1579,9076798002144061571207),(1580,9076770979996205637767),(1581,328780366661992465),(1582,8523620439),(1583,11207630870),(1584,9482599337519362523272),(1585,72846340893922941463986312),(1586,8117549289861649940625),(1587,1130525566757953671),(1588,68010268698602297154412704),(1589,16108069005),(1590,8523751527),(1591,1031445275444158665),(1592,77380661308244735987212496),(1593,120960776315027),(1594,1031441426146336915),(1595,1044962122512498852),(1596,972865490711134217),(1597,972865490710093833),(1598,65289669010057028514816133),(1599,8781695141207319584934),(1600,508967235931873297),(1601,131957301805245),(1602,9076798003793396162695),(1603,508967236401635369),(1604,35737685082148),(1605,1040449724912705683),(1606,7674768869354546274440),(1607,8892253978219376681096),(1608,77380661380308926490812592),(1609,1062977070777794597),(1610,1049465172316979241),(1611,70126220906302428560302216),(1612,534855084371945943980223701127),(1613,77380661380308926557970608),(1614,4990042282019735149658621567631494),(1615,1031445275242733721),(1616,53332018872388),(1617,9076798003793396162710),(1618,7932955736241568268438),(1619,13503584177088541343783),(1620,1144037465621381325),(1621,30829748465705265861550086),(1622,98967322140813),(1623,1825632288867770111421064421892102),(1624,4362510368),(1625,423386197419933721),(1626,123708816703633),(1628,9408911461862038323398),(1629,1837528577726980174),(1630,9408924972660920205478),(1631,88859848212345678522023942),(1632,34155954870293305093595161),(1633,79171347292193),(1634,83569393803297),(1635,224855832567814),(1636,53332018757692),(1637,959366236768223379),(1638,51682885427225),(1639,302086084451810955135031590918),(1640,121510330745036),(1641,14832804046),(1642,67076383744045),(1643,9408852905718818726041),(1644,8449626711987856973988),(1646,50581092057133),(1647,391858251249369095),(1649,72846562344937562689806512),(1650,62129185718308),(1651,184668477859242001),(1652,125908511531209),(1653,490936345016475718),(1654,631423777755100336306609701014),(1655,69826371133527),(1656,1085497268072390852),(1658,1031445275242807497),(1659,8560320698774741164228),(1660,7969898756287098986646),(1661,9445746396616225054880),(1662,436884902009765913),(1663,8523364151435908554902),(1664,77380661380305078736593041),(1665,9445881518899099844731),(1666,123709555384530),(1667,62126769414176),(1668,77379554481080115246923921),(1669,123314603001751481291939888),(1670,47833453633555),(1671,463918595274121235),(1672,33539064520742),(1673,463901001477644326),(1674,495452590436966473),(1675,495452590638293065),(1676,9408965501757622247602),(1677,77380144799411771899814089),(1678,423386199231766547),(1679,9445746396616225063105),(1680,1085491219550249153),(1681,255042852133805447216663412740),(1682,4649011904371877331020),(1683,508962288800735305),(1684,8117526774615044055237),(1685,990909030104375495),(1686,9408839397120100843670),(1687,508966136890007593),(1688,2028451434957702893530010058014724),(1689,47832447107091),(1690,67075914219597),(1691,13503584176538181550119),(1692,234200375970807812),(1694,139652338819167),(1695,1080917243191697440),(1696,508966138299252772),(1697,53332622876752),(1698,391843407640846340),(1699,9408852905719624155286),(1700,9445818456959444689056),(1701,53332421533776),(1702,62127776063527),(1703,67076383842349),(1704,292766964148019217),(1705,10256777044790389964818),(1706,999917878961823879),(1707,8191327264454791602311),(1708,69826370789398),(1710,38386900045993434027507756),(1711,123709689569425),(1712,124809335447748),(1713,53332622811168),(1714,240187571441019956135555612716),(1715,30829305680793252013326340),(1716,1144037465621504206),(1717,463924642588205063),(1718,1071983720276615337),(1719,3320796782122099974150),(1720,8892402627796626940069),(1721,21761550277852453192908804),(1722,508967237542551600),(1723,436896997912944708),(1724,9445602264933595480209),(1725,495452587550908438),(1726,56628540252207),(1727,77379554481079565961142425),(1728,130306893258912),(1729,3542193746401240399948),(1730,61026586763311),(1731,572024230469533775),(1732,9445881521098123124919),(1733,7933005263191407771793),(1734,234200376306352132),(1735,1783478785128718412),(1736,13503521126143398363185),(1737,77078245480485829779841196),(1738,222854899623056136557652131844),(1739,990909029500354713),(1740,990909029500002437),(1741,47832447229977),(1742,963883583378350217),(1743,328789163828871185),(1744,59379802349605),(1745,454892702644117512),(1746,9076870068535266394247),(1747,30830929165428868883472390),(1748,3800484190580187258921),(1749,463901001410486280),(1750,34156176199688195385278510),(1752,216195324652494865),(1753,9445881521099197178046),(1754,1071984270166507591),(1755,30830486416546749686530052),(1756,103912372576357),(1757,3210048751038498021398),(1758,391851654179504153),(1759,549493036447842323),(1761,423386199232012307),(1763,9445746397715535364256),(1764,47833453879321),(1765,572013783363805225),(1766,122604069773350),(1767,1315079681447624741),(1768,55531914371117),(1769,1842007985816510510),(1770,70125630574459423940616337),(1771,31131795439656287464644612),(1772,27203708975713965023117358),(1774,25993934493259411985842180),(1775,72846304040972138493558980),(1776,161082346160172),(1777,17531343052985563626119172),(1778,7248502869),(1779,56628540153878),(1780,328789163828871193),(1781,3468379745757845430296),(1782,38085295888475773427105836),(1783,1035941177416278183),(1784,279808000370424894123485380652),(1785,292763116058746912),(1786,508963389520125993),(1787,8523710524),(1788,4685981954812271992864),(1789,255045269358156281734655688708),(1790,314470321470447075264389660716),(1791,572010485164728400),(1792,4685981954812607651913),(1793,1035941177416278159),(1794,255033179546553315131432206361),(1795,53332622925904),(1796,27203708975707365537005572),(1797,3959857188),(1798,14647174208971610841094),(1799,277317913642401565425711497232),(1800,572024229798355023),(1801,30527516988283608685920260),(1802,314465485176787228646323568644),(1803,6107603012),(1804,55531444805705),(1805,454917444138770437),(1806,123709890969806),(1807,436891499951816712),(1808,69826572558417),(1809,32946955137576299659534361),(1810,67077457748045),(1811,360328106927792153),(1812,68010268698602296885641361),(1813,143617668984422448746939432964),(1814,62126769537065),(1815,423386199433338905),(1816,7248535643),(1817,423386199433158681),(1818,1837530776884461600),(1819,7248240693),(1820,14610393325660497461292),(1821,27203708975711765798461486),(1822,218254266146822),(1823,7583834157),(1824,62129789599789),(1825,53330676457497),(1826,436895898468458528),(1827,391843405828792327),(1828,30829748429675369062522886),(1829,67077793497165),(1830,52232104517700),(1831,108308271325257),(1832,15053052131384536809549),(1833,69826572509254),(1834,67076048461901),(1835,7248511027),(1836,67627347927078),(1838,240189082819664412155060797484),(1839,15052980065543490486348),(1840,14647106637931078631428),(1841,391858252256043027),(1842,56630687752199),(1843,292766964819337257),(1844,508950742452011053),(1845,1787975784867184646),(1848,62128782958640),(1849,319784162456428548),(1850,12952436760),(1853,4649065948117497135180),(1855,37936372719621),(1857,1148541615004565708),(1858,14499388562457818710020),(1859,15101305038),(1860,123616465476733266517180420),(1861,52232909922372),(1863,69825297244231),(1864,69824827506767),(1866,9445881521099398504638),(1867,131945757810729),(1872,6107603004),(1874,2271877491727505767392287643779116),(1875,123616428434603792144596998),(1876,7248289851),(1878,12953329760),(1879,12953264180),(1881,74357498236005667501957255),(1882,3221561349),(1884,123705863905296),(1885,9408924972109151125670),(1886,118478493701241618152095750),(1887,62129655373895),(1889,3468402264857574277144),(1891,3136189716049170718726),(1892,1837538473264382023),(1893,490917101146767368),(1897,1148550411634647238),(1898,3763586205431351590988),(1901,9408695262138332397718),(1903,1783487578738401321),(1904,217709544120398),(1905,1927051767851252924138447939239942),(1906,495452588557590569),(1909,243207575561093124),(1912,30240126918697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c74189831b0e2d 0xa9405180c7169e 0x27c24c84950a0a 0x2d140f183f50196) (w 0x41a001c0170006 0x18c464340179576 0x28e3538b1e813f 0x35ba063c03b059d)) (q (w 0x328414d836719be 0x20aa065c499105e 0x40c419411d8f2e 0x7a6001884482e7) (w 0x331c101c29b19bd 0xa961738b3c843b 0x472130c2610ef9 0x1641e842a5854a))) (q (q (w 0xdae66e8adc80b3 0xa94176c2ed03d1 0x68431285cc854b 0xbc1e843f58c06) (w 0xa96152884a8867 0x1256353894714f1 0x1bda173c2e7108d 0x1b1634c82ab1276)) (q (w 0x21bc38bc1031061 0x87624c821c8e3b 0x2a6c0a08e470e1d 0x1c7410e882f01f6) (w 0x100c2bb8d8f07ee 0x1c8e00d854b0a9e 0x80c07e829b06d5 0x2ab4065882f0632)))) (q (q (q (w 0x153c001871d0e46 0x32e24c84bb0a96 0x6c6c78733002d 0xdae052802a802f) (w 0x33743b085b30335 0x102c3418d8f057a 0x217418c86d50da2 0x1c8e10e80168e3b)) (q (w 0x21bc39ac3190da9 0x351447d8e548e6f 0x126425d801b0e83 0x102c39b87350e8f) (w 0x25043a080168eaf 0x126425d801b056a 0x16cc3104763826e 0x1b443418cdd057a))) (q (q (w 0xb944a087370632 0xfdc3dd87fb0e46 0x1c7409b854b0a9e 0x126425d801b0ec6) (w 0x13523b7c003054a 0x307c0a087190066 0x1dee24c816b01f6 0xfdc3bd80171061)) (q (w 0x12ec00d854b0a9e 0x1a0c15e40178932 0x1864368819b0ef7 0x1cdc44783190c22) (w 0x20c2391c72310de 0x5c2018aad0e82 0x6c00182b50ec6 0x5e15284990976))))) (q (q (q (q (w 0x1dbc3b0865f0e45 0x153c0018d8f07ee 0x126425d801b0a96 0xa9400b80cb026e) (w 0x126425d80170eae 0xb7459e4017854a 0x1c8e00b80cb85be 0x4723a0c16d1051)) (q (w 0x1c8c38e82e50e46 0x126425d801b002e 0x20aa00bc2a50006 0x2a946db471d9862) (w 0x353c25d8e47078e 0x34e2391c49909aa 0x10ac38e40c7818e 0xf14336471d8932))) (q (q (w 0x8f46db85290c42 0x1c3c3808aa50ff2 0x5041a082cf0076 0x135455d80c70e46) (w 0x38c47508d4f1a8a 0x212438e8d250a1e 0x12ec00d82b5002e 0x31e1528b490932)) (q (w 0x31c287c2eb03d1 0xb0c34e85c8818f 0x217c0d28605061e 0x1d1c44588830daa) (w 0x31c1b3835b0816 0x12ec1ac82b50006 0x17e463b40c78932 0x17642fc888c8a53)))) (q (q (q (w 0x222c21584310b9a 0xaf40c585b31a4a 0x1b4475086830cfe 0x21bc39b83190c1e) (w 0xd6400b800310be 0x126415280c70976 0xaf42d98adc8e03 0xa6c39a831919ba)) (q (w 0x126425d80fd0406 0xc38088470407 0x12ec3ab82a5018e 0x31e24c82a5018e) (w 0x1df2380c4f919f1 0x31a188c311062e 0x40c43b471d8196 0x1c7408e47239076))) (q (q (w 0x1d1e3bd86d08e6f 0x1cd418c87578b66 0x211a3b1c2e510ba 0x1eac49b476f8e3a) (w 0x66c26a8765005e 0x337415e842b084e 0x3a8477186831a4a 0x1cd418c840b0da2)) (q (w 0x1cdc09b87630ede 0x126425d801b0e3a 0xb1400b82a50006 0xe5c26a4017818e) (w 0xa96081883c818f 0x31a38ec10d11fd 0x5dc40a40c78236 0x1d8e29880168e6f)))))) (q (q (q (q (q (w 0x20ac42484991861 0x14d42828d250856 0x1dbe2878763002e 0x3b823b1c76310a5) (w 0x32c3b747858ec2 0x1540a0476f908e 0x9ec142820c80ab 0x47615a811c8f0f)) (q (w 0x3934426476f8ede 0x43442284b90e02 0x1264692842b09aa 0x5ec2b885050006) (w 0x5c29a87630ede 0x1c062d18cbe802f 0x6c01c8e3317d5 0x39425d84d10afa))) (q (q (w 0x5c298849911c6 0xe40818ec68ec7 0x1dbe471849909a2 0x1d8c3cbce2f1055) (w 0x1dac3804763802e 0x110422186ec8e03 0xbb43b147998782 0x9ac11042ed9096)) (q (w 0x1de418b8615032e 0x168c050868b0d76 0xa6c394846b17a2 0x30343e88db707ee) (w 0x10941e28deb0e1e 0x39400d8cc70806 0x15ec25d8ec302da 0x126426880390afa)))) (q (q (q (w 0x5c09b853111c6 0x251a050c76305da 0x2d2c42342219336 0xf1620983e885db) (w 0x212235dc6b30a25 0x5c3cb88470196 0x1d8e12b83468e53 0x1ca6394850f108d)) (q (w 0x7fa3d7c1371d8d 0x1dc10c82110192 0x1094217838f15ba 0xaf425c8ee116d6) (w 0x1d543d7829b0406 0x414386870f0e3e 0xc24c831901ca 0x1dba03bc039026e))) (q (q (w 0x5c3cb8729002e 0x32400189328193 0x126403b84d083ff 0x1ca400b81ff11c6) (w 0x19b200bc0c90142 0x97c1a340778c6a 0x307c21283f68143 0x4042bf8ac51ac6)) (q (w 0x5a064c5510272 0x1dcc3ce41ff91c2 0x175c11e803b0396 0x126426a8d59059e) (w 0x8661b18d948407 0xe8431f845b10f5 0x1c343db880b06d2 0x1dac3b887730f26))))) (q (q (q (q (w 0x10b42eb823d0396 0x46437089710d6e 0x134401c80030dbe 0x72e00b88e30932) (w 0xda607d81010e31 0x7442ff8a8b052d 0x21341b4839d10ae 0x13543ce86b1071a)) (q (w 0x10be00b88490932 0x20ac217839706d1 0x5c26a81e90f3a 0xda43ce41e98932) (w 0x7a44188115002e 0xc10140cb8196 0x272416141e9802e 0x7a408b882a8407))) (q (q (w 0x18e436e40cb8196 0x7fc28780ca83d3 0x7fe20283d28197 0x474065c0cb108d) (w 0x143e10d82bc885f 0x1b3c36e86630685 0x1dae35883190e53 0x1dbe36e8d910685)) (q (w 0x10be42482e5085d 0x21123b8c4750b35 0xd0a001c003085e 0x18e4334442f87c2) (w 0x1e5e20283ca8ee7 0xc10e879d002d 0xe00181cb0196 0xaa00bca230bd5)))) (q (q (q (w 0x2a52065c5cd18d6 0x13420e5c0110036 0x32624c88e30192 0x270210ec6490bd5) (w 0x101c1e5449982da 0x1ebe4e389e68f3b 0x1dca3dac70f1b1d 0xda41fb47d187c2)) (q (w 0x1f96119820c8fc7 0x20a631a81c50bb5 0x2ba2417c6171b59 0x35346b3485f8c5e) (w 0x19bc214866890df 0x21ee19582c290f3 0x173243fc16718b5 0x16e2471c62306ea))) (q (q (w 0x97c3b948fb8572 0x24ce31782968ee7 0x172249bc64f0775 0xc42ee493b8d1e) (w 0x25c622283e6929f 0x24e24bfcc6b02c5 0x1df24e0c5350a5a 0x59c4b147598eb2)) (q (w 0x271e240859e92c7 0xfa24e9c47d0cf9 0x348a520c053071a 0xe344994a6f873a) (w 0x1d7e3af871e9267 0xffa53dc30f02c5 0x2a9623a8a8b8902 0x283255cc46507a1))))))) (q (q (q (q (q (q (w 0x23ca55fc115073a 0x940ac48f38322 0x26c60b489b0804b 0x6c2571c647052d) (w 0x6bc2e44227844e 0x191c1ff4ae586fa 0x2c7e32885ea95d3 0x212200bc0170bdd)) (q (w 0xea45714b3d822e 0x8344dd8b1e95c7 0x191c61e49bb8d46 0x1ce0b68072963f) (w 0x306a499c1b51265 0x115c2bf4b538bea 0x2fae02d814096d7 0x26f260dc17f01bd))) (q (q (w 0x97c18849bd80be 0x30f63288a289867 0xaf263bc6331be1 0x147c0aa4ca1831a) (w 0x3d429084b0996f 0x3d6157898d061a 0x286a186c05f03e1 0x15a4696452189da)) (q (w 0x2d5e3548b569437 0x238a4fcc4eb13f1 0x17ec57148e38c02 0x2d462048b5095c7) (w 0x1f5265fc6f91a01 0x17ec58f47d58d56 0x336e3538d92963f 0x344a349c6930d89)))) (q (q (q (w 0xe5c65746c5838a 0x33865498d30995f 0xfa2058c0330161 0x1a6416c4cf38756) (w 0x18c46db468d8d1a 0x87c3344cf98c6e 0x344e0de8da69a03 0xfa2691c9b50c85)) (q (w 0x522696c14100a6 0x147c0ad4d31810a 0x3262a880c89a77 0xe1a6a2cb1f07fd) (w 0x26ea1eac3d5081e 0x134a3c3c7871332 0xc40e64d5b822a 0x35be001884e9acf))) (q (q (w 0xd1a6c9c1d70419 0x30cc1a34d9584b2 0x13cc6844c33868a 0x169c2fb89649a13) (w 0x86c108866e9b5b 0x36de0b58df89b5f 0xb626e0c7151865 0x37226e2c947055e)) (q (w 0x45c6ac862f1b6a 0x31ba62fc11718be 0x389c4264c6f89e6 0x7ca6dac44f108a) (w 0xdfc1ff4ddb84da 0x37c60b583449bd7 0xf4a6fcc70d1d79 0x1e8c1b84e2f827e))))) (q (q (q (q (w 0x391e20183ce9c67 0x2f125f5c11517d5 0x37cc0f94bc5822a 0x349c1c787be9be7) (w 0x134c26b893f093e 0x349e4ad83fe927f 0x212272ac26f162d 0x8c06c4e5b9b36)) (q (w 0x119c02c4e6d804e 0x39be24f84d280b3 0x1cbc0844e778aaa 0x186c71c472f8e12) (w 0x3b7c22d866f0cda 0x6415e461b8f7e 0x12846e14e398e5e 0x39e601388f89b87))) (q (q (w 0x39f61378273102d 0xedc2f9844b00a1 0x103c21e83fe876f 0x46e08d8ae69d03) (w 0xb2c36f84cd0db1 0x23cc38a86b90aba 0x1f9a36cc29b0236 0x1dfc14348f39402)) (q (w 0x280614d8e38850f 0x2c9a573c29b1509 0xa6c61d4b27853e 0x38e664883fe9877) (w 0x3a3640a84651099 0x26c2513c1bf144d 0x82419e49b1822e 0x8d458d4e93840e)))) (q (q (q (w 0x2ae60358ab89d33 0x310274dc3590f41 0xd942dc4e9d8ac2 0x1a1468a4e9f832a) (w 0xe546de4ea391b6 0x197433c4eab837e 0x3a36746857e9d63 0x7b26edc06d1bb5)) (q (w 0x283a6b3c1f31ace 0x13dc6254a0f837e 0x2c1c37a81629d6f 0x2a1459387e68deb) (w 0x18cc1cd8908964f 0x3b0613783469d7b 0x172c2e685a70c15 0x7cc1ac860f0316))) (q (q (w 0x9c40368a510cde 0x1a6c2e5460b8786 0x3b0e2fb85c494a3 0x3a762cbf307cd) (w 0x30144264ec780f2 0xe342678d2c9d9b 0x3b3e25383fe9a5b 0x13dc04b860507dd)) (q (w 0x4647304ed186f2 0x1e4c11e8bd89cc3 0xdc25eccd17147e 0x345e1e883cb002a) (w 0x3b5e68b87a71b1d 0x1c7c38684a11cc5 0xf2c1e8801500e2 0x3722731c3951cca)))))) (q (q (q (q (q (w 0x3e438c4ed9872a 0xde41f44edd81fe 0x18144b24edf8c0a 0x4c00a85ba9dc7) (w 0x3b9e1ca89b2802b 0x2912774cc1f0f59 0x84452d4acd959a 0x11c423e83fe94b7)) (q (w 0x2e060328b809ddb 0x135a777c01b079d 0x3472779c115073a 0x343c6fd4d1d8942) (w 0x5fc7144dfb872a 0x345633f8d149c53 0x1c341af8065079d 0x10c42ad8d250fbe))) (q (q (w 0x30c450684d7093e 0x343c1ca81171cca 0x3bd60d288468fbf 0x1cba77bc26f1bd1) (w 0xe142e54ef981ca 0x2c6413b4efb835e 0x2e8e0b68ba29633 0x151a77ec3611315)) (q (w 0x564208858d0a32 0x33fa2a3c0e102c6 0x13b426d458d8256 0x26641064cff8aca) (w 0x1af435f87d50bd2 0x19145fd8db30d2a 0x166a6d9c3350df6 0x14c43684eff82fe)))) (q (q (q (w 0x129427384da9e03 0x3c160b6832c9e07 0x3a539c64714e5 0x3fc3874f07975e) (w 0x3c2e00981ec9e13 0x1cba715c1b71c55 0x1882770c70f1dc2 0x1a142684f0d8816)) (q (w 0x19a2787cbd7084e 0x38ac5784f118c22 0x2bc614d80f901fe 0x17ac2f4804f03b9) (w 0x3c5600188509e27 0x2e9e0a08ba707a1 0x212c78bc1671029 0x3c6e02782d89e33))) (q (q (w 0x136a78ec5611b11 0x8d40f94f1f874e 0x27a60c9806f13d2 0x3c8621c841307fd) (w 0x3c7e2b184ed1e3d 0x17ca791ca9903e1 0x2fba6c9c5a71b26 0x17ca5f7c4ed0ac6)) (q (w 0x3c9635484db0d36 0x4c267fc6a519fd 0x146c2b74f278012 0x1b8228dc4dd09c2) (w 0x3ca62a986e18c6e 0x32e21dfc4d9077d 0x2b72795c64f0766 0x502796c6190c22))))) (q (q (q (q (w 0xe746de4f2f8022 0x2d243bc4dbd838e 0x61c06f4f31985a 0x3cd604988149e67) (w 0x3cde769804f12c1 0x1b52650c31d1941 0x14ac1fb4f398c1e 0xc401985dc9e77)) (q (w 0x37625adcb5b0282 0x3da6ecc9cd1692 0x3cf625682b1025a 0x504150803112ed) (w 0x2cec16582cf1e5e 0xc4424977957a 0xc44b4b3b910e 0x182e233860a9e7f))) (q (q (w 0x3d0635a86b3105d 0x236a196c1670659 0x237a7a1c49f0aaa 0x316478348df8ad6) (w 0xeb43548c8b09e2 0x1ec4592877498b3 0x8540f64f45873e 0x1dd27a3c18f1442)) (q (w 0x1e3c40082cd0542 0x3d260018f450c82 0xb2401980ed165d 0x6fc3628dab059e) (w 0x159447b8cfe965f 0x3d3618c83429e97 0x13427a7c4ef0b39 0x1e5a7a8c49f0a0a)))) (q (q (q (w 0x10346c147978812 0x242e48585589ea7 0x1b527aac26f1e21 0x13827abc4c70a4e) (w 0x1ab409589f91812 0x3d5a604c4eb094a 0x31a27abc3590b66 0x4145544c698a86)) (q (w 0x39aa554c29b01fa 0xe642ef4e6b81fa 0xef42724f59838e 0x3d7621c83bc9eb7) (w 0x3d3a516c53f1459 0x2d727a7c6fd0aca 0x2392525c13f1496 0x13927afc35b0c2e))) (q (q (w 0x2f342ec4f618262 0x14ac5d54bcd8bb6 0x3d8e38386ee9757 0x290a7b2c541098d) (w 0x103c0704a438aca 0x16627b3c3870836 0x26427b4c55f0a72 0x15046134f6b8c1e)) (q (w 0x1ca635887289edb 0x1c5424f85551ab5 0x3fc08180f90a6e 0x29ec36747db8fb6) (w 0x3d7a53dc60f18d6 0x40438a4d5b8a6a 0x139c2614f5f81f6 0x3dc635889e69edf)))))))) (q (q (q (q (q (q (q (w 0x27ec18e81970ef5 0x34661548d189ee7 0x1342527c223149d 0x15ea7bac49f1c62) (w 0x3d927bbc4630a96 0x157c62b4f6589ea 0x243e0c2890e9ef3 0x1af435f87871971)) (q (w 0x310432285fd0d2a 0x1a0426a47878df2 0x1a8429183fe9973 0xc227bdc5a70766) (w 0x25e27becccb0952 0x841f44cf799ee 0x171411584130362 0x39c4370422b92f2))) (q (q (w 0x1b8634089a88827 0x2ca27bfc0f90e19 0x2a127c0cabb1b36 0x245c25d49ed93da) (w 0x19402e8dfa922f 0x3e0e1c787ba9bf7 0x11647c2c5330b01 0x3e261d98a729f0f)) (q (w 0x130a7c5c26f1ae9 0x10fc06b40298052 0x188c2e2443f81c2 0x3e3e13781ec9f1b) (w 0xdb27c8c26f1e99 0xa6c644436d8f4e 0x14542208dea9f27 0x1aa42528bbd09c2)))) (q (q (q (w 0x2e1e0378b869f2b 0x2e9a784c0f91e11 0x3e662a48f9780de 0x286635483b31431) (w 0x37b27cdc4e307fd 0x168c2ee8909047a 0x271e29f89c69bdb 0x28c44e38f6907fd)) (q (w 0x87c10a83489f3b 0x276e02e89da9f3f 0x5627d0c5a70fed 0x14640aa4fa381de) (w 0x397e72f857c8a33 0xfa27d2c4a90985 0x369a7d3c3b100fa 0x15046374fa98856))) (q (q (w 0x15f4213846a9f57 0x13cc2cb446b8b02 0x56c18081629f5b 0x1efc770873a8603) (w 0x3b86387845308b6 0x328a7d7c40306e1 0xeb46ef4fb18abe 0x3ece29e84c09bbf)) (q (w 0x2cd27d6c5411f59 0x2cc2c04fb58df2 0x189c4e94fb78a62 0x3ee609284e093a7) (w 0x137262ac37f18a9 0x150c0554fbb9eba 0x94c05d40ab87f6 0x3ef622289f684a7))))) (q (q (q (q (w 0x234239897113ed 0x3e762738f9c92e3 0x9fe339827f0cb9 0x1b327dfc2a11c55) (w 0x9c46d846e18dc2 0x9fe13f867c9b63 0x3d227e0c2670cdd 0x11f46004b2f965e)) (q (w 0x3de15980f69803 0x145c7ca80f10d41 0x1aa425284c10986 0x1aa47c440f18b4e) (w 0x130e3118cf08567 0xef2078c00b01e1 0x94a642cbdd190a 0x17438742538896))) (q (q (w 0xc4394f8980ca 0x13bc27a887390ea 0x129427584da90eb 0x3b8e0d38ee29f2b) (w 0xeea601c6ad1805 0x2dfa7e1ced31e6e 0x1aa47ca4fc58d4e 0x3f2637d8c409f8f)) (q (w 0x345a7e5c62519e1 0x168c57d4fcd8f4e 0x2f4e3c78bd29f9f 0x169c2fb824d0bdd) (w 0x195c32d86a9075a 0x3f460468bf28caf 0x32a27e9c2a105f9 0xa446bc4ca987f2)))) (q (q (q (w 0x275e1ad89d69af3 0xf2a159c5f50565 0x154c22886db085a 0xf4c01983a49fab) (w 0x11442bd4fd78796 0x2ac27edc5531fb3 0x1a945bf4ab18202 0x311e1dc8c469fbb)) (q (w 0x3f7e04183ab1dbd 0x137a6f1cdd11bc5 0x14fc1ff4fe18d52 0x16ee10b85ba9fc7) (w 0xd1a7f2c6ff138d 0x84c1a343e387c6 0x316e0b48c5a9fcf 0x2d725dac6bd1769))) (q (q (w 0x1bec5aa4fe9870a 0x3fae14a842096ab 0x25da7f6c00b11f1 0x5fc2cb4fef8426) (w 0x3fce7c487be9fe3 0x3fd65e4870f1e61 0x2d8232dc2510cb5 0x2aa7fbc37b1666)) (q (w 0x3fe60bd80ab8016 0x3fee013841b070d 0x3c3a7bfc0ff1efd 0xf7c5ff4f0f884a) (w 0x32821efcc4f09c2 0x2102270c9a50d06 0x23825ffc82d0c16 0x11045cf4ffd8aaa)))))) (q (q (q (q (q (w 0x15046844b9f8776 0xec47594d0982fe 0x196c2f54fff8d56 0x1aac07a82d1128e) (w 0x400e16a871aa003 0x28a4802c25105b1 0x4002803c6ab03ae 0xbfc1ff83bb14e2)) (q (w 0x1aac3fb82d90886 0x82400682a90b4e 0x3cc25684a90d2e 0x35143155001895e) (w 0x17242e38419070e 0x169c35580f50582 0x12a434b82090016 0x17aa07ac4af095a))) (q (q (w 0x1aac07a82d12002 0x29c41dd40f58b4e 0x110c511812d07fe 0x343fb85eb05b2) (w 0x1a844cf83070d82 0x1aac2d382a901ea 0xc2480182090416 0x3d62d386ab01ea)) (q (w 0x6ac2e3822d0585 0x169c0eb820d05a3 0x2312257c0f50552 0x214c69e892109ae) (w 0x25e41ea83d70b2a 0x11fc1fd851d1a56 0xeec35087030d86 0xb6c086812d01e6)))) (q (q (q (w 0x83461e821d200e 0xe34221862f05a2 0x3d425787f70bd6 0x169c355800b001a) (w 0x12c452f40f58552 0x18941fe82c3041a 0x6bc57285c70776 0x249c45d43d78012)) (q (w 0x18aa257c8510006 0x17242e3838305a2 0x76c00781af07ae 0x1aac2f585e91452) (w 0xf5e07a82a90b4e 0x6bc3958fff070d 0xfec31589790b8e 0x1aac4cf86a10962))) (q (q (w 0x191407a82a90b4e 0x169c16846c187ae 0x18bc2574a298552 0x12be51486c107ae) (w 0x1340078ae50775 0x75c32990070fee 0x3d415485a7095e 0x3e341ff43d787ae)) (q (w 0xc1c35084a71bd6 0x179c1dd804d05b2 0x1f5460a820d0552 0x191c35583d70b4e) (w 0x12be0d7800e8777 0x278c00746c183b6 0x1b060ed86c10fab 0x169c07a83bb0bde))))) (q (q (q (q (w 0x1f521ddc6ab07ae 0x17aa3eac00f035e 0xf5c07a85a70d82 0xb444a346c18d56) (w 0x13480382d91446 0x169c3ea81db0fee 0x1aac1eb80f50552 0x2b9400743d78d82)) (q (w 0x1b041eb83bb1ffe 0x3aca1ddc0f50b4e 0x18aa1ebc6ab0772 0xe0c2e383ff0c8e) (w 0x1b062d3800f0e56 0x259c36084af0b91 0x17a40eb8a29041a 0x3d415486ab0bde))) (q (q (w 0x1b062d383bb07ae 0x8340eb821d0c55 0x171c1c183ff12ce 0x28a400781af0b92) (w 0xf5c07a82a90d56 0xeec36083b30b4e 0x18a44a386c281eb 0x2162183c3fb060e)) (q (w 0x306a1ddc0f50bea 0x2f1c4b146c18906 0x1fdc16d88928fef 0x20d44318a830316) (w 0x25cc1e847f78552 0x27541e84a2388ce 0x1fdc2338a23105a 0x329418386a08fef)))) (q (q (q (w 0xac007812d095a 0x7cc0c585cb18d6 0x25cc13789b306b2 0x207c40b881d1026) (w 0xaa42d3809b0fee 0xee41c685f90bee 0x3d42fa85e505b6 0x6ac43d43078d56)) (q (w 0x5443618947102f 0x12b438d8ca50d42 0xaa42d386ab025a 0x226460b88a08e37) (w 0x23e465a8165068a 0x2a41fd894702aa 0x33c06a825490f7 0xc8c20e887b11f2))) (q (q (w 0x172c187832b1392 0x6bc1c1802b0586 0xc1c054871b001e 0x178415485a705b6) (w 0xfec1dc80f50bca 0x2ffc40940cf8776 0x1fdc40a40d5906a 0x137c280815b02fe)) (q (w 0x118c434430785a6 0x275403783cb02fe 0x218c55388928e37 0x1c6c2ca883a8fef) (w 0xf2c1e7844f08c6 0x1c6e0ad81650fee 0x1fde0a089d50fed 0xc1c16c84d90e35))))))) (q (q (q (q (q (q (w 0x145c28e830f0e06 0x1a8416186bd0a46 0x172c25583591ff6 0x169c35581af07fe) (w 0x17e42fa85f70552 0xecc07a85e5071a 0xc1e06782db0776 0x3c2568f7b1e79)) (q (w 0xee415486ab060e 0x320c1614307819e 0xaa406783070b7e 0x3eba067c0f50bea) (w 0x7410b819d0fd6 0x26cc1a18de916be 0xad416d889504de 0x16fe16d8894860f))) (q (q (w 0x21944518307106d 0x16ac1dd82df019e 0x3d41c685f90bee 0x307c24f84d4819f) (w 0x114c3d187ad0f1a 0x2d7c00e8faf08b6 0xc1e13789b31bd2 0x22c41c688370b7e)) (q (w 0x16ac43288a305be 0x33c07a85f90bee 0x20e46f488a48b7f 0x16fa2f2c00310ce) (w 0x22922dfc0cf1e2a 0x1c6e43388391366 0x16fc45c80031185 0x33e07a85f5019e)))) (q (q (q (w 0x20ac42283071099 0xe342fc85f70b56 0xeec16f80cf0966 0x14085430781ea) (w 0x1ce4334823d039a 0x1e8c3d6860f0ed2 0x62c00e8faf0b96 0xd645048de916be)) (q (w 0x20e4452871b04de 0x16ac162830710ce 0x17dc15a85a70b9e 0x33c259838d0bf2) (w 0x212c1dd80f505be 0x145c0f3400585b6 0x13120e6cfe91df6 0x3dec0f3c37f0a8a))) (q (q (w 0x734007812d1996 0xee41d984a50d42 0x169c35580cf000a 0x12940f340058552) (w 0xffc2b586c2819f 0x3df42728523019e 0x1a84002812d1996 0x1aac2d382a9094a)) (q (w 0xb0c20e8c82819f 0x7367f481af1df6 0x329422386e70cb5 0x4bc0ed84e50be6) (w 0x33c00741e78d56 0x129435081e7039a 0x17d415485a70d56 0x4012067c00501ea))))) (q (q (q (q (w 0x1aac1068d9303ae 0x209a0e6c0050552 0x79e436889f065a 0xaa47be88170399) (w 0x79a183c5a70d56 0x79e4158f190fee 0x113c6438e271159 0xd6427f817f1b8e)) (q (w 0x1c0c28e84c518e6 0xc0c25486c308fe 0x285c415884b108a 0x1416a85f30c5e) (w 0x43409182db03ce 0x17d42fc80cf060e 0x27d418180f50bee 0xcb619585a70d56))) (q (q (w 0xa4262854109fd 0xcb428bc2c30b82 0x48c25480cf0552 0xcb607a85f7060e) (w 0xaa4196830f0a2d 0xc1c09184a9019e 0x285a183c0f50bee 0xaa440b432d8d7e)) (q (w 0x5fc6da8dc68b7f 0xb0c18781e71056 0x13041ac85c109fe 0x11fc086851d098a) (w 0x17e42fb81cd0d86 0x169c15486a1019e 0x3d42fa87030d56 0x11fc181851688ff)))) (q (q (q (w 0x1407a85f7065a 0x169c15486a1019e 0x12bc161447f8d56 0x178c0ed8d930606) (w 0x1407a85bf08fe 0x169c15486a1060e 0x79a181c2df0d56 0x131c27f8be7196a)) (q (w 0xc3c0868c830a8a 0x129c6f582c10b96 0x20ac77b884c83cf 0x62c422884b10b2) (w 0x194c16f81e70586 0x1aac6c981cd041a 0x17e42fb82a90b4e 0x33c00280f50bea))) (q (q (w 0x62c10140cf8606 0x2134037826f03e6 0x211442588591056 0x80e0d58cd883cf) (w 0x33a181c9470cb5 0x17d40f382070416 0xb6c07a85f70bf2 0x1b0a067c2df0552)) (q (w 0x140418485231a8e 0x12b450e8f3d0d42 0xb6412889c883cf 0x62c0da82c30be6) (w 0x79c41c85e51412 0x9bc00182a90d56 0x79c096885083cf 0x17dc2d382df0006)))))) (q (q (q (q (q (w 0x33c00280f50bf2 0x4bc42841e78776 0x39b478c80d484a3 0xc3c553816504a6) (w 0x3c0d782c30b96 0x19a4227860f04a2 0xb542f9862f190e 0x17dc15485a70d56)) (q (w 0x9bc00182db000a 0x3d42fc83bb0bea 0xb62128c1e705be 0x6d41db85f30606) (w 0x7cc0f6800f00a6 0x1aac0c581af0356 0x3d42fa82a90b4e 0xcac0e64005800a))) (q (q (w 0x94400282c30646 0xeec13782a903ce 0x3d42fb884c800b 0x3d42fc8845000a) (w 0x14067884e800b 0xc41c40059696 0x3d678a884e819f 0x57a0e6ca5d14ed)) (q (w 0x1084104859317ce 0x172c1138cad0362 0x13f427f8deb0a7e 0xffc0028127025e) (w 0x1aac2f785f70ffe 0x1420f3c1db0b4e 0x1084241809b0172 0x5f414a409b8a7e)))) (q (q (q (w 0xbdc1ab85450842 0x129427286eb0dc6 0x17bc2fb809b09fe 0x76c35585f30ca2) (w 0x142d385cb195a 0x1ba416c409b8ffe 0x15141ff40b98d42 0x554068815e84a3)) (q (w 0x108414a807900a2 0x293c04d84f504a2 0x89c65681b10412 0xffc0028deb0b96) (w 0x1aac2f785f70ffe 0x3c0f381db0b4e 0x13f46a3850080a3 0xcd416c869f05c6))) (q (q (w 0x219c7c8889680f3 0x150c632409b9186 0x230c44b8c811042 0xc2b88cd71226) (w 0x3cb47708c8681a3 0x1b5400c80fd0572 0x208a14ac3190e8e 0xa54293853118ca)) (q (w 0x303214ac02d1902 0x244c664801b01fa 0x1ff478643038006 0x1d1c36a8cc7031a) (w 0x21b446585311992 0xb418c8303052a 0x21da14ac1370802 0x21f4438885d1f16))))) (q (q (q (q (w 0x89c2e54295852a 0x207405485471ece 0x22646ba825714ea 0xa54430889f1126) (w 0x16ac0a2814701a2 0x1e417b85f30c5e 0x169c35585ef0bee 0x1400781db0ffe)) (q (w 0xffc0f38051109e 0x161c47c4051801e 0xbdc27f86fd0146 0xabc16c8127025e) (w 0x10741068947065a 0x19440288c6b0c52 0x17bc3ff85f30bee 0x76c00285a70d56))) (q (q (w 0x1712028c00f07fe 0x13f431480799bd6 0xabc2f08651041a 0x1bf434682d90dde) (w 0x28e2d386ab066a 0x684068cdc50419 0x1aac2fc8529187a 0x13f46f582f7024f)) (q (w 0xec402680a3000a 0x1440ed83ff0772 0xec41dc84ff001e 0x3faa051c00f00a2) (w 0x88c3148545091e 0xffc0028cad0362 0x14402480430762 0x28c27a8deb001e)))) (q (q (q (w 0x1a341718f62828b 0x172431485e1128e 0x37ac27a81450b96 0xffc0ed85a70d56) (w 0x28c0078051009a 0x26e6b7809a828b 0x13ec00282e310ea 0xec405183b9028a)) (q (w 0x28c172800f00a2 0x26e04d887280a3 0xb94051c0050772 0xffc31485a700f2) (w 0x30f406882e3001e 0x3c02681db0d56 0x162c2c4898680f3 0x83412a809d0ada))) (q (q (w 0xb6437b86ef055e 0xffc35589470d1a 0xb9402480430772 0x3c0ed804d05c6) (w 0x26a03cc0790bc2 0xb941dc800506fe 0x216204ec00f05c6 0x104426340d19f22)) (q (w 0x29d46cf414581b6 0x2184449881d03cf 0x21b473e8f4c844f 0x2172068c22701a2) (w 0x34440c887103ce 0x293c0c58cad028a 0x142d3809b0b96 0xb9402480430772))))))))) (q (q (q (q (q (q (q (q (w 0x18a400782e30762 0x1441ff8079013a 0x26e0c488f880f3 0x362204ec0a3001d) (w 0x28e1aa81870ada 0x28c06b841501bd 0x40c42740a384fa 0x28c43980d501a3)) (q (w 0xcd434682d9055e 0x76c00286ab013a 0x10c1d883b907fe 0x1e40078049009a) (w 0x1a7c2a284be8093 0xb6419a82f6813b 0x1aac0248deb013a 0x1441ff81db000a))) (q (q (w 0x12603c800f009a 0x26ea028cdeb024d 0x106415785c70342 0x169c35581270172) (w 0x1442588d6d0bf2 0x76c1dc804d0092 0x1aea024c00f07fe 0x25aa028c49b0a5a)) (q (w 0x8e433184310a0a 0x10341a186df0dba 0xc6448186b117c2 0x2761bc8fca80f3) (w 0xc6019803113c1 0x1b3c3b7840d12d1 0x1b4428286b11206 0x249c47084310d62)))) (q (q (q (w 0x2e634480c68147 0x226444f878710c1 0x298c6538908818f 0x49e2468efe81ab) (w 0x3e020a2c17f1729 0x37241678f2f0076 0x3db44294189822e 0x89e3528a4283cf)) (q (w 0x15f42bf852b1ac9 0x3d7c3b242559ac6 0x2c544da427d80ba 0xd7c3ce42959b22) (w 0x1df43cb87151322 0x1b3a157c63d144a 0xc0e18d8343042a 0x133415085d305d1))) (q (q (w 0x2aec5668555055e 0xabe732839511c2 0x10a431083650795 0x33aa183c7bb086e) (w 0xc263cb8991080e 0xc1c21484330e1d 0x134424f84a11272 0x35743fe892109ae)) (q (w 0xc1e3be877f0ef2 0x3d3a1aac04d077d 0x1af478e435f830a 0xede2fa8a728763) (w 0x30021ddc4ab1ef1 0x12b47dc43bf8c02 0x10ce2768dde882b 0x254223fc4a51edd))))) (q (q (q (q (w 0x1a9c6d9448f89ea 0xcb634a832c895f 0x37ea258c361122d 0x78c30544cd80de) (w 0x36412280ba89f7 0x121c7da40bb81c2 0x1d1c3078c92848b 0xc641ac84b90e6a)) (q (w 0x31ac6c0830089fb 0x147647483008a2f 0x130a175c2eb108d 0x904789452986ea) (w 0x3a722a3c6770bd6 0x210a2b6c6f90d7a 0xc6c6a845879c72 0x267c12085ea8b13))) (q (q (w 0x11322c5c6a30d2a 0x3b54345459388ea 0x37dc10d897c8b7f 0x14dc4c845c1863a) (w 0x174e3c687d7105e 0xacc290837507fd 0x141436844338866 0x116472245e18d66)) (q (w 0x2acc02e83688bcb 0x108631384208c17 0x1ab4006812d1eb5 0xd1c13589768c53) (w 0x2c00680988ca7 0x1a3679f88948cb7 0x247217cc2f90595 0x1aee35485a70bee)))) (q (q (q (w 0x1b8e352856518ad 0x33ec2cb84750e05 0x6941ea85468dcf 0x169c35485e9035e) (w 0x6962fa8cf116a6 0x45c6188fa909a5 0x151e2158e8e87ab 0x1ba621484271241)) (q (w 0xf3a039c16b00e5 0x267a38dc3d11f5e 0x2340a447658ca2 0x1dbe2a08c388ed3) (w 0x23b223fc38508fd 0x31a4591479d837e 0x129c29c8c248faf 0xc601780308fef))) (q (q (w 0x37523ffc6fb1669 0x14f467a4817875a 0x36b41bc822a9033 0x11bc5d7422b8b4e) (w 0x1712413c5211043 0x30d21e2c375078a 0x2ee242ec4a70a72 0x2402430cb31071a)) (q (w 0x218e2778125095a 0x20bc432c5330d99 0xc4c5c182951272 0x2c542e786b1124e) (w 0x5ac1a3821312a6 0xfb214ac8571be2 0xda45e0486d8756 0x14d434289a890e3)))))) (q (q (q (q (q (w 0x1d146a948739796 0x1a2424d849d07ee 0x21de1318bac90eb 0x152c1fb8a9f1f09) (w 0x18b243dce350a9e 0xf4220fc22f083e 0x200c3c98f891c8e 0x346a401c6411002)) (q (w 0x25745de487d8df2 0x24260b58afc91d3 0x244e3088bab153d 0x245e1ae85ed07a5) (w 0xb2a48ec38f16dd 0xe04263495193ca 0xa0614582808703 0x25924b4cf5f0ef9))) (q (q (w 0x25ae34d8c490042 0x1c624b9c4510afd 0x18846f24977978a 0x27ba4dac7fd07ee) (w 0x2fd437b49bb814e 0xec24eac697092e 0x20141ff43b18dfa 0x2016322856d0df2)) (q (w 0x2636106899f1319 0x179e27285e70ded 0x177a4f0cf0f07ed 0x1b322efc2350472) (w 0x2796299857b080e 0x27be24580951dbd 0x26d2511c0a901b9 0x6c1b74a298efe)))) (q (q (q (w 0x1dfc3d38a9f16ea 0x2a5c2c08d071e62 0x1ae47e94a438142 0x297e30c8fc0949f) (w 0x9d2115c5f70455 0x188c33b40bf817e 0x29ce2a6882e94e3 0x115453ac54f0af5)) (q (w 0x21860df886094ef 0x3fc259ace191369 0xff45da4b4b8a82 0x1f5e27687d696df) (w 0x380a5bac117059d 0x3c841f54b95888a 0x28ba48dc6051236 0x159c3b84a2f8ace))) (q (q (w 0x169c2fa8f128ee3 0x243a5d6c6a30c8a 0x26e25dac5390ac2 0x2b7c36e49b98812) (w 0x1c3c30d4adf837e 0x2f065808b289773 0x2f162d385f51829 0x1bc25e3c4e71ed1)) (q (w 0x46a5fac6a30d7a 0x24417740b98172 0x118c6a140918292 0x2eec044800e97ff) (w 0x12242768a1d07ce 0x3fdc1f54089875a 0x303630887a09803 0x311a60bc53f0701))))) (q (q (q (q (w 0xa8c7df4c1b8252 0x30d62b48b6e984b 0x8fa623c24903c1 0x8ec31e81c50d8a) (w 0x15a44ad89228477 0x3fc537423f8d7a 0x135c340849f13ca 0x248e08b84d31a3a)) (q (w 0x27b24adc31515a5 0x102c5e74ad38a4e 0x1d1c36a85b318cb 0x1a0408284bb19ba) (w 0x324e14d85311e02 0x149c3658e9b098d 0x322c1d68ec4994f 0x2fcc0a44cc789e2))) (q (q (w 0x15a465147698ed2 0x14fc49a4bf38d4a 0xf9227cc4f9126b 0xb6c4234ca38756) (w 0x335e14f8dbe9997 0x13e027804107cd 0x18b224ac5650929 0xeb45d74cd9883a)) (q (w 0x158c2264ceb8bf6 0x38742cf4d07874e 0x1bfc0c08a331462 0x274a68dc48709da) (w 0x13cc3b749d38512 0x350e00188ba8edf 0x1dbc07a4d45918a 0x3d268dc8591a36)))) (q (q (q (w 0x359642c8d519a42 0x4b450e8fb11645 0x3e6a6b6c6ad09da 0x1ab4276812f0776) (w 0xeec6b6800e8777 0x19e21ddcd1b1aca 0x105c20c859f06a2 0x32940ea804f0cba)) (q (w 0x24ac1fc84870dfe 0x13b4575869f025e 0x2de43138eb0809f 0xcbe1978a110666) (w 0x1bfc097892b009e 0xcba027c3f9090e 0x16a4350432f87f2 0x30a410583bf0d86))) (q (q (w 0xcbc65283fb03be 0x121c25684ed1202 0x3c158812d0dfe 0xb8435685cf009e) (w 0x3ccc67388248667 0x6d40ef8c290496 0x24041ef832f194a 0x64c00782b1095a)) (q (w 0x233c027886b107e 0x121c37f86010bf6 0x211c17186ad09da 0x347a027c2e105b6) (w 0xfe4243827f083a 0x13c4e9849509da 0x104652427f8dfe 0x2e4450e869f001e))))))) (q (q (q (q (q (q (w 0x284413f83ad123e 0x121c37f804f13a6 0x13e1998b3309da 0x354213fc4f31269) (w 0x216468d83bb009e 0x14640b1404f909a 0xb6e19482b182b2 0x33d2197ce371271)) (q (w 0x47442743338a4e 0xeee2998dfc86a3 0x2b721efc0ff1c11 0xe0c1ff441781f2) (w 0x16a62b08bf48707 0x25da32ec6110dc1 0x30ca361c0ff01f2 0x329c548486b9732))) (q (q (w 0x120c2cf49018326 0x24d618d877e9257 0x23ca4bbcb431b05 0x1b0c1fb48f395a6) (w 0x15fc6b1852b08a2 0xd442346c38afa 0x274e3088d40806b 0x58a508c51902b1)) (q (w 0xe3c1834ad39392 0x2bae66984c0860f 0x247a5bcc1030069 0x2cc49c491f9666) (w 0x2fd615682c29723 0x32960a48d311d8d 0x2562653c54b1cdd 0x18443d749599432)))) (q (q (q (w 0xffc66983808f5f 0xa5c74083ec8703 0x27ec1974ce787d6 0x261401b8aa8865f) (w 0x30941674aa991fe 0x193c6214d1b8596 0xf361d283cc9887 0x347e0bd8e870b31)) (q (w 0x274a698c4a71f65 0x274e3088b4f1eae 0x2f82523ca4714ad 0x45c42849819302) (w 0xfc0258ce694af 0x3506541881c99cf 0x2a3a495c17f1255 0x11741fb4d518a62))) (q (q (w 0x35962a58e0688bb 0xb2c68d86191cad 0x360631b882e9adb 0x32f26c9ca9b11fd) (w 0x2bc43bc4cbd836a 0x45c16681b715e3 0x1e347194d9f8536 0x36d633281f09b67)) (q (w 0x3a0a6dfc4830b35 0x24ae495859919f6 0x143e18e850f0d9d 0x33ee14d8ca11b3d) (w 0x2bc614d8ca115e1 0x19a401d82350391 0x2d3c25c86d49b3f 0x37560bd859c9b8b))))) (q (q (q (q (w 0x37126efc54118e5 0x258c40d4dc58c22 0x11bc4364dfb911e 0x6fc7c7486d87fe) (w 0xc9e19388469bfb 0x345a701cdeb097d 0x7a704c6110c2e 0x18943044e33848e)) (q (w 0x10e41d989990cf2 0x19e435789aa8c13 0xa4464649998dda 0x71c4b449ab82fa) (w 0x17ec63f41c5838a 0x241e4838846838f 0x31fe37485530af5 0x3262646cd831ee1))) (q (q (w 0x10c7ae43a7874e 0x2e5405389eb01ae 0x3c04062899093d7 0x153435885310612) (w 0x1ad466b40c58aa6 0x9162fd82449933 0x25ca71acd0f1fe5 0x15a464249738a9e)) (q (w 0xab44234c8587fa 0x38e6295857c855b 0x305a287c6890a1d 0x343470a4c1789ea) (w 0x19b270ac30909ae 0x105a722c63907c2 0x27ec18a829d15fe 0x3e43874e478d62)))) (q (q (q (w 0xf247228e470ef2 0x17435889fb1c2a 0x8443bd4e15886e 0xc5c7cf834917c2) (w 0x174c2318a5e8ef7 0x116c1e94e479272 0x1ac40f44e6f9372 0x1e843e18cd69cfb)) (q (w 0x3f046978b030efe 0x26e4725845b0c62 0x37dc30d8e470e1e 0x10dc3588e7d105e) (w 0x186e7fe806700be 0x211a3d0c12916c1 0x6a4423432b8656 0x67e0cf88468353))) (q (q (w 0x211a192c325108d 0x68c42342c38586 0xb7616e88468347 0x211a16fc2df108d) (w 0xafc42342a98552 0xaae1558846857f 0x211a191c323108d 0x6bc42341ab8356)) (q (w 0xbde15a82f6835f 0xbc2179c2b505e5 0xad417742f1856a 0x6c615a81b085df) (w 0x211a160c2c1108d 0x2724423494b9296 0x29b653688469393 0x31225d4cba9108d)))))) (q (q (q (q (q (w 0xad43914c49856a 0x1a4e34988468e47 0x211a572cae5108d 0x3bec42346f58dea) (w 0xc0615a83009c8f 0x32b268ccd19108d 0x1f544234cad856a 0x80e10188468fab)) (q (w 0x211a28ec2b50a39 0x305442342d185a2 0x160028846982b 0x211a28bc2b50a2d) (w 0xad411541a5834a 0x25ae15a896a8457 0x211a048c2b50121 0x2f1442342b597ea))) (q (q (w 0x211e5698846978b 0xd5a569c4ef1909 0x10c44854bf58662 0x392e35886dd11c2) (w 0x39f6374854707a1 0xf4227dc65f09f5 0x2dba740c1f1146e 0x173265bc155196e)) (q (w 0x3a3e311867d081e 0xffa65dcdd31975 0xaac3504e9b940a 0xd9c3d74e9d8d7e) (w 0x18446f289c11272 0xaac19182c286cf 0x139c2528e029d63 0x1f5434d8c4a9c07)))) (q (q (q (w 0x3e941f283ef0086 0x2ce63528b3887cb 0x331a49ac3131269 0x1bda63ec3ad18fa) (w 0x193c2ff8f2505ae 0x1a6c34b84dd187e 0x331e1d686a909b6 0x3c37b85e3175d)) (q (w 0x1a5c26e8d5505ae 0xeb435484db095a 0x38ac18687148bc7 0x18646f08ac6975f) (w 0x14ec0a24ac78c22 0x13a456d4de18ac2 0x18c46ac4adb894a 0x129427684c09d67))) (q (q (w 0x17847a94ec58a82 0x2dd2763c9031bee 0x1a1c56c4ed5837e 0x1af42b486ec9dbf) (w 0x149c7144ee18d4a 0xb241cf8ede9def 0x1efa76fc1bf0e62 0x3fc09c870f1ac6)) (q (w 0x120474385949df7 0x17cc26c83b307fe 0x310437982d70d2a 0x191437c856d0f0e) (w 0x1401a42d78aca 0x1e1e32b8b5689b3 0x5021ebc3d7001d 0x2f4c4974eff9e32))))) (q (q (q (q (w 0x2f4e344849d059a 0x3b2a16dc20905b5 0x10444874ecb831a 0x12c21afc56506be) (w 0x17123d4c3610f52 0xdd61ba86230c02 0x20427881290291 0x3c4e2068620921f)) (q (w 0x24e212acb9904a9 0x16c0f94f1d96c6 0x181477a85cc9e43 0xfcc5e78de49e4b) (w 0x180477683ee87e7 0x29ce7228a72979f 0x13f618c84fd1991 0x3cb612e8d850cd9))) (q (q (w 0xb3c01c82a3023d 0x1cfc0df8b310592 0x3c4a799c779050e 0x8047058e370326) (w 0x3cfe35e83fe9e27 0x318652c8c6105dd 0x6b42e5822f0055 0x1e6466d8c60835b)) (q (w 0x129427b8c60845f 0x3d3e636888c98c3 0x371c46089831191 0x3d3c4ee81bf02f2) (w 0x5227a7c4a5092e 0x216c7a7810d02f2 0x31841c6884510b2 0x1a4434b84a5045e)))) (q (q (q (w 0xeac007869b035a 0x17dc1f384430882 0x3b4427b83ef0c02 0xbbc1bc8c751fa2) (w 0x62c3a34c619da2 0x225a7a7c62b0b96 0x3d9444c4f578632 0x3d3c7ab89830632)) (q (w 0x180424b885b0a4e 0x8bc64f83f9071a 0x1104007869b035a 0xfbc2fb84430756) (w 0x3f44768837907ce 0x1a4434b84a518ea 0x8be63082e309ee 0x6b4117862b1c8d))) (q (q (w 0x1a6c1fc83ab001e 0x13dc1f7860107ce 0x9441bc8c751fa2 0x8be1bc8d97094e) (w 0xd3e383834f05b5 0x5e43b482e314b1 0x1bb442d417989ee 0x1c1c0e6866d0c62)) (q (w 0x5e442c8919113a 0x62c1e187470632 0x16ac0d6862b0b96 0x113c7e886970d22) (w 0x11cc21e846f0a4e 0xde434d89790876 0xffc23884390456 0x8bc63a84a70822)))))))) (q (q (q (q (q (q (q (w 0xd3437b4179894a 0x5b469e884b0dda 0x6b640a85810af6 0x6c4376834f0ded) (w 0x18c42e5885b195a 0x9c4337866d0c1e 0x21a446488cb1046 0x10ec1158179035a)) (q (w 0x11c421e84730872 0xde4293841107fe 0x129434d86970d22 0x129c117846f089e) (w 0x97403b417998ea 0xde40bc8d9680ef 0x13dc1bc891a82f3 0x31d47e884a70d36))) (q (q (w 0x5e60bc81ad845e 0x232c46681cd0e85 0x22820e6c8691192 0x7342c08dff0e82) (w 0x2144293844f1d5e 0x1bb47578706839b 0x10ec1f585f7039a 0x11c421e84730872)) (q (w 0x5e464f841107fe 0x3f44117846f035a 0x1a4434b84a7094a 0x3adc27b8c7506f2) (w 0x23c4b58c4a82f3 0x14a41e041ad86f2 0x318c1ff41cd87f2 0x312400783750106)))) (q (q (q (w 0x27c4639869b094e 0x8ae3008379097e 0x312400784711fbd 0x18041bc84a907fe) (w 0xffc2388ca2845f 0x14f41178c4a869b 0x2f3a1a7c22b0a8a 0x8ac29e834f035a)) (q (w 0x3a0d6c60106f2 0x34c434d834d15ca 0x3e9430089451896 0x221a0d6c379035a) (w 0x2062115cb3d14ae 0x16021a6c3ff094e 0x14f46b0434f8666 0xccc3a343c187fe))) (q (q (w 0x11f41a643338632 0x13cc429434d88e2 0x20c67943eb835a 0xbc21fcc00f07df) (w 0xfa42208b7f19b6 0x1bec1df42f18c96 0x15245bf43bf851a 0x11ce0268f1a8823)) (q (w 0x11f631281ab0b99 0x83400781d90439 0x1d0662e83ea83b3 0xd3c3488b1f1d9d) (w 0x188c1f588c10b4e 0x1ecc76f81ad09d2 0x15cc2a98b9b0aea 0x219c4c8853311c2))))) (q (q (q (q (w 0x5e41e187411072 0x183c1f581ad09d2 0x2e6c07f8d92869f 0x37dc187894b11c2) (w 0x20e44c885270a66 0xfac0d684e902f2 0xfac62e834f0c1e 0x23046be8bd4869f)) (q (w 0x1d0614d80ff16fa 0x3a43a08c5d1071 0x1ac42e08e0b0d16 0x13a40bc8f250536) (w 0x168467883eb035a 0xd3c2e6818b0b8a 0x17723a0c60106f2 0x1d0e0df81ef1482))) (q (q (w 0x1d0462e88671182 0x33c42e685a10316 0x18041bc834f0b8a 0xfac1a681ad09d2) (w 0xde43a18856869f 0x1d06422834d0c02 0x329c2ea886507a9 0x1a1c08b8c31059a)) (q (w 0x38ea1eac6850cfe 0x7b4299852b1a22 0x237447886cd0d9e 0xf54416883f037e) (w 0x168466f85c50c1e 0x1d04343867f0d0a 0xfac30083790786 0x3aa43ba43d582f2)))) (q (q (q (w 0x190437d88011066 0x95c36282110cf6 0x18bc1f4805303e2 0x2b642ed838d0736) (w 0x20b4421883f037e 0x15d469645d58cbe 0xb343448e571862 0x215a3a0c1171966)) (q (w 0x183c3a08845037e 0x17342d0860f0baa 0xde41ea818b12ca 0xfac1a6860102f2) (w 0x1a4c35043d5869e 0xffc64486af0a2a 0x1d0472b86cd1066 0x90412485270ffe))) (q (q (w 0x25847678cf5036a 0x183c61f8bad0d46 0x33c404e818b10b6 0xf542d38dad0a52) (w 0xfac1a6860106f2 0x2760bc82c5069e 0x21421eac68f1569 0x2760d684e9013a)) (q (w 0x14560c58f931de9 0x14a60d684e910a1 0x175641581171dfd 0x1bec1f489ef00a6) (w 0x5e41ea86ef17e2 0x1a3c29481ad09d2 0x2741f785a70d2a 0x192c1bc8601069a)))))) (q (q (q (q (q (w 0x14c04a85d48d43 0x2741fa833102f2 0x1e622eac52906f2 0x17541f481fd0ce2) (w 0x13a41f786a1188e 0x274162834d035a 0x17342d386950d1e 0x238c1e0860106f2)) (q (w 0x104449143c186f2 0x1a3c42b85151096 0xf044158ef50b4e 0xde41fa83eb02f2) (w 0x216a1e0c529013a 0x8ba1e0c3c1069e 0x366c77a422f894e 0xf0404e860112ca))) (q (q (w 0x14f42c343ef8a52 0x20cc14686fb19ea 0x3bd411783ef0a2a 0x25941ba8ee310b6) (w 0x5e41a7809d0782 0x3ce42e6409d8c02 0xccc18c818b069f 0x12f4293860106f2)) (q (w 0xefc2c343c1835a 0x5e436b853d0df6 0x210a1f7c28d0c02 0xf0441983ef18ba) (w 0x6b427481791072 0x33bc42843c187d6 0x183c33b862f07df 0x180442d828d1322)))) (q (q (q (w 0xfac1a681ad09d2 0xefc6488cd08823 0x149c30084110df6 0x255c1f443bf851a) (w 0x19f433981f904f6 0xccc44041f98e0a 0x19dc32582508667 0x17340fc853d03ee)) (q (w 0xd34279860119e2 0x7de0d683bf06f2 0x149c0fcc6af0d99 0x27d41fc8cd084a3) (w 0x62c19982510b7a 0x188c0d3809d097a 0xd341df81f70c1e 0x9461bc8601035a))) (q (q (w 0x944353899110b5 0x12f4293809d0666 0x7dc30783bf035a 0x3c642be42518316) (w 0x192c04a8cdb0a92 0x149c29e83ff05e2 0x2b3c2be42f18d2a 0x149c27482f11a7a)) (q (w 0xbc439a888085e3 0x188c128893b12ca 0xf041df81f70c1e 0x18040bc837907ea) (w 0x2741f5834d035a 0x1bec42541f78a4e 0xffc32586ef04a3 0x216c34a89470a7a))))) (q (q (q (q (w 0x212429389910e6a 0x25942e6860f0c4a 0x18041bc893b11c6 0xd4c38242f1813a) (w 0x110c7b586770ce6 0xde40d8802107d2 0x149c0fb834d0c02 0x6b427982f110b6)) (q (w 0x3f1417b433399a6 0xccc29e83ff0882 0x2401083e9039a 0x13a430083790362) (w 0xbc40d68179069a 0x1bec17b41b183ee 0x7341f7885a839b 0x88c6b8867d0c5e))) (q (q (w 0x13a430081b10c4a 0x6b40bc83eb069a 0x27442481f705e2 0x221c62e88908363) (w 0x6b404e83eb09d2 0x18bc69e8920839b 0x149c4c8860f0ce6 0x734665870510b6)) (q (w 0xfac1a684f309d2 0x73630081b1035a 0x12f429381f91a31 0x183c0e681b1035a) (w 0x16f45d88a6c83ef 0x6c416e8ccb03ee 0x7de30781790a4e 0x192c2be854907a9)))) (q (q (q (w 0x151429e83ff198a 0x7dc2e285271096 0xde4300847d128e 0xfac0d88ccb02f2) (w 0x6c604e8849039a 0x1dfa04ec09d1091 0xc741fb83bb1dca 0x26446fb852b0a66)) (q (w 0x260c46088671c6e 0x2fc42218cdb10b6 0x2401083e9071a 0x183c3128423163e) (w 0x125c767822f034e 0x17141ba86910d2e 0xde46b08cf512ca 0xd340d684e90c02))) (q (q (w 0x73604e81b107d6 0xfa403e80af0135 0x12a4767800f0756 0x33d4608837515ca) (w 0xd3427981791ac2 0xde4300847d0362 0x6b404e81cd1996 0x15fc5d08d8e8137)) (q (w 0x1984515409d8e1e 0x3b72057c6d50da2 0x282c26841ad97d6 0x6c62a786330736) (w 0x31120e6c4f31c51 0xcc38c41f78df2 0xcac0d482c28447 0x8be0d582c28353))))))) (q (q (q (q (q (q (w 0x3c72134c93504d1 0x14cc29582150f92 0x2f840b5842f0692 0x85635883191206) (w 0x1b72178c54d1c71 0x15145df42f79b0a 0x72601d81c88667 0xd3649c89c10e75)) (q (w 0x178a1a9c5f51009 0x14842b284ed08de 0xefe22986668757 0xffa1e0c4ef1805) (w 0x40c55443e98766 0xd6c22c83ca87d7 0xfbe7f3834486b7 0x12741e983991c79))) (q (q (w 0x188425d80b30612 0x39621fac9911e1a 0x249a1fcc3e1046a 0x4b427244118c7a) (w 0x2c0a217c6ad095a 0x44c17c82cf0386 0x261401b88fe8387 0x15ec12f8e708887)) (q (w 0x1e343fe84510c42 0x66c3ae87670e26 0x1ad43a389d70e6a 0x16ac78086810d66) (w 0x337223ec1050632 0x3c0423e84a98d06 0x1d5c664447d8632 0x12f629883190e6a)))) (q (q (q (w 0xd9a268c6411799 0x269475487731b0e 0x1c21b3c6110d62 0x1efc38f8e4d1746) (w 0x145607e8e6b0e1a 0xcc3098ac30206 0x1452294c4630796 0x2a5429783cb0066)) (q (w 0x3f6228ac4631586 0x87c2dd45879c9a 0x4c1d28bfc8b77 0x1d9c3d88bdf0002) (w 0x308c24d83f70f26 0x10945fe43a58d0a 0x2c793442587a6 0x17560d783868b7b))) (q (q (w 0x1df22f1c0b70419 0xe545984613975e 0x232c0b589a08ce3 0x1242347c89f1082) (w 0x3f32248c3fd07f6 0x10d2350c7bf116a 0x10d6374863b0aae 0x24d43bc87fd07e9)) (q (w 0x37121fac3130d96 0x13b471446e98632 0x1c7e16e88448ddf 0x88a39dc4b91691) (w 0x88e1e983cb0022 0xf2c00880331a71 0x44c384401187a6 0x14c44424741821e))))) (q (q (q (q (w 0x17ac49b85ee8e87 0x22642b280c68eaf 0x1dce2778d1e818f 0x11b23ccc3ad19fd) (w 0xf841a3446d88ce 0xbc41fb8345126a 0xbc6358816d1742 0x21123ffcd351451)) (q (w 0x36ac42b48059dea 0x20b6645800e9033 0x15f2432cc7f10e9 0x2132433c5e513fa) (w 0x1fc422486982f2 0x150c2408d7e80ff 0x22d6312867890eb 0x6c7378f83079d))) (q (q (w 0x23c4397877d00ce 0x128424f8a01062a 0xa6c650811b0d02 0x1a2c35987ba91bb) (w 0x28e43e1838f08b6 0x6c0df83cf07a6 0x2b02471c0671602 0x1acc36387bb08b6)) (q (w 0x38c44bb49198d62 0x1a2c3e1861113ce 0x1354522842b1232 0x238c3878e611b86) (w 0x1de43be877f1016 0x46c478897d1c16 0x7c2471c29b1942 0x10e433d49198792)))) (q (q (q (w 0x3b4c3228fc317f6 0x3f2248dc5f50df6 0x248e2b58f2b0d2a 0x36ea25ac4b50b5d) (w 0x17a42f5838d036a 0xe3465e4937822e 0x24ee08b8dc9059e 0x26023b1c7631409)) (q (w 0x250c1ff494b8326 0x36546e983449287 0x2596144823092af 0xa1a4b5c6fb17e9) (w 0x260636e89778862 0x2be24d0c68312de 0x6477c49c18c2e 0x23fc4f8c44313df))) (q (q (w 0x280629a8e4a93eb 0x282e481852d8a5a 0x288a514c85b0006 0x148c37b4a238906) (w 0x19641ff880702be 0xa2c23b84831d0e 0x1040538a6b01b2 0x261c1ff4659808e)) (q (w 0x2dba4c3c1f7091a 0x12341ff8d310b22 0x1b0406f880708ee 0x91c2918cda8d83) (w 0x56c47c8807040e 0x340698483108e 0x3cfc66d40d38a82 0x5141498247089a)))))) (q (q (q (q (w 0x36405380a9100e 0x1a9c2a086c101a6 0x29c7d182b081a7 0x377a123c2090656) (w 0xb7c41542b189e6 0x21340298a548907 0x21641378a0903e2 0xffa291c6f30df2)) (q (w 0x148c2b085671446 0x30a419d824b049a 0x77e42281b503be 0x159c1ff8543108d) (w 0x29c19d81650ac2 0x2b2a126cf17128e 0x29c19580d90cb6 0x351c2c788f68a47))) (q (q (w 0x148c225844509ba 0x11dc001885109c6 0x150c2a083ff109e 0x29c12681630a76) (w 0x3b6c4a383390656 0x3c5c09b816503be 0x28420efc4830552 0x211c053832b001a)) (q (w 0x251c19c833b014e 0x261c14980de8897 0x355450d86f10b22 0xc4cf88510aca) (w 0x34c4e4884f0cb2 0x11cc020804703aa 0x3c5c0ef844b05b2 0x1a9c0b2833f0552)))) (w 0x5ac42982dd0906 0x418906 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(2,127008962437172),(3,220453289377796),(8,2951807851953211506706),(10,59380405968901),(11,628947897750361596845895303334),(15,7674638256168252850309),(18,846767450393624709),(20,8597155632980245938341),(24,47832446869511),(26,8412152194057900466201),(32,77077507326947715824648225),(36,42374010715946587046437488984683856004),(39,1013416031312281672),(40,51683154108442),(42,144128933447737351),(44,508946894765039623),(49,454889953395154949),(57,653661659850430338636724617220),(59,508963388110790697),(60,69825834000437),(63,84121834545192),(68,571996308418521763055471616145),(72,534848132125961283850170671157),(77,132506520821961),(78,240186664709563568393329623044),(79,4685981958110337048617),(80,62126769430560),(81,572018732172845116),(85,123708816752773),(87,4169428082002949095484),(88,3689691127350883926025),(89,5704917069),(90,33853944789827131569438764),(92,391853303446970375),(93,62871743399174749788635270),(95,752686888506613150203798364169),(98,314470623591221515579541758022),(99,631419243434591389436049096744),(100,572010484829167641),(101,72544109497560029528653957),(102,499956188252135446),(103,117657945415704),(104,14227513369),(105,190834665365083105043721584179951450027979902861500468),(106,110621361578704934185582662),(117,155037179535383),(120,69823915677937673894011027),(122,1753300),(123,945858736420995219),(141,391843407506776071),(142,10201243701),(144,74357461157846294518423702),(147,9445818456959444811921),(162,9408924968812025708689),(185,864774697043623989),(188,125908377215129),(196,391859350760849433),(207,95119098552372),(209,92919806599220),(210,4888650045273899197649841059971124),(212,97868145795124),(213,125905692565556),(214,15089828494601804316697),(215,125905155432500),(216,508963389251969103),(225,19345063864337629121290247),(226,31132976062808249782820889),(227,8892402627247341117606),(228,21460573363691889757585447),(229,62128917127173),(230,8302034753247149367441),(236,4990069519723467428909853051076740),(243,14430150752),(244,69827176570927),(251,1148550411231813822),(252,16845209692),(255,418877101442629640),(257,8449626711987856973876),(258,220455974060076),(266,572010483352510489),(268,27203967239142594794635270),(270,74357830281905344559308966),(272,633902378027517761154866208951),(273,1842016232959148050),(275,1148541614467752086),(277,117659958190103),(279,1031427680707649588),(283,33853944789827131770781740),(285,572013781216280623),(287,77077138554231571474866308),(289,7047444454062500708488),(290,9408924972110761762992),(291,779210706599944244),(294,5172571589353516303176456649056281),(296,141304358903872),(297,16040190086),(298,8214690355568160367837084209479712),(304,14905478150204336472081),(306,1783457341564592145),(308,15089729411561979904017),(318,1319601424962887689),(319,123709353992393),(320,132503634845841),(323,33854018585804027250196524),(330,4685932415214894374937),(331,1071984270166769830),(338,1026904284635766837),(339,9445818460806795624557),(340,12282388532),(341,12550823988),(342,12013690932),(343,38387490413867435091746860),(344,123709353959571),(345,1085494519158989007),(346,103365100068916),(351,12013838388),(352,12684927028),(353,103366039732276),(360,8560320698772660527156),(363,77078097884011393877467287),(365,869289846576922764),(366,12282306612),(367,12282175540),(371,12953395252),(372,53881573171255),(373,11342651444),(374,12281446452),(375,105565331456053),(376,572010484225024017),(377,100066833662005),(379,572024226576769071),(380,33539064520726),(384,8117432178129396400181),(385,8187813933),(387,2576135916889377861236767328682028),(388,69824156344390),(389,9445881518899099820187),(390,328789163828887559),(392,1819489987679658030),(400,12953559214),(401,12685107252),(402,106115557072948),(403,12953559092),(405,12684992564),(406,9408970008105223291046),(407,302091525724938987123352444974),(408,140200686117036),(409,959379433189539985),(422,25692551701192929574240300),(423,8560320682279045922876),(424,14228324405),(425,9408924972111030395086),(426,1035947224730230935),(429,436895898267099206),(431,77077323008161509956657305),(435,572019281861713985),(436,224855832338438),(437,882795696649994373),(438,14647093138680357363716),(442,1085493419445952713),(443,7969916788280344584325),(448,981903480318443653),(449,1031444175261311109),(465,378330957544996868),(466,138851988951687378464763212895256414945320),(467,65289927291497307480203399),(469,77077544409622790848970919),(472,1148541614736023735),(475,9076883578784258318534),(477,38387490413872933992087596),(479,508967238280798281),(480,8302034750498168823961),(482,70126147164360480325681288),(486,6612318096553315727870111797805062),(490,1148548762098712766),(491,70126220951342271513641092),(495,3320765255823653019654),(496,69827176046639),(497,572008834085019680),(498,574473397201542205999301558324),(500,1040451375120089287),(501,47284704698421),(503,4362444832),(505,277328795303105814277285838852),(506,172882053798815420934021584077832797405228),(507,224306412503116),(508,572017632728195119),(520,8523669551),(521,69826572312624),(522,9076770979995400216723),(523,247606143699950350403966803974),(527,15906668685),(528,72845898136035275568423052),(530,3726625152293264719880),(535,999917328065290387),(537,8892371100951109099721),(538,572013783364001862),(539,572019280922140745),(543,7637744768020833730696),(545,3691421703),(558,15052948532648913477649),(565,831929559901807477600748306448),(566,508966136420245521),(567,123709689569481),(569,9076694405056833142919),(573,51682885427222),(574,567005857838413576328706433064),(575,1031448024156119173),(577,12281348120),(583,1013427024415604872),(584,1080984321119551632),(585,1026939476592099475),(586,77380661380305078736838828),(588,436899746289295377),(593,14351972260597132320786),(596,67626139557933),(599,9408924972660920164535),(600,454914145604149284),(602,4021845122764042027045),(606,454916894383153205),(609,1085494519158907076),(614,31133455808768451700531209),(616,60818793184685435253243097935101100078),(620,69822218027972258880102425),(622,999917878962077846),(624,508942495577907241),(636,1013427027905683609),(637,1031386441974095889),(638,8560320627847918526517),(644,441403896880578610),(645,3542193743102302847003),(647,67075779764269),(650,153823748624187642602093403217714810650628),(651,8855504629451436851253),(652,121508518387858),(653,628947897159993720095716720790),(654,66498188960755343365898293),(656,1040455223679312073),(658,9408852908469007302810),(660,1260140483612428787654827304947730550752354308),(662,572009935476015189),(675,8523472967),(686,8523726907),(694,1148550411634614491),(707,436899746692014148),(708,35737148006417),(709,77078282337941882249027756),(710,8523364151435908800665),(713,72846562295392469364818062),(722,213861857525859),(724,9445881510652964200638),(727,4021845122763840700453),(733,55529901105197),(734,100065759912069),(735,302088200883787143912926838834),(736,69822679785517),(745,2576145823130181102813050780991534),(746,69218825511269061469970484),(751,56629546852399),(752,6376087612),(753,932347388990988431),(754,436895898267099168),(755,42374213577181429352227435052864430230),(758,6778658893),(760,923346238124064922),(772,348489191548167299690793469059296006611112),(773,15089819498398605377561),(777,1480759518735630159382039777918980),(781,314470925343002514428791169033),(788,569519521387309359252769267859),(809,4169256924872855199766),(811,76775645059170552631640265),(814,508962289404780617),(821,4169450593401734242312),(824,463918595274367017),(838,117661972824128),(839,72543814182997471216967728),(841,77077913330979720786182196),(848,18611220419660878860834362446597111824),(861,1040457422434017446),(865,29319919505393918195007513),(866,56628540219439),(873,495452588557656105),(876,21103786592985056144139077716493352964),(880,486444291267928137),(881,9408852906269715611783),(883,628941550225671781946043662496),(884,508962288934854709),(887,8302034753247283585169),(889,1153061708313116862),(890,564567156693426008649721184308),(896,118478530806414892184436742),(900,213856219611140),(901,4827785482278566801817606686490711),(902,216055242866692),(903,218254266122244),(904,9445602263833211363488),(905,213858904293420),(906,222652312633348),(907,819738700769837109),(908,224851335888900),(909,97926681115942210632744964),(910,10133889077),(911,12281348136),(912,3252489),(913,1008889885857849397),(914,3350793),(915,53332622876704),(916,69826572197948),(917,108312969494662),(918,88255274414892394825711620),(919,378315564046663684),(920,247720521641435143),(921,3252501),(922,59379802447925),(923,10805780496),(924,3350805),(925,46733875224635),(927,3252503),(928,1751930493294796804),(929,954863183070994486),(930,3350807),(931,50581561843748),(932,3219739),(935,3318043),(936,3350811),(939,5172623585556725316543522345894022),(940,158883322904620),(941,3350817),(943,2400521),(944,3252517),(945,77380144857964063605923872),(946,1148555909729673388),(947,3350821),(948,7969898751338826875026),(949,69826572197941),(950,3252519),(951,123709353959557),(952,77380661380305079072579744),(953,9445746397715669565593),(954,216057927548972),(955,14646976032994075500562),(956,217707194990636),(957,35737685041184),(958,222105241501740),(959,224854020571180),(962,161084695289934),(963,76775645023141755612676297),(965,167681563672652),(966,213861052039244),(967,56631425687559),(968,67076987822125),(969,216060075294796),(970,27204004159657838140555282),(971,51132458672198),(972,9408879932815282159817),(974,463909248217456662),(975,77078097884011393944461478),(976,8523364153085175996551),(978,77078097884011393944436902),(979,3252549),(980,454910296508047396),(981,3318085),(983,62129185718340),(985,3252551),(986,29319956398883712532529156),(987,3318087),(989,222657145061452),(990,14757823148216879308818),(991,217709342736460),(992,218259904036963),(993,224307217989731),(994,216060880781411),(995,572024229798141991),(996,4362559520),(997,1819489987478298665),(998,26391030718471),(999,3318097),(1000,572024230469533743),(1001,8523210791),(1002,70126147164364874680680500),(1003,68010268689594547875405984),(1005,1002769818758124531896023425049),(1006,1837521980522930254),(1007,38084963779533401053650969),(1009,3320796782122099744774),(1010,12483657775),(1011,454900949786730537),(1013,2662693),(1014,3285359),(1015,1148541615004664012),(1016,8892371098750474723463),(1017,8892362091551219982469),(1019,1031448024424554697),(1023,2474731300440585523099456342704172),(1025,20937612838337926415639070233078210578),(1026,125905154768936),(1027,140202833862860),(1030,508962288129548305),(1031,250093509938992619872183500836),(1032,14647106647829904506884),(1035,70126220901798828529885329),(1036,1035858154086539272),(1040,70125999554385140944257157),(1043,574474001996506921287833665669),(1044,508963389318815791),(1046,8523364146484884848772),(1047,4169455102501000265774),(1070,123709756711065),(1071,131407545245776),(1072,8191327264450965594153),(1073,1148541614467260563),(1074,2576106207839850581583383564312600),(1075,2555823798236346489616725262802976),(1076,125908376821832),(1077,314470925711986937148620578848),(1078,574472188349523076264823423111),(1079,279805279438555332391464910852),(1080,30830781623002576042795014),(1081,55531042086985),(1082,77380144799407922602320025),(1083,35737148137504),(1084,62129655373872),(1085,1837530776884404256),(1086,77077913344508114606137545),(1087,328798508603850769),(1114,77380144857962414540718253),(1133,463922444504809545),(1134,2292127712169979114290333222248472),(1135,140202699579596),(1136,1040478),(1137,18777292767210844568589869808991150116),(1138,59379802611780),(1139,69825297309718),(1140,8523395679932774555780),(1141,9408879927867479834831),(1142,463909248217432086),(1143,463922444504735766),(1144,30239925592105),(1145,7969952762092520382505),(1146,69827176570983),(1147,1153061708313116883),(1148,990911775527551116),(1149,454917442998018099),(1150,51682885394454),(1151,3691421718),(1152,65289853058609664890413097),(1153,8523579452),(1154,118211795820677),(1155,35187862077464),(1156,436895898468360217),(1157,3542202753600629358668),(1158,106113677860960),(1159,968384431541919879),(1160,977365238222061640),(1161,1837530777152921681),(1162,64987179143083960426365063),(1163,55530505183240),(1164,2988701341749629755430),(1165,77077913371533560258298049),(1166,436896997912944648),(1167,69823436044574059461533828),(1168,8523726942),(1169,77077913376038259464462529),(1170,1022440824767094985),(1171,1040494),(1172,8449622213886123122823),(1173,77380661308244735986761873),(1174,10805780544),(1175,3172948079714691497988),(1176,12953264168),(1177,1044962114592628775),(1178,224854490456110),(1179,609138438975003871652071530521),(1180,3320765255823988736044),(1181,77077913376038250873282585),(1182,120960709206169),(1183,34155881069802362142638084),(1184,84116263829544),(1185,70125741290955412197654664),(1186,118761551667401),(1187,140200551833772),(1188,1026904285508378648),(1189,486444289455726633),(1190,56631627382820),(1191,463924642386616327),(1192,47833453879318),(1193,8523620443),(1194,69826572509278),(1195,1842007985279541280),(1196,69823768099481484590227666),(1197,6174498869),(1198,118207768879236),(1199,100615582834820),(1200,1148550411634647206),(1201,508942496047505425),(1202,72846488364282292471103628),(1203,9076816018191838306482),(1204,3136207726600731697158),(1205,77077913200374231879483552),(1206,70126147164355522254413862),(1207,8523595827),(1208,65289632116567778698338437),(1209,436896997912944672),(1210,35187996393496),(1211,33854018585813373099032620),(1212,8855482116403384385732),(1213,117112082825309),(1214,32989040255012),(1215,1080994217462300832),(1216,314473646348514927917832454188),(1217,572010484829143110),(1218,3691421734),(1220,463926291520200745),(1221,508962289740324932),(1222,77077544414123640489361580),(1223,454892702644117542),(1224,8523710556),(1225,8412616123095850721344),(1226,1080989267109191734),(1227,508960090381426720),(1228,5192928282312693481392688195829852),(1229,9445818464106941382829),(1230,9408924972660719100111),(1231,140204578291884),(1232,38387527302836038488408108),(1233,4685909891719534927897),(1234,67077793128493),(1235,83015275585544),(1236,454914145604223049),(1237,8892267504963391987848),(1238,16845873244),(1239,1080989268317151304),(1240,3579060193706555678737),(1241,328801260268757017),(1242,123314566121771383975936044),(1243,8412616117598292582454),(1244,8187912261),(1245,8892267487368991350926),(1246,4169401049959085973511),(1247,4169401049959085973529),(1248,572019281995890765),(1249,508960089106333764),(1250,60480052191270),(1251,77380144799408472895103136),(1252,12685000756),(1253,6174695484),(1254,50583239688252),(1255,454910296977907782),(1256,990895282853126277),(1257,972894625084514364),(1258,77078097870489597529219142),(1259,436895898602676297),(1260,108308070047826),(1261,328793011515498503),(1262,30240126844950),(1263,118761551708253),(1264,15053007084392475664460),(1265,8560320698775009263749),(1266,67076719624269),(1267,67077793423452),(1268,3726571094802340061209),(1269,69520614221783755847368849),(1270,454914143926263849),(1271,378322711275036678),(1272,3099300731502251409431),(1273,3726571094801937383449),(1274,378332608825958424),(1275,936832844864536709),(1276,999917329071923353),(1277,67077793030189),(1278,4649007398023202455628),(1279,15301746797),(1280,4685905391419784872021),(1281,118761685950660),(1282,9445818464106941358256),(1283,13825794191),(1284,328789163828887577),(1285,572009935006244924),(1286,495452589698629654),(1287,4685981958111276490793),(1288,8154307659574887465100),(1289,117657945956485),(1290,990895283725664401),(1291,77077544414117043620905126),(1292,8523409190731657134287),(1293,1148538315932745878),(1294,972895730301067411),(1295,56628540252201),(1296,59380540940324),(1298,38387490413869084560539692),(1299,3800452665382795665449),(1300,139644419874876),(1301,67627347927110),(1302,77379554463064067738771616),(1303,77380661380305078804144288),(1304,77380144799408473029337248),(1305,9445746396066469306528),(1306,67077793423420),(1307,9076870067985173766183),(1308,62129185521700),(1309,118761551593565),(1310,508946894630887441),(1311,463926292795432998),(1313,2292159902540341543370894371930144),(1314,463918595878494230),(1315,609136625549358438073316745351),(1316,77380661366797577248817318),(1317,66498853138067005710278681),(1318,9408852906269715513494),(1319,571990141984759834),(1320,1062975420302393508),(1321,508966136420106257),(1324,117659959222405),(1325,4685981960860659458085),(1326,1080943079768596521),(1327,62127776047145),(1328,990895283188793477),(1329,56631627399206),(1330,9408947495607329104049),(1331,8855473062466562695209),(1332,62126769250321),(1334,7084396493404397305908),(1335,31133160660864922755940356),(1336,72846562326921515114274992),(1337,2576168111189524007851115193942074),(1338,436899747228942415),(1339,508960090381541455),(1340,77380661402831873436532908),(1341,1080994217462071418),(1342,118211795779737),(1343,9408924968811891458255),(1344,117112149426308),(1345,508929300297359377),(1346,454896551270432809),(1347,66498778815166203975770182),(1348,508962287257034793),(1349,1085491219885859022),(1350,77077913371529712034717846),(1351,4169401060404647960601),(1352,59380406648868),(1353,3136320334185749331972),(1354,508960089106317320),(1355,508960089911697440),(1356,31131979875570177766735876),(1357,1787959290313760772),(1358,4685981958111746252841),(1359,1837530776884428881),(1360,495452590638030889),(1361,3173083187703512612868),(1362,132506252427473),(1363,508942496047636512),(1364,387356300889464856),(1365,4990027426739226818096376073879702),(1366,436899746759057433),(1367,30239925477401),(1368,27808430148951558582378502),(1369,15089819488501457166344),(1371,15089819488502061203481),(1372,436889300727177233),(1373,5838921747),(1374,3691192339),(1375,495452589698260999),(1377,53332421550148),(1378,572010485097603104),(1379,34156176055558711644823556),(1380,106115690905654),(1382,463918595274366998),(1383,105559626096665),(1384,77077913371529712034717864),(1385,631423777459965944126303174809),(1386,14966317178),(1387,463924644199129120),(1389,1148536116775346377),(1390,247606143699950350403966746630),(1391,572017632728244265),(1392,15089684372816524361732),(1393,1085494517682479270),(1394,8560320698774203703348),(1395,454896551404675113),(1396,1085498917339742412),(1397,118761551708366),(1398,12953329680),(1399,105560699969577),(1400,2140070039669958844441),(1401,2271751207637107473949635981131780),(1402,328785314934104086),(1403,77380661420849021798768812),(1404,572019282331623504),(1405,62129185767492),(1406,53332018855968),(1407,69826572492860),(1408,2751774725),(1409,2361457992901419450412),(1410,3984911086274843361324),(1411,68916889244808477935108256),(1412,6174416941),(1413,33853243727977340482420752),(1414,508962289740324900),(1415,14905216937577322717223),(1416,9408965508355497582782),(1417,30239120171033),(1418,69822679752751),(1419,53330676416537),(1420,33852062992223840661471248),(1421,33852284393686771224117264),(1422,59380406231045),(1424,1040453574143418569),(1425,981902929958609095),(1426,3959873574),(1427,250089278182088114108220383238),(1428,378330957209452548),(1429,9076798001594171465878),(1430,6778396717),(1431,772461571086615318675390454077177970619084348372059209732),(1432,56629546901545),(1433,118209782145156),(1434,1010192925337509784204096380972),(1435,29017540436006924584230928),(1436,9408839394920943370390),(1437,117661972742198),(1438,100061396803607),(1439,59380540940356),(1440,77078245412924138787963070),(1441,55531578957860),(1442,6778691661),(1443,688378080897443154994013593618),(1444,6174548027),(1445,8302034751048126169233),(1446,8523595835),(1447,59380406452284),(1448,418874352394715142),(1449,1085497268072390820),(1450,9408924972110560370878),(1451,1071983720276877513),(1452,9408924972110828986569),(1453,3800484196624749502471),(1454,120960709206212),(1455,360328107062009881),(1456,1040449725718405270),(1457,572024229395554336),(1458,38386863166017186210103340),(1459,10219933115482406223945),(1460,59929625370656),(1461,436900846203306001),(1462,972895727079120967),(1464,463893304023654407),(1465,90712930852872),(1466,47832447107097),(1467,77077913200375332196450464),(1468,8412152194060115058713),(1469,972895723387936791),(1470,572010484828921881),(1471,9408947495606255362220),(1472,454903699236659205),(1473,69827176439887),(1474,45633423810585),(1475,3800358072196287201305),(1476,463926292258414633),(1477,9408924972109419585729),(1478,116004651442244),(1479,999917878961684551),(1480,27203967252656141717848108),(1481,8412688192243150422148),(1482,126457260597391),(1483,609133602681357536392912240786),(1484,1824027674583752780),(1485,1783495277937418316),(1486,62129185620016),(1487,631424986976031819071848169606),(1488,53331481591825),(1489,436900845800923153),(1490,9076798001593969721415),(1491,4990022472863264430258459691393032),(1492,68915708495538681137020980),(1493,7248552027),(1497,463901001410486308),(1498,77077323021672859131453593),(1499,10133889062),(1500,21103786568223535939442643953273323524),(1501,8191327264457543311495),(1502,8523395679932774531204),(1504,3099287214106366590982),(1505,436892599463739424),(1506,1085494519158644788),(1507,9445746396066402181280),(1508,463926291318824992),(1509,55531914502217),(1512,56628540227631),(1513,2089330851418863430236513182613508),(1514,2089231806845254059076751080964100),(1515,56631426162767),(1516,2555860939762476901350322098241609),(1517,77077913394053208803508400),(1518,1148538315999994054),(1521,1076486768202145926),(1522,1013431426489106636),(1523,119859250946199),(1524,33853944789819433645621292),(1525,391835709717291015),(1526,436900845800595473),(1527,9445746393866841956512),(1529,1148538315999994006),(1531,508962287794004021),(1532,508962288934920252),(1533,1148550411634352305),(1534,454910296508121096),(1535,508960090515742793),(1536,4706091021635264702561671072637064),(1537,8191327264458147291289),(1538,508960090515644448),(1539,508960090381033489),(1540,69521167687169556727668870),(1541,463918595744276548),(1542,508962287793905705),(1543,38387933077173461364097068),(1545,12684615772),(1546,8892375604550803234868),(1547,1013427027905290373),(1548,508960090515800137),(1549,8523368657784918974599),(1550,572019281391935567),(1551,1842020078028251140),(1552,232759931426677612220204130308),(1554,2029371555881054167044),(1555,123709823836373),(1557,53332421566496),(1558,50581897322528),(1559,391858250309730311),(1561,1819516376227160096),(1562,77380661402831324217827543),(1563,77380144799411771899830473),(1564,990910679573143685),(1565,463901001746030614),(1566,9408884439714383716527),(1568,9445881521099398504670),(1569,9445881510652964102334),(1571,1035932929870848134),(1574,574468863618817452035002777672),(1575,9076770979996205965462),(1576,118761551708365),(1577,53330676359185),(1578,1031448024223228109),(1579,9076798002144061571207),(1580,574474001627545014367587459225),(1581,436889297707253777),(1582,8523620439),(1583,8560329651539981819929),(1586,33853944789817235360546820),(1587,1130525566757953671),(1588,8302034751047589240992),(1589,16108069005),(1590,8523751527),(1591,1031448024491663561),(1592,77380661308244735987212496),(1595,34156250045217882449068076),(1596,972865490711134217),(1597,972865490710093833),(1598,69823436044572959950012569),(1600,508967235931873297),(1601,131957301805245),(1602,77078097834465200302645448),(1603,508967236401635369),(1605,1040449724912705683),(1606,314470925859565401035781029964),(1607,8892253978219376681096),(1609,33853502000405471316860981),(1610,1049465172316979241),(1611,70126220906302428560302216),(1612,441400596197974035),(1613,77380661380308926557970608),(1614,4990042282019735149658621567631494),(1616,29140413947945),(1618,7969714099905612628113),(1619,53332421566486),(1620,139653010940109),(1621,30829748465705265861550086),(1623,222855504012178968679329153063),(1624,4362510368),(1626,123708816703633),(1627,633902378211994207990228148370),(1628,67625804152854),(1629,269899643983874461590041829422),(1631,9408924968811555397777),(1632,34155954870293305093595161),(1633,79171347292193),(1634,83569393803297),(1635,77077544396112542662516937),(1636,53332018757692),(1637,12953509940),(1638,51682885427225),(1639,302086084451810955135031590918),(1641,14832804046),(1642,67076383744045),(1643,549493036447866899),(1644,130307430523052),(1645,9408965508355497320620),(1646,50581092057133),(1648,247613700408777254503784169476),(1649,72846562344937562689806512),(1650,62129185718308),(1651,574474001738252496559116836999),(1652,125908511531209),(1653,72846304000439192561197189),(1654,631423777755100336306609701014),(1656,1085497268072390852),(1659,8855482116403384426692),(1660,314470926228392185669124931588),(1661,3209994707843976339481),(1662,436884902009765913),(1663,9408852905719624179910),(1664,508967235126427693),(1665,9445881518899099844731),(1666,123709555384530),(1667,71939388270291888180371598),(1668,1153045213960806545),(1669,123314603001751481291939888),(1670,47833453633555),(1671,463918595274121235),(1672,33539064520742),(1673,2069028632356399463574783756935207),(1674,554003234219024457),(1675,97926681115946059326627910),(1677,247722171512832004),(1678,51682885181459),(1679,9445746397715736674457),(1680,1085491219550249153),(1681,38085258954455229361668140),(1682,4649011904371877331020),(1683,9224371956932157210771),(1684,8117526774615044055237),(1685,990909030104375495),(1687,508966136890007593),(1688,14698610901),(1689,47832447107091),(1690,67075914219597),(1691,13503584176538181550119),(1693,1004423677880828044),(1694,139652338819167),(1695,1080917243191697440),(1696,58033752512737373753475097),(1697,139652204838999),(1698,139652339761278),(1699,9408852905719624155286),(1700,9445818456959444689056),(1701,53332421533776),(1702,62127776063527),(1703,67076383842349),(1704,4169401056556357263385),(1705,10256777044790389964818),(1707,8191327264454791602311),(1708,69826370789398),(1709,62128111853641),(1710,38386900045993434027507756),(1711,123709689569425),(1712,124809335447748),(1713,53332622811168),(1714,53332421566544),(1715,88859811120687052333850660),(1716,1144037465621504206),(1717,463924642588205063),(1718,4169378522063398158340),(1719,1736791),(1721,21761550277852453192908804),(1722,508967237542551600),(1723,436896997912944708),(1724,9445818439365111021713),(1725,495452587550908438),(1728,38387564236884622717698094),(1729,3542193746401240399948),(1730,61026586763311),(1731,572024230469533775),(1732,9445881521098123124919),(1733,7933005263191407771793),(1734,234200376306352132),(1735,1783478785128718412),(1736,13503521126143398363185),(1738,35737282355232),(1740,990909029500002437),(1741,47832447229977),(1742,963883583378350217),(1743,2292184664664898370058439830601767),(1744,59379802349605),(1745,454892702644117512),(1746,9076870068535266394247),(1747,30830929165428868883472390),(1748,3800484190580187258921),(1749,463901001410486280),(1750,1040457422299799716),(1751,62127776047141),(1752,508929300431577105),(1753,30226466282644251840389124),(1754,4169455097550714748936),(1755,38387564173822132165812249),(1756,103912372576357),(1758,463918594066161671),(1759,77379554490089513793355921),(1760,34154552719551230071848964),(1763,9445746397715535364256),(1764,47833453879321),(1765,572013783363805225),(1766,122604069773350),(1767,1315079681447624741),(1768,55531914371117),(1770,9445746397715736690841),(1771,31131795439656287464644612),(1772,227808171195749114825434210350),(1773,328798509677707281),(1774,25993934493259411985842180),(1775,123709555384467),(1776,1148550411231912081),(1777,2048766024654777453000669905854468),(1778,7248502869),(1779,56628540153878),(1780,328789163828871193),(1781,1031444175731146949),(1782,311994743623349224523654709292),(1783,1035941177416278183),(1784,53330676514841),(1785,2398315446753523138568),(1786,508963389520125993),(1787,8523710524),(1788,252556090025577527100190015492),(1789,72542264440274665255387161),(1790,4169428067157797052452),(1792,4685981954812607651913),(1793,69219305198682468769243342),(1794,255033179546553315131432206361),(1795,53332622925904),(1796,97927160843884165750923334),(1797,3959857188),(1798,14647174208971610841094),(1799,277317913642401565425711497232),(1800,572024229798355023),(1801,30527516988283608685920260),(1802,21103786560794383808505007479910899716),(1803,6107603012),(1804,55531444805705),(1805,454917444138770437),(1806,123709890969806),(1807,436891499951816712),(1808,69826572558417),(1809,32946955137576299659534361),(1810,67077457748045),(1811,360328106927792153),(1812,8302034753247350694033),(1813,17531453724441157293981700),(1814,62126769537065),(1815,360328106927726617),(1816,7248535643),(1817,72240992355726661814173829),(1818,255042852133814457168388366345),(1819,7248240693),(1820,53332622925856),(1823,7583834157),(1824,62129789599789),(1825,53330676457497),(1826,572024230469304367),(1828,30829748429675369062522886),(1829,572009935274688588),(1831,108308271325257),(1832,15053052131384536809549),(1833,69826572509254),(1834,508960088569225241),(1835,7248511027),(1836,67627347927078),(1837,100061397032985),(1838,240189082819664412155060797484),(1839,123314012683421475182051360),(1840,1787976884513071108),(1841,255041945181172799619350069264),(1842,56630687752199),(1843,292766964819337257),(1844,508950742452011053),(1845,218258762801158),(1846,7674732831760427630725),(1847,549501282114150408),(1849,319784162456428548),(1850,12952436760),(1851,69825095983126),(1852,8117549285463603429509),(1853,4649065948117497135180),(1854,69824290562056),(1855,37936372719621),(1856,4990062091780815136696132941717512),(1857,1148541615004565708),(1858,14499388562457818710020),(1859,15101305038),(1860,123616465476733266517180420),(1861,52232909922372),(1862,900799096821628960),(1863,77380144830940816575168676),(1864,69824827506767),(1865,105565935550637),(1866,9445881521099398504638),(1867,131945757810729),(1868,33852284393686771089858576),(1869,77380144857964064479494320),(1870,9408947487359112798260),(1871,454917443333464069),(1872,6107603004),(1873,495452590168531017),(1874,2271877491727505767392287643779116),(1875,123616428434603792144596998),(1876,7248289851),(1877,3800421132487614603289),(1878,12953329760),(1879,12953264180),(1880,12550701108),(1881,572019281995685910),(1882,3221561349),(1884,123705863905296),(1885,9408924972109151125670),(1886,508963389520404559),(1887,62129655373895),(1888,62126769381408),(1889,8707903660214080577732),(1890,123709488275657),(1891,4685905392518893781052),(1892,1837538473264382023),(1893,490921499461754888),(1894,900782054391398432),(1895,117112150016204),(1897,1148550411634647238),(1898,463918594066292761),(1899,2028481149447986733830678185058374),(1900,463918595274367001),(1901,9408695262138332397718),(1902,224853684854790),(1904,1153061708313092311),(1907,3800421132488487018521),(1908,1463717709329129476),(1909,243207575561093124),(1910,132505782591689),(1911,40136872099845),(1912,30240126918697),(1913,463922444504342535),(1915,8302034751047320346717),(1917,1967626491485306554723745220673542),(1918,508962289740324937),(1920,67076719550524),(1921,9076811516241478590662),(1922,436884902009708561),(1923,70125667467947571359662214),(1924,218256615088134),(1925,216195324652363781),(1926,13429734148748914237484),(1927,56630687965263),(1928,62129789771824),(1929,13429734139950069620777),(1930,1753173),(1931,79169199546393),(1932,105562780213273),(1935,9076811512392852299977),(1936,216195324518277127),(1937,255033179288258360753170481156),(1940,69826572460111),(1941,9408884439714182652111),(1942,4169324478868675223593),(1943,17593863946245),(1944,1783476034336047136),(1945,18611443501404090506708285361907638296),(1946,110511187370000),(1947,1148550411634647175),(1949,1837521980522872908),(1950,118209782169747),(1951,140204578554060),(1952,554004883889045550),(1953,572013783632502857),(1954,1744480366323456614227411000934406),(1955,463926289976598566),(1956,11510574386814464906978967168718308914900758790182),(1957,77380661366794279854874822),(1958,4362510384),(1960,51133398310982),(1961,4021822604766240997454),(1962,508967237810921513),(1964,495452588758982663),(1966,1035942826683719814),(1967,222656809082886),(1968,4990022472863264961743147158880390),(1970,123709353918617),(1973,15905841244),(1974,15101255893),(1976,69826572492892),(1977,62129185398829),(1978,59379735519302),(1979,4169401060405856100425),(1983,216057591832582),(1984,3210111801432408637444),(1987,53331481927712),(1988,1787969185918369801),(1992,62126769479721),(1993,35737819324452),(1994,9076798001594171441305),(1995,4990022472863264430258460295430169),(1996,4990005140187314409279372042436633),(1998,9445818456958974992544),(2000,8560329707622524969126),(2003,70126220870269782511984775),(2005,125909182619849),(2006,8302034749398523125920),(2008,9076811514592278274198),(2010,77077913376038260135559344),(2011,53332018831392),(2013,569519521424225367047592394886),(2014,7674777889197714972805),(2017,77077913371533560258347208),(2019,8523395679382884892825),(2023,62129320009796),(2024,110511187443849),(2026,4686022487208381456452),(2027,98531217821736868141146180),(2029,572010485164662857),(2030,9408924967162288283820),(2032,8523395679932775022742),(2033,1013431426824708302),(2034,72846082639509208333557920),(2036,1031445275377049733),(2038,990911775527501957),(2039,19647295319239636342218774),(2042,255046176864227267147611553796),(2044,123708816695429),(2045,116561655931021),(2046,8523571287)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11341aa8fad1add 0x11dc05b86550b2e 0x14941ff89c90ace 0x3bc0798cb502ba) (w 0x11e4288a13001e 0x13401f80d31add 0x1164288047008a 0x112023c5411add)) (q (w 0xcfc428804705ba 0x16441298e32808b 0x32dc35e8c850dee 0x56c47c89c90646) (w 0x15944e886ef028a 0x172c42a4047814a 0xf5442680210cba 0x19546838e6d01b2))) (q (q (w 0x7dc42c8565016e 0xa4c00f4021928e 0x267c37b82dd04a6 0x357c0fb862b0042) (w 0x11c293853b1d0e 0x29412380ab128e 0x4b4097884f001e 0x3c5c0228f6d0aca)) (q (w 0x5ac02088530d4e 0xcfc0b28483026e 0x201c492860c803f 0x18bc66d82970be6) (w 0x213c1238f55065a 0x215442888590006 0x1435381651e2e 0x1340258845003e)))) (q (q (q (w 0x8616f81331056 0x150c05684810841 0xcac5f388070be2 0x1a544a383390dda) (w 0x12c02685f31492 0x15b437c82df0266 0x1a9c0b280210c8a 0xffa010c2dd003e)) (q (w 0xf6c1d4804198d2 0xcb42f586f90c1a 0x1bdc1ea86f30d7a 0x32d478c882a808b) (w 0x1142b0856707fe 0x2ea419589c90ca2 0x3bc16e82d305aa 0xcfc15480210246))) (q (q (w 0x7c00286a702ca 0x193c35f86f68043 0x27440ac8e870a32 0xfa41964045814a) (w 0x272432886f70d7a 0x91c4a382d5008a 0x20ac0078f170156 0x4ac2b2812d025e)) (q (w 0x7c35381650042 0x11666288528043 0x2132010c2df0042 0xc37088510756) (w 0x11e2938541109e 0x8344e88151001d 0x11c0ae8163014e 0x76c0eb89c90c22))))) (q (q (q (q (w 0x11e42c800510aa 0xe2c42880891099 0x213c00580030dc2 0x150c2a085190c22) (w 0x21540ac81630a4e 0x9344e480a7000a 0x3b6c19c833b128e 0xb741548859008e)) (q (w 0x7c0b280211e2e 0x351c30483fe808f 0x2b4447b8d490516 0x15b43228565092a) (w 0x4844e440898df2 0x34246e386f5049a 0x2144001884f0a82 0x11c37c848d0112))) (q (q (w 0x1435382a91e2e 0x59400f802105ba 0x214a010c0451056 0xb7c01040479986) (w 0x18744dc8b3e8043 0x26446f28a008113 0x149c7108990816f 0x34e0b2844f0b36)) (q (w 0x211409f8b7314d9 0x3864377884c81b3 0x21444708e4b0a92 0x3be78b8b450006) (w 0xd047258e231c2d 0x3bc29389031322 0x362077c003168a 0x149c481830f0682)))) (q (q (q (w 0xfd442640d9867e 0x28a42a4863d0dde 0x23844938303016e 0xc428885b0d62) (w 0x2154002885701b2 0x331416e884501de 0xb7c022802110b6 0x29b205bc4831e2e)) (q (w 0xc3c1a08de90316 0x155c0e68ec7109a 0x3db442888e10a92 0xcfc05b884f0a82) (w 0x11466282dd108a 0x84241885b1e2e 0x36e442a40b785be 0x215c0c580050586))) (q (q (w 0x34244268c6d1bd2 0x216c78b80450552 0x211413782df0906 0x2dc32f870305ba) (w 0x215a06cc33f0042 0x215400280ef98da 0x2dc06c884f06ce 0x213a010c02110b6)) (q (w 0x26c42640b79d8a 0x3ce7c483d081b3 0x20c2090c0651c29 0x385c3f14123955a) (w 0x4ce37c8c70825b 0xb0a0adc5e11c71 0x21120e6ccc9061e 0x1a9461a41d58c0e)))))) (q (q (q (q (q (w 0x77e37c877083b7 0xe9a126c4f31459 0x12144d5428b89e2 0xa5e2b58cc68527) (w 0xd7a169c08506d5 0x12b431442d589de 0xb7637c849485b3 0x31f2191c6a515a5)) (q (w 0x1a9c57b432d89e2 0xcee0bf892a8673 0x36021aac23907f1 0x1a8c3ab435f8c72) (w 0xdae0058e7886cf 0x27521d3c6a30bcd 0x5dc65243ab8d22 0xe6e1cd843487b7))) (q (q (w 0x23ca1f4c5a316b5 0xa0c42243f59202 0xa1614288448507 0x21120cfc19f1089) (w 0x180c422428d851a 0x10862fc884487f3 0x211221ac6051089 0x17fc422444b8bfa)) (q (w 0xb861708844889b 0x2112173c2e71089 0x9ec422428f851e 0x7d60fa884484f7) (w 0x211204ac0951089 0x22c4224097812e 0x21e04388448117 0x211203dc07b1089)))) (q (q (q (w 0x68c42240838106 0xb9617288448347 0x21120fdc1fb1089 0x74c42241cf839e) (w 0x7460e8884483a7 0x21120d0c1a11089 0x23c42241a7834e 0xbae1758844811f)) (q (w 0x7720fec1fd1089 0x78c0d941dd83c6 0xbd60f182f48367 0x26223bc1e30c19) (w 0x78c179409983c6 0x78e0f182ee85e7 0xbbe1a38fef0689 0x37da241c18b0585))) (q (q (w 0x172224ac31d1d96 0x18f436e44e3900a 0x163e4bd87468a47 0x1b522c8cb990dbd) (w 0x62c2e5860f12f6 0x9240ee458f8b1e 0x17c61fc84e28bcf 0x3a40838b670021)) (q (w 0x12c470c89a9032a 0x3a65a2853106c2 0x14c425882bb1991 0xdc70945f986c2) (w 0x27cc4f48da31c16 0x3a6201bc06f0326 0x17f60f981ef165a 0xaf45938689185d))))) (q (q (q (q (w 0x1f2c7898f308bff 0x1ff407c87150e1e 0x180e0d68beb01fe 0x2682302c3e11631) (w 0xb2c16782a1047a 0x2eac4c889fc8c0f 0x18361f48ff48c13 0x35424f8e891015)) (q (w 0x356687839517b2 0x1ac436e87910c0d 0x6860d081fc8c0f 0x37e2314c08f1665) (w 0x7742254655985e 0x191434a85e90be6 0x1a640d445e99882 0x15cc72289388353))) (q (q (w 0x196635885330aa6 0x83225bc4b71311 0x32a13dc28504f6 0x173232dc1a706fa) (w 0xefa32ec62306fe 0x114c68b43bf8c66 0x3e2438c87bf0f5a 0x372360c06500ba)) (q (w 0x1bc201ec0e1007a 0x1c6a070c6f30eca 0x3fc2df8c210996 0x132e3df87a700de) (w 0xe2434585ab0f81 0x1de420d8027092e 0xc3c18a81630982 0x293c30d84208837)))) (q (q (q (w 0x142c1e985a70b8e 0x185c33088550316 0x37dc4818aff12fa 0x18c453d88570836) (w 0x249c1ac843705ee 0x13d47b285410b82 0x2164427884d0d62 0x106e14d85710006)) (q (w 0x2162285cd610b95 0x1bc09045cb98da 0x1ac41848e6f099e 0x3fc265819a8243) (w 0x172c6ae829d1c16 0x34f464686b113f6 0x1d9c36b80030992 0x197c415812107ee))) (q (q (w 0x7a42aa884d086e 0x3fc61041218d62 0x48609088e08997 0x214a267c0791095) (w 0xb8c267461b98ba 0x24b420d861a899f 0x48432f884900f2 0x4866368121099e)) (q (w 0xfd220dc0190335 0x291c78344cf8c22 0x17dc2d38657087a 0x10f61d686a916ae) (w 0x8fa32bccd31871 0x2b6c32b8bdd0a7a 0x1bb618c88f2847f 0x1bbe14b8bdd1285))))))) (q (q (q (q (q (q (w 0x7c207bc15101ed 0xdfc263415198f2 0x69c4f1437f8a8a 0x300237ac4210b4e) (w 0x280a37bc44d075a 0x35a42604719870a 0x25545b68e528eaf 0x1dc6645843c8ecb)) (q (w 0x39223f1c38514f9 0x37344304845847a 0x10146924847837e 0x23ce39480a2880b) (w 0x974788823d131d 0x237646e88e29203 0x135626a842b09a5 0x238e52f8d230ccd))) (q (q (w 0x1b32492c7a706e1 0x336a495c6170f2e 0x2c943e5492d933e 0x6fc4b088c89287) (w 0x10847d04947836a 0x1d640b8498783a2 0x343c7c441718626 0x1ac451286dc8eb3)) (q (w 0x187c0cb85b69343 0x16de2a88ef2832f 0xf665f983d91435 0x87622581cf0439) (w 0x36aa4d5c1bf1389 0x2a2a4e2c06d04da 0x13bc191813314fe 0x274623a8dd48267)))) (q (q (q (w 0x27561fc88050b99 0x1a942b286e31939 0x1fcc494800e9403 0x2c8c3258f4a8fe7) (w 0x30dc2a1853b07fe 0x3c3c06a49298aca 0x13345e58b8107a2 0x2752266c5a3072a)) (q (w 0x162a509cdeb0c46 0x288e3228fb51336 0x28962608c5117c9 0x16a662185a907fd) (w 0x1bc2514c1811a91 0x3252516c1f71e7e 0x11d4325867b116a 0x290647b8d46916b))) (q (q (w 0xb3c1c6862f021a 0x15940df8b311356 0x271c5da83fe948f 0x166a524c4f5030a) (w 0x351a2b0c5390ac2 0x1a8c2f485f30096 0x310434a864511ee 0x189c33c45e98aca)) (q (w 0xecc1ff848114ab 0x11cc6a345e98bd2 0x132a097c00f025e 0xffa239c8db093e) (w 0x6145188a3310ea 0x166429c846e90eb 0x93440384f30b3a 0x1fc045800e849b))))) (q (q (q (q (w 0x3bf423e888a80ff 0x220c442888f0e86 0xbac42982e51102 0x22e424871f06a2) (w 0x213c1a8c4c907d5 0x3f425c82228a73 0x16661098e688447 0x167626481371551)) (q (w 0xfaa403c08b109e 0x32ec1a448db8006 0x9cc5d1846d0932 0x2f442318e6302da) (w 0x22dc45c88b10362 0xa6c09b88db1146 0x22c40388530d1a 0x2af46e0446d85d6))) (q (q (w 0x28ce6a8882a900f 0x109c55883611369 0x1c9c48485e5185a 0x21040b5860b13b6) (w 0x22c23685311466 0x4041b78e169467 0x28ce519884c86df 0x3b644fe8b69077d)) (q (w 0x5ac60285050a66 0x20dc45b88b9151e 0x22c36b8a331146 0x136a045c84b08da) (w 0x1bcc34b8c6717c6 0x214a236c6a50de2 0x12f4445408b8116 0xb94441874308fa)))) (q (q (q (w 0x275223ec8db05d6 0xbaa46dc60f06b2 0x114658447d88fa 0x222a519c47d13ab) (w 0x386470b8de511b6 0x109c7db800313fa 0x1c7c29885810afa 0x20c252bc84d0dae)) (q (w 0x295c535c16b0042 0xd642d084e294af 0x20f2536cbc315ae 0x386470b8de511b6) (w 0x219a46dc00313fa 0x197c46d860b166a 0x109c6168fb70006 0x219e29885810afa))) (q (q (w 0x3ec080860d18c9 0x236e4fe8e171bca 0x109c43388ab106a 0x3edc61685810afa) (w 0x11429880030cbe 0x22c51986d714ae 0x141c284408b88fa 0x141e49a834488fb)) (q (w 0x22c427450987ee 0x2122045c8531096 0x1c740a4486785ca 0x219c65881651467) (w 0x3c5443184ef00fe 0x13bc5194a578116 0xb94440817b00fe 0x22c52b868d10c6)))))) (q (q (q (q (q (w 0x295e1758a33823a 0x12ac1de8d271ec1 0x1a941fe83fb0d7a 0xfee38f8848877b) (w 0x1d341e98363000d 0x1994165814f027a 0x1ad475482a105fa 0x3ca003cabd1d42)) (q (w 0x3ce36287790722 0x3ca1b1c17f1029 0x198c7ac40f388a6 0xd32003cea9000e) (w 0x38fc6ad800701e6 0xd0c12f8abd068a 0x216441583fb10ae 0x3ce38f888c800f))) (q (q (w 0xd3605089db12d1 0x71609c81c5059d 0x215c18d8313069a 0x1b144b4474d87f6) (w 0x21624b4c9db068e 0x295c41580070e9a 0x213c426884b1466 0x4cc4e88e1c800f)) (q (w 0x159437c84ef0646 0x8c2099c08b000e 0x1af41ff8627015a 0x7dc53c86f1033e) (w 0x8c635285650df2 0x1494326830b0679 0x1be4255853b1dc2 0x326a185c6a50aca)))) (q (q (q (w 0x201474783ff08ea 0x8c2191c6f907f2 0x28cc1fd45258656 0x18b4325867887f7) (w 0x4ce099882a8c5b 0x1234191862d07fd 0x59478b82571a92 0x29e418583450686)) (q (w 0x18b635285650df2 0x18b41428e930a49 0xb140458a33000e 0x2662292c13307f6) (w 0x18b61ff85270c96 0x3524246828f028a 0x193637c81651e2e 0xc2c326896910ad))) (q (q (w 0x193616286a50aca 0x193453c82850461 0xc4c35285650df2 0x4cc292830f0636) (w 0xfec519808b000e 0x212c4278f15109a 0x22e0be8822800f 0x1c099c2e11091)) (q (w 0x13241f582e68463 0x340a003c0070462 0xc3c19286d10662 0x3c54003884e8463) (w 0x26e471a4007909e 0x118c0d88c0b07a2 0x13f444543fb872a 0x10540074525897a))))) (q (q (q (q (w 0x4742ce88668c9b 0x1d3637c89288b3b 0x13422cec59d109d 0x167478a44d19016) (w 0x156a433c84f1047 0xab4007455b89aa 0xb432d82ad8586 0x222c6708435100a)) (q (w 0x25407d81010c1a 0x109c1a2881b061e 0x2bf43938a97180e 0x20c4444874302d6) (w 0xbac38f865f0786 0x219c0798867000e 0x68e0d1800e81e7 0x109c0598c2d11b5))) (q (q (w 0x20c4091816b0e4e 0xf0c444874305d6 0x1c36b871f0006 0x212c42b80f310ce) (w 0x14c45a48a428167 0x3ce17583c3008a 0x2bec00e88291bc5 0x28479841238b46)) (q (w 0x20fc0cc816b0ec2 0x48c4c5801d0636 0x3cc58686110daa 0x214c2988b4905d6) (w 0x2ce0598867000e 0xfca079c2eb1055 0x109c4fe8e170036 0x24243938fb7185a)))) (q (q (q (w 0xf0c36b80f302d6 0x134232dc5310006 0x2f24798877f0f66 0x109c175883f0b46) (w 0xf0c2be8581185a 0x1b5c2988b490006 0x1344175804489a3 0x183442b44d18cb6)) (q (w 0x13440b5810101f6 0x2cc42985310cb6 0x2ce4258867000e 0x5fc1f6853b0fad) (w 0x13b424480951c52 0x122643380f2812b 0x379443c8b910cdd 0x171c34e82c289a3))) (q (q (w 0x19a431a84d08cb7 0xc4c139865b0c1e 0x37ec40d830f0636 0x10d432f871f012a) (w 0x159438f888d100a 0x1ece77b86d48d3b 0x367c2ed47d79bf6 0x1f5c18d8c770bb2)) (q (w 0x2d142d18de51d52 0x197c446888b132a 0x13b42b2869d0e3e 0x196e307865a8d3b) (w 0x1624187831309a2 0x28440a896304e6 0x201421a80951e2e 0x205430887b2812b)))))))) (q (q (q (q (q (q (q (w 0x13b42b2896310aa 0x18440918a2084e7 0x9cc189885710aa 0x1594244869d012a) (w 0x212c43380b3000e 0x2543a68858812b 0x1e78a80b3000e 0x2564e68359069d)) (q (w 0x196a003c007109d 0x208c17340b3861e 0x1b82003c84f000e 0xd841e985290a2a) (w 0x213442a810508c6 0x1084091c8591096 0xee4129427390a6 0xd3e50385eb0bde))) (q (q (w 0x1c13984fd1095 0x48e08188530246 0x1722139c2e51055 0x1732244cbf30706) (w 0x206c227860f1cda 0x95c640866d0cd2 0x17ac0fe862f0286 0x14560d384210b4e)) (q (w 0x12440fa8ffb01ad 0x3fe42cb80cb07fe 0x1fc28a817b1d0e 0x69c244834f10c6) (w 0x3cac277856511d2 0x1c35184210b4e 0x69c244810d11fe 0x3cac2b284ef11d2)))) (q (q (q (w 0x1fe00385a70842 0x2132065c44315b9 0x2164091811d00fe 0x35e374885480ff) (w 0xc645a784b51399 0x234414d83611f26 0x1fc06b88ad111e 0x83c065407f9096)) (q (w 0x145c2e68ffb0602 0x25407e817b0a4e 0x3e4c18c88390316 0x1c2d584210206) (w 0x2cec346829b0006 0x22fa065c07f0246 0x1a3446180cb0dd2 0x9ca03fc00300fe))) (q (q (w 0x1bba03fc07f0206 0xeb4226809709e2 0x1fc081882b012f 0x3a03fcf15000e) (w 0x293441084ad19ce 0x13b429083ad0f32 0x112c27e88528197 0x273206bc00700fe)) (q (w 0x48e44489b70e86 0x35c18c8aa904e6 0x35e42581030992 0x69e62c8bdd1dd9) (w 0x19140e3844b09e2 0x9ce5ac869b075a 0xc6438b8c930e45 0x71c0e883c30cbe))))) (q (q (q (q (w 0x1fc06b82730c8a 0x35c1398173000e 0x13f206bc00700fe 0xb9406743018896) (w 0x1c08183010246 0xc55440cf8632 0x1fc4298103019e 0x12f415240cf81ae)) (q (w 0x112c180852505ca 0xf0c18c88531926 0x1fc32f8007019e 0x2a2a067c0d70d1a) (w 0x310434a8a231e56 0x35e2b686f90aca 0x1fc22580cf1e2a 0x3bf441e407f800e))) (q (q (w 0x1fa067c8351082 0x118c437407f8266 0xd4403f41238396 0x248c1ff407f9e2a) (w 0xa9632286fb1dc2 0x2392065c44d0195 0x171c2e4860f06b2 0x1c2180c5a7100a)) (q (w 0x185464081990ebe 0x273c75f8393085a 0xd8421284530026 0x20c047800e80e3) (w 0x2acc06083468107 0x11840b5845707ee 0x3062108300811f 0x3edc22a89af0c11)))) (q (q (q (w 0x5ac4848a8f0e4e 0x14c426482eb019e 0xd842c383a4819f 0x22b446888731352) (w 0x33e29884c9019e 0x1e34389825f10f1 0x1b546e881990eba 0x18442d8801d1bca)) (q (w 0x20f45a28b0d1316 0xdba180c5311692 0x1dfc49c87a71226 0x3edc61684551e62) (w 0xc040b589090142 0x25c42c85311692 0x173c06080cf0786 0x25e298807f000e))) (q (q (w 0x373c18f87610f35 0x16c436a86b51ba2 0x2c344c5861113ce 0x25c44f80c11136) (w 0x214c03f80070a62 0xe942288010812f 0xd8443989a9093a 0x462988835107a)) (q (w 0x183c33b8257162d 0x113c21389fd1bca 0x5ac484857d1f6e 0x14c422586450dae) (w 0x173c1758010819f 0x4629880c10992 0x33c00882731055 0x25c03f884b0992)))))) (q (q (q (q (q (w 0x4678a8853000e 0x169c00289371111 0x1fc1738010812f 0x112c50282a48023) (w 0x33e14686fb0c8a 0x250419e85bd074d 0x89435e84ab03fa 0x8c1c182070412)) (q (w 0x3cac20c862b070e 0x108440285c70b92 0x32c2b285a7000a 0x9ce003807f0022) (w 0x1d7413e84250f19 0x1ea413ec0190332 0xbac4188b4f0636 0x222c6f286e10a6a))) (q (q (w 0x22044db8883132a 0x1fc13980cb0e3e 0xb22139c0070022 0x7f4180c299036a) (w 0x8b41c380230586 0x172420c862b044a 0x169c21088050b8e 0x1e140cc4023800e)) (q (w 0x239418d80710032 0xd845fc86111472 0x2abc1a64071907a 0x2bec18d83130d0e) (w 0x1c442a836117f2 0x16ec13e407190b2 0x356c5fc8e191472 0x31c44d89931066)))) (q (q (q (w 0xbac065857100e2 0x9cc01180cb109a 0x4403f80070196 0xc8a011c00310a2) (w 0x1c62b6896103ea 0x1a343b1816502bd 0x107c18282ff0df2 0x19cc13d8cd91d2a)) (q (w 0x1204502899b1446 0x35c038899d07fe 0x1914225856d0df2 0x4403f80070046) (w 0x1e427807f05ce 0x3aa470586110835 0x1dec12f87670efe 0xc640b58cfd10f6))) (q (q (w 0x8e1cb80588023 0x301202ccabb0e1d 0x320a038cf871b1e 0x704186407f8832) (w 0x32e50f8856818f 0x37a0afc3991379 0x2fcc1ec8a1b07ba 0x15245ff884c83eb)) (q (w 0x4741718848845b 0x57c0e5892e84e7 0xb8c425427d9876 0x1c4248f9105ff) (w 0xee4007432386a2 0x1af41ff8d271436 0x1ad4780434d87fe 0x38ac4c2436f862a))))) (q (q (q (q (w 0x1de21c1c0fd06de 0x30121c3c70f12b6 0xc8c08e4393808a 0xc64733432390b2) (w 0xc1918850874b 0xe9e01083468647 0x298c41480331e89 0x6fc0c785a31712)) (q (w 0x215c42a8dfd1b56 0xe9c42443d984de 0xf76191800704de 0xa5c5ee837707fd) (w 0x106e1d684f111d2 0xd1a20fce9d0419 0x36aa22bc26f008a 0xcc6c64461827e))) (q (q (w 0x36ac59882cf0026 0x212442b8dfd037e 0x3b04010816b04de 0x4c56384d08067) (w 0x26ac6fe8dab0c6a 0xca244ce3f04de 0x212a019c0070646 0xcc19184919d5e)) (q (w 0x70402d8db4893b 0x3ec4fe8ce11bca 0x20ac01a81010b56 0x115423184c90dae) (w 0x14c42be858108be 0x198c582405b90ae 0x4e412e82671af6 0x332c424426788c2)))) (q (q (q (w 0x212c25ac3230957 0x14c413344d18066 0x16c268882b10ae 0xcc1918007093a) (w 0x224c20d881c8067 0x3b042c0846308d2 0x14c400383231d5e 0x169c761405b8066)) (q (w 0xd643078611107a 0x20d44fe8e171bca 0x1604213846308be 0x14c426486d70afa) (w 0x212202dc03300b6 0x40407d8ce10e62 0x16ac231845508be 0x16c26c80350b02))) (q (q (w 0x14c400384c90646 0x84424405b8066 0x99c16f888084cf 0xbc6c6441b9d5e) (w 0x35b43e68d8c893b 0x1244298826f1d6a 0x1c191841b026e 0x1364440441b80b6)) (q (w 0x132453584b51066 0xc8c019805b0836 0x2a4c4ec44b5800e 0x2c040ee802d1f4e) (w 0x2d5c2fb81b50ca2 0x20aa268c2c50d76 0xb443844fd8836 0x136c26e84ad0262))))))) (q (q (q (q (q (q (w 0x26fc280838d0856 0xffa098c4c90786 0x1f402581f5078a 0xd3c33681dd04ae) (w 0x17dc317864f0ca2 0x21341d686bb16ae 0x1c35288150262 0x5942bd85a70b9e)) (q (w 0x106c25a82c50a62 0xd402d81690066 0xc8c00384c909fa 0x7c43328e5680fb) (w 0x3ec67081bd059a 0x117c09c813f0202 0x16ac03e846308aa 0x16c25a84fd006a))) (q (q (w 0x14c400384c90646 0x243c1bb882c80b7 0x8b403ec3ad09e2 0x2072098c165008e) (w 0x11a4098889300fa 0x1c9c0b28bff0af6 0x237c2a485311d5e 0x20ac26c884880fb)) (q (w 0xcc02d807d0992 0x2052098c0070646 0x20ac01a822d09a2 0x113c22a84690262) (w 0x237c200807d0af6 0x14c4019805b0a92 0xce00384c90646 0x16e71683130911)))) (q (q (q (w 0x214a03eca610585 0x9bc23040338066 0x26604c80ba8263 0x193c35f83051621) (w 0x58c0ac8e870a32 0xffa05dc0a50aca 0x7d634b86bd1432 0x272432882431621)) (q (w 0x159404280a50176 0x13bc7fc81f510c6 0x148414b83fe810b 0xc8c16f884883eb) (w 0xa5e2b28860845b 0x3abc42b805b1095 0x16e1918007045a 0x205440684fb10a9))) (q (q (w 0x16c425884d010a 0x355c00780071d5e 0x218c2b284ef0646 0x294467f405b8066) (w 0x23b4015838d18d6 0xf640df837d035e 0x7d41e184c910ae 0x1da4046810d1096)) (q (w 0x355c007805b18d2 0x218c7578565000e 0xc8c01984ef045a 0x8ba015c03302f6) (w 0xecc520405b8656 0x382042c5650c9e 0x31a40fa40e18662 0xbb442441f589da))))) (q (q (q (q (w 0x8be19183dd045b 0x20fa1a7c021154d 0xac4154377948e 0x9bc037881886fb) (w 0xf161be8007045e 0x3b041e281311155 0x212c1be8007045e 0xdf652388568263)) (q (w 0x1c11781310dfa 0xa5c42b41318066 0xcc117813109da 0x36fc1a64131800e) (w 0x2162b280851d0e 0x8bc162802b05e9 0xaac4b3422f800e 0x294c27d89488557))) (q (q (w 0x2c05d434d84e2 0x2ec12380848177 0x20d41a68813010b 0x24ca05dc3270dfa) (w 0x28245af866d08ee 0x9c6138846709f6 0x1bf413880851029 0x38405d884d064e)) (q (w 0x1594352822f0dfa 0xcc09880070056 0xcc2b281f50646 0x604117402b8262) (w 0xae42c802b0066 0x2ff421280390259 0xce03783610282 0x250c58987311ebd)))) (q (q (q (w 0xa5a042c1bf1412 0xac78a40bb89da 0xf442168c868057 0x213a070c06f08a6) (w 0x1d74396402b8056 0x4b658087410276 0x24043088ebf065d 0x6b60d6887a8263)) (q (w 0x118c6a68d65195d 0x169464c870883eb 0x6441b887a30e26 0x27cc50481ef04ba) (w 0x118c52f806f03ea 0x238a0fac397072a 0x185c71b822f8cd6 0x389c48e839503ea))) (q (q (w 0x7d6231806f137e 0xa5e14d811b0e5d 0x302c697840b1b1d 0x35cc3878463144e) (w 0x37f46d58d330026 0xc8e13781bf1cca 0x4c0b684690139 0x37f46d583231a66)) (q (w 0x27613781bf1cca 0x102c7a084a10b7d 0x2ca448e81b7184a 0x297c5ce866f1d6a) (w 0x1bc05c8a091c4e 0xc8e08b8ca708c6 0x21e436a840509a5 0x186434086b31a5e)))))) (q (q (q (q (q (w 0xcbe137831b134a 0x346a1e2cf0b03e1 0x45c137832f1d6a 0x138418d834e865f) (w 0xe9e7c883a6869f 0xf661678c7b03e1 0x5940238d8b1099 0x2d6434d858c87bb)) (q (w 0x3a544d68356880b 0xaec0f6435797f6 0x2274171883e8817 0x220475788308837) (w 0x332478686d48857 0x3d1c7a4442d8a62 0x2a845c485a314c6 0x3941664455837e))) (q (q (w 0x6c66442cd8546 0x1b3c29a8be888c3 0x28a441944698da2 0x12267fd896488ef) (w 0x12d601586f908ed 0x13bc0b28ab708ed 0x18842ca859b0ffa 0x197c36886cf0a4e)) (q (w 0x11b223bc4810802 0x218c277889b0fe6 0xffc379864505aa 0x159435286f10d7a) (w 0xbd216ac1f70df2 0x6ac24444d1858a 0x80e3138c950406 0x80c05d8375119d)))) (q (q (q (w 0x1344144867d05e6 0xb1423b830f05aa 0x19143578695000e 0xffc31384810de6) (w 0x29e40fb86f10d7a 0xc42885650d4a 0x227205dc02b0df2 0x18bc0038aa11452)) (q (w 0x1af41ff86f30c8a 0x21442b286a50de2 0xac0fb86f90006 0x159453c40bb8176) (w 0x99a16ac6f90d4a 0x11de1a383430632 0x9cc25544899096 0x12746d542738912))) (q (q (w 0x3a442644899d6a 0x183c0d2849d90aa 0x2d0454686af0d9a 0x43424488570c8a) (w 0x2c5c2988eb51a36 0xc6419f82c50056 0x134613980070686 0x18bc1c6810d19d9)) (q (w 0x6fc4d58b31059e 0x251c46344d98d4a 0x229c24181ed0f52 0x2d041ea869916b2) (w 0x134426c88c90c8a 0xc64187833f0056 0xf5613980070686 0x395c0db82cd1aa5))))) (q (q (q (q (w 0xfdc05a89390e8a 0xf7402880e908a2 0x346c0ac810d0296 0x14c475a857b0152) (w 0xc6418781650006 0x4dc02383430626 0x11e2008347008a 0x15ac2b483ff10a6)) (q (w 0xac32f83d50a92 0x3052028c273000e 0xd41ff83750406 0x20fc32586950d7a) (w 0x8c475786f30de2 0x1c44e86fb1fba 0x7320a5c6a50056 0x226c4c987a90316))) (q (q (w 0x1b44366860f034a 0x2a3434c86af1126 0x52c3228b551682 0x3ad468d810d0706) (w 0xac26c88530a62 0x14400382c50006 0xe0c42941cd84e6 0xf245974203820a)) (q (w 0x26ac59884290ba2 0x8c60018dab037e 0x215c42586fb06ad 0x15f42bd81650462) (w 0x197c36b85311d6a 0x214c2a480070056 0x1461398051039a 0x73636b8ac91095)))) (q (q (q (w 0x732118c05f0431 0x179a139c05108ee 0x12741abc9611e6e 0xac2448857151a) (w 0xd0c58b8319058a 0xffa1bac10d000e 0x15242b58569008e 0x197c75a8d1b06ea)) (q (w 0x9cc00380510056 0x4ec244404790a6 0x23dc55543759b56 0xf5635286fb1d5e) (w 0x354c1648e850e79 0x264c25d80e50d12 0xd5c546803507aa 0xac1ba88570c8a))) (q (q (w 0x14c475a82c50006 0x29521bac10d000e 0xffc1988a65089e 0x15a4375884b0af6) (w 0xdd42a486e50ad6 0x14c41018eb51a36 0x1c02886a50056 0x2144429804704e6)) (q (w 0xc6c1a140478006 0xc743a34051808e 0x8b4003818d0a62 0x80e023805110a6) (w 0x3282139c3311095 0x87c36643758536 0x2d040a5421f8da2 0x52e01588511fba))))))))) (q (q (q (q (q (q (q (q (w 0xac42b82511d29 0x1abc16481bf04e6 0x83c298821f0d06 0x80c0038051008e) (w 0x1be4516404790a6 0xbd2028c5650d4a 0xc2c1ff8a3109de 0x5940108d4900a2)) (q (w 0x1c01586f9068e 0x11c7a68565067e 0x15943b942039e2a 0x94408184b484a3) (w 0x159437c805103ee 0xb6409742518056 0xb540fb874d0352 0x1a6434b86f30c8a))) (q (q (w 0x1a9437c85650de2 0xc42882511102 0x28a402382030056 0x21442b286f900a2) (w 0x14601580470006 0x1be427789d11a3d 0xcd4179412f8aca 0x1c015812f02e6)) (q (w 0x6a6101884a82e7 0x14602886d71592 0x214416a820f0175 0xaa05dc02b0006) (w 0xcdc2f4412f825e 0x15b40d4833117f6 0x291c05d88570c8a 0x80c4288051058a)))) (q (q (q (w 0x1c00180470df2 0x12bc42540478056 0x395c69a8be880a3 0x6a6757883c8177) (w 0x2d40f58391079d 0x2d2439d8e0b081a 0xc6475082631d52 0x39ac33f8d6a8407)) (q (w 0x964101877908d2 0x26d2101c31904c6 0x3edc2c0846b08a2 0x1f3c3fa842d0682) (w 0x2d243be87130efe 0x98c42982738a62 0xac32f85ab04b2 0xb56023800704da))) (q (q (w 0x106c54c805703dd 0x40c08282bb1cd6 0x1c4c58d87f5085a 0x3f4015865f0ef2) (w 0x1c4ad80471612 0x396420d40578a62 0xc2e29881030da2 0x12ec15d80b103dd)) (q (w 0x39642ef86851a6a 0x8d429880fd0bb6 0x5f45bb40b18472 0xc3c0588825113a) (w 0x8d411c825b0616 0x95c015884900ae 0x15e0e68007008e 0x214c16a85ab045a))))) (q (q (q (q (w 0x1f3c133846a8163 0x12f45a280e90f96 0x14c45bc82731692 0x98c12c826d0006) (w 0x197c003885302fb 0x73605880470056 0x8d62d184b70d15 0x8d420d4267911a)) (q (w 0x40c36382b704ce 0x15c0c98a910e8e 0x25d202bc531000e 0x1c02b8235806a) (w 0x2c40e688530006 0x2c24082838280af 0xa8405d40b18a62 0x1b1416486830d12))) (q (q (w 0x2ee2988b09037e 0x115470d8bd31351 0x2ec2d585a3006a 0x2c442b81bf0d8a) (w 0xac32f86d70a62 0x214c0018007008e 0x964139405780ae 0x2ee2988b0904da)) (q (w 0x98c13985ab02f9 0xffa082c26d04b2 0x29c20bec6bd0986 0x15a42bd83ff089e) (w 0x189467141cd8a92 0x1af44cf817d07fe 0x21242578c3d1682 0x14c42fa82b3039a)))) (q (q (q (w 0x11c12b80570c8a 0x1441ab417d8056 0x11c082885102fa 0x17d4001865f000e) (w 0x20ca028c02b00ae 0x5f64408893080a 0x17ec44182e31069 0x183c0be86fb0cea)) (q (w 0x17e40c98a910206 0x15c322825710aa 0x11c08288510a62 0xc015865f000e) (w 0x414028823500a2 0x11c015865f000e 0x39468d40518006 0x11ac1a08461020e))) (q (q (w 0x1ccc3e78b7901d2 0x1de43be85ab168a 0x9b412c80bb1692 0x3a62988b090006) (w 0x73430781f90295 0xacc1ab8bc5034a 0x19142e782570bea 0x2144162853100ae)) (q (w 0x11c02880b101d2 0xc015865f000e 0x41e0d4889a820b 0x26a40f286890591) (w 0x69a0a5c5310962 0x2d641d684f10d36 0x20cc44985fb038e 0x17ec152417d8c8a)))))) (q (q (q (q (q (w 0x5f475788351716 0x41401a81070296 0x14405880e910a2 0x11c015865f000e) (w 0x1f9a028c00300ae 0x15e18c89ed0972 0x1092028c05110a5 0x12c470c8dd903d6)) (q (w 0x2c65a2825906c2 0x17a2082c48b102d 0x81c37c86450ada 0x80c3a68882820f) (w 0x11c015865f111a 0x49a0a5c00700a2 0x207c45a817d9d0e 0x1be40238257000e))) (q (q (w 0x69e02885650056 0x69c101817d1049 0x1be412b865f116a 0x1594023826d0056) (w 0xb743a6800700a2 0x52e028802b0296 0x49c6f085430c59 0x1a9437c881b091a)) (q (w 0xaa402d41278aca 0x9b40a5812705ba 0x144015804704ae 0x9b40d3405b800e) (w 0x21520a5c047000e 0x514409405b80b6 0xac05880330a4e 0x1445a2804704da)))) (q (q (q (w 0x1d340a54033800e 0xb7416f801f0066 0xac12b8057024e 0x1594023800704da) (w 0x213200fc05b00a2 0x49c16f80210066 0x1c136885500ae 0x15940238257048a)) (q (w 0xac02880d70bea 0x2184412401f803e 0x1c0158cbf09de 0x21442b40338aca) (w 0xcc01586f906ee 0x11c003826d003e 0xac3a6884d00a2 0x5ec17a403380a2))) (q (q (w 0x120433c841d0b36 0x9242f983b307fe 0x41c3798695133e 0xcc322856d1882) (w 0xcfc01586f904ae 0x15943528047000e 0x3c5400f82c500a2 0x8b40b98250803f)) (q (w 0x14400f800310a2 0xcc37c837c8067 0xc0158851000e 0x41c7ee403380a2) (w 0x159432286f3066a 0x2e944d940578df2 0x1c1e082d71056 0x1be432288f70d4a))))) (q (q (q (q (w 0x15c4c988930aca 0x17d40238257048a 0x144001885101ae 0x26ca02dc01f0056) (w 0x4bc2f98833071a 0x16c083899f0492 0x1a5402b88931326 0x91462086f30bea)) (q (w 0x11c12b864501ae 0x159435280070df2 0xc015801f10a2 0x1e427803300a2) (w 0x33f400fc2590c05 0x64c2ff403382d6 0x14638e84de808f 0x12943528c5111be))) (q (q (w 0x14202bc00709d6 0x14600384a50d4a 0x212202dc9f51f25 0xffa02bc2eb00ae) (w 0x276c4034085928a 0xf244d38b388163 0xd645ae4107871a 0x21c00741279786)) (q (w 0x15c415408780f6 0x3e1c09389fc80af 0x49e28285270992 0x3e2412f83130ef1) (w 0x2af46f88b1707de 0x1eac68b412f82d6 0x2e9c0978848828b 0x1a942318c050a92)))) (q (q (q (w 0x15c0b58007094a 0x212c429884d10b2 0x129466984be80af 0x76c1ff837309d2) (w 0x1c02b8adb0e0e 0x4be4fc882a80af 0xe4c41a414b800e 0x52c02b41739082)) (q (w 0x1524172817282fb 0xb9441d805702fa 0x1844360417380ae 0x27f407c83bf0722) (w 0x14145d388571f0e 0x1b5c602899708c6 0x1c25286a50966 0x1c7c426816b0992))) (q (q (w 0x5f60b9805710b2 0x21640b585491d99 0x212c429817302fa 0x2cac32b8b3282e7) (w 0x1c56d84e90d4a 0x13a451d857c82fb 0x212c172804506e6 0x76c1ff817d0a92)) (q (w 0x15c0b98adb0e0e 0x330a02bc853000e 0x4940078cb113ee 0x137c62b8b951eba) (w 0x129435284eb1f2a 0x214c07989d5000e 0x390c42941739096 0x13920d3c17302fb))))))) (q (q (q (q (q (q (w 0x7f20d4cdef0096 0x3a320e3c80507f2 0x71c281807b13fa 0x3ac432e827b07fe) (w 0x1b5c40283f914da 0x37b203dc007109a 0x2d242c08c2d020e 0x168c56b85090a56)) (q (w 0x3e1c00386d71792 0x6a403d41cd82d6 0x13241ff853d077a 0xfe432e84a50d4a) (w 0x71a03dc805000e 0xed4272804b007e 0xe8c0838eee807f 0x1a942598141174e))) (q (q (w 0xb0a0d4c007094a 0x1a4c06d80df02ae 0x311c1258479040e 0x1ac0e3881503c2) (w 0x1ec01f81a900a6 0x21544028eb104f6 0x21347c389db039a 0x4dc32f84a50d4a)) (q (w 0x212442b816b000e 0x214c0d3817300ae 0x3c23f888a807f 0x223c41889d310c6) (w 0x23fc27384a50dc6 0x1c113810d0632 0x2202029c007025e 0x14c4198c0911fe)))) (q (q (q (w 0x1294113810d0dc6 0x2ba029c00709ce 0x218c15a8841061e 0x280c4028385001e) (w 0x139c37184c10a4e 0x86c6f6407b894a 0x2be7e78b3f129a 0x3c1e588631069)) (q (w 0x2bc42a838500f6 0x2d2450183590dae 0x139c37184c10a4e 0x108c42b8007094a) (w 0x1c27384a51402 0x3c3f1889a80f7 0x227c41987af10c6 0x280c293835900f6))) (q (q (w 0x3c0c1c680530982 0x1a9402b84e70dc6 0x20aa029c007094a 0x14e029807b9262) (w 0x15e0038f6d00ad 0x2be08688ff1091 0x13941c6813b07a1 0x1c25286a5021a)) (q (w 0x14c47f80db88c6 0x213442c884910a6 0x11b40288ac880a7 0x1b5c02984e70dfa) (w 0x15c1708057000e 0x212028c05705ce 0x1c56d84e9047e 0x5ac058405180a2))))) (q (q (q (q (w 0x137a029c84b0396 0x129435284eb015e 0x390c4404057800e 0x48a042c0571056) (w 0x2c655e89850886 0x14e0298e43113d 0x2140298e431125 0x1440038b211056)) (q (w 0x14e498885300ae 0xf42042cdeb16b9 0x3afc3c18c05017e 0x361469187750862) (w 0x18445ce8e370cce 0x1c7427240bf88c6 0x129435283b30247 0x173c0584157800e))) (q (q (w 0x1c590884d00a2 0x2124415885900a2 0x337449c405380a6 0x14c42941739b06) (w 0x69e27588e880a7 0x1c02980af044d 0x2be003812f00a7 0x2ba0e3cf89079d)) (q (w 0x2be429884b1c86 0x2ba0e6ccd316b9 0x2152057c05305c2 0x1bd442c831913a6) (w 0x89c59982e11096 0x14402980af09ce 0x2be0798053800e 0x1b5c54781271809)))) (q (q (q (w 0x214c4268859000e 0x2c84093c137008a 0x212c00380af00a2 0x2bc02982e6815f) (w 0x2be72789fc80a7 0x12942738a191449 0x146003805100a6 0x2c8a01fc03f1095)) (q (w 0x136c274823f128a 0x1a9401f805389d2 0x27aa01fc007094a 0x20ac55c881515da) (w 0x76e1c6828d1262 0x2b62a280ad02c1 0x212442681db0245 0x1a945bf8007094a))) (q (q (w 0xfc429805300a2 0x58600384a50d4a 0x13ac26f810d0595 0xa6c00384a50d4a) (w 0x786721884a83b7 0x33c42481db1056 0x5860b0885300a2 0x27720f5c05b1065)) (q (w 0x1a9402941f99536 0xb9c01f4203894a 0x23ac575403f82c2 0x2d02113c4a509d6) (w 0x3a4c19582c30d32 0x89c415419f833e 0x3dc0d1422d800e 0x8cc1dc820d1d62)))))) (q (q (q (q (q (w 0x2af40868af309ca 0x1a94177834707de 0x1c028865f094a 0x6a4032806b033e) (w 0x212c426804513b6 0x89c0678849045a 0x1440b0803f1642 0x7ac418403f800e)) (q (w 0x2f140e7841e80cb 0x2752035c9610b4e 0x33e01f800713f2 0x3de10080b51c6d) (w 0x33c0b0c2e11095 0x78442940cf807e 0xfc067871e833f 0x33e22580d6807f))) (q (q (w 0x33c500854114fd 0x14401f8ec509ce 0xe1a01fc007094a 0x3fc52580f90a4e) (w 0x118c52f8f9700ee 0x220c418888d02be 0xb32028c4a5111e 0x20fc41a827d037e)) (q (w 0x36c42640cf9082 0x256a06bc03f1876 0xe3409140db8a4e 0x35c4558123937e) (w 0xfc00384a50d4a 0x1fe4789895a81af 0x43c54d86c517aa 0x6fc61d806f03e2)))) (q (q (q (w 0x3fc06b88d5115a 0x14414d8375019e 0xfc35280070992 0x1a94029805710a6) (w 0x222a028c007094a 0x1c640ed888f099e 0x14401f84eb11d2 0x48c41540cf800e)) (q (w 0xfc00384a50d4a 0x2c840678849109a 0x214c42c8051000e 0x27e422b883280a3) (w 0x3e5a067c03f000e 0x213406bc463159e 0x14425286a5019e 0x2842067c03f000e))) (q (q (w 0x163c4c6830f0416 0x12942d38fe9070a 0x3fa406d877c821f 0x1dc07c88550e2a) (w 0x215c07f8df502be 0x26fc1c684e51666 0x2134252846314be 0xec6fc40db8d4a)) (q (w 0x43c42a819313e6 0x3fc05280f905b6 0x10bc2728b33102a 0x3e5c1c6816502d2) (w 0x1a94231806f137e 0x21342e782c5094a 0x144067814b01b6 0x14c42c803f000e))))) (q (q (q (q (w 0x214c00384a50d4a 0x1c259805a80a3 0x15142078b5c819f 0x3b841ff86270cf2) (w 0xa2441f864502ae 0x20cc37d8b7f143e 0x1c02b8831019e 0x15e028803f0d4a)) (q (w 0x26cc3df80371249 0x3e1c0ad80f908a2 0x2bd407f8f97020e 0x12cc352831902d6) (w 0x212c01f8007094a 0x220c1d28892819f 0x212206dc03f019e 0xda065c03f0196))) (q (q (w 0x215447f8abd01fe 0x32c5aa83571092 0x15c06d884d007e 0x1294352805300a2) (w 0x33c4154057800e 0x2134003805713f2 0x55419480ac8197 0xffc16c80070412)) (q (w 0x2d5437986bd0c96 0x1bec5bf83351b12 0x15c02886a50196 0x1c25286a500a6) (w 0x1cc40d4405190a6 0xfc037816b00a7 0xd644e1885880af 0x1c7ca8a7d071a)))) (q (q (q (w 0x2b6426882b0d4a 0x212a065c0d7111d 0x1a94065805780ae 0x32e01f8007094a) (w 0x32c4568e551125 0x2b601f8051015a 0x346a065c0511cea 0xe34272810d0036)) (q (w 0x118c4df8a9514be 0x1bc00384a50d4a 0x1bc02940cf807e 0x33c42c4053807e) (w 0x14405680cb0956 0x113c7de40ad909a 0x3c1e5881b15d6 0xe341ac8499024a))) (q (q (w 0x29f44ef84df18ae 0x20c421584eb1f2a 0xecc66940cb894a 0xe34086879d10ae) (w 0x13ac7ca893d09be 0xfc00384a50d4a 0x1c35280cb1056 0x1ce43d640cb80a2)) (q (w 0x438d810b019f 0x2bd40d480e5020e 0x220453580d79f2e 0x1c25284b30d4a) (w 0xd42d5806f026e 0x15e02b803f0992 0x14c0b480a71029 0x6ac31289651092)))))))) (q (q (q (q (q (q (w 0xd402b8b7f064a 0xfc35284c90196 0x14e42680ad00a2 0x15e0038203025e) (w 0x12cc352802101ad 0x16ac0378007094a 0x212c01f84c9006a 0x80c02980571996)) (q (w 0x80c4268051000e 0x1a01fc853000e 0x20aa01fc03f1eda 0x1a028c00709d6) (w 0xffc00384a518a2 0x14401f856b0ad2 0x2441c0895c80a3 0x15245d18737102a))) (q (q (w 0x13ac01f85690ad6 0xfc2b28853000e 0x1c25980651096 0x14e01f8565033e) (w 0x38dc5ea405780f6 0x18447b980bf0466 0x23e442a832101c6 0xcfc36b80850666)) (q (w 0x72c0b28cd30536 0x34fc40a80a910b2 0x1c4248bed00a6 0x15a41ff80570a92) (w 0x1594429803f0ad6 0x7ec33d4065807e 0x1ee01e80dd04a6 0x24601f856510a5)))) (q (q (q (w 0x2bb4054807b0525 0x205424286fb051a 0x194048805717da 0x15a41ff854900a6) (w 0x142029c03f0ad6 0xfc2b2885303c2 0x3142029c05305c2 0x212a02bc4a509d6)) (q (w 0xf0c2b2882b024e 0x15ac2b483ff00ae 0x2f6a032c007007e 0x2f24284407b8896) (w 0x2d7420c807b10ae 0x14ac2278451051e 0x15f42bf8e8d0a4e 0x15244258855008a))) (q (q (w 0x15c1e184010aca 0xffc02980651426 0x1c01f856b0ad2 0xb9c01f856510a6) (w 0x1b24098405380a6 0x14ac04288551512 0x118c4df8cd30af6 0x1524003805110b2)) (q (w 0x15ac2b483ff0802 0x73202bc053007e 0x15c02880351bd6 0x15ac2b480070992) (w 0x215202bc053007e 0x3e42938085006e 0x1c57a80ff0afa 0xfc2b4856b0a92))))) (q (q (q (q (w 0x262032c05300a2 0x2a42a2803d1fda 0x2b3c40a84850522 0xf609b83ff02ca) (w 0x19429380850069 0x1445f6803d0afa 0x152400384c900ae 0xf0c01f85690ad6)) (q (w 0xfc2b2885300a6 0x21342748944807b 0x15ac2b483ff000e 0x2d201ec03d007e) (w 0x216a01fc99119aa 0xf8c5b24051807a 0x8444b782bc80a7 0x114402983170692))) (q (q (w 0x14e2f28ac50afe 0x15e3e482f10c09 0xfa032c0e50e1d 0x15342a986b10bf2) (w 0x1ee231809e807f 0x1ac42318a7317fd 0xdbc4c88fdb10b2 0x14442680918a62)) (q (w 0x3c1415d8dda813f 0x15d44ab87dc815b 0x255c1fb40bf8aa6 0x32e2a684590aee) (w 0x35e1e5823107a1 0x12c206dc2191719 0x2b440a40dd8326 0x3b241e540ad8b3a)))) (q (q (q (w 0x14c2bc84b90446 0xb4a029c52f017e 0xec00781ef0316 0xd6410c83c7005a) (w 0x139421784970976 0x153406580d7071a 0xb609586ad0a92 0x6e40f9818d16c9)) (q (w 0x1f2c735830d00be 0x254c5a687bb0f7e 0x3f6c016857b08b2 0x1674056805301fa) (w 0x28aa016c84900a2 0x14e708863b0722 0x17e02f81c103dd 0xe341cc80db09c9))) (q (q (w 0x8441aa8278815b 0x1e2473580c700be 0x35c5cc8b9b08ca 0x15242a680ad06b6) (w 0x1e4a02fc0fd00a6 0x11640b7875512a6 0x17c2bd857d08ca 0x197c2ce80530a62)) (q (w 0x4dc3568051013e 0x14e01688490256 0xae412d8c0f0b7d 0x5bc0f781f1031a) (w 0x8641e387530076 0x125c4eb84bb0f1a 0x160406b838d09ca 0x15342a480dd1fb6)))))) (q (q (q (w 0x17c22c803e80bf 0x1ab4028809f0cbe 0xb4424812b026e 0x167429880fd00a6) (w 0x213408e805111c2 0xdc47ea402d86a2 0x1fec0c880b50f56 0xc547898e0b150a)) (q (w 0x1ac4100829d1c6e 0xa1a01fc52b0a66 0x10842e340538472 0x27e298889880bf) (w 0x22ea056c5311171 0xe641ef40bf8a62 0x158c70140c78722 0x1bfc43a40cb8abe))) (w 0xd789de 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,712789),(2,127008962437172),(3,2089172),(8,34155733464312479104696345),(10,59380405968901),(11,628947897750361596845895303334),(15,277324865334817247065232637977),(16,100609676443681),(17,508954591547760647),(18,846767450393624709),(20,8597155632980245938341),(21,17114726612),(22,7933054824773782773813),(24,47832446869511),(25,277327888461077072125037453337),(26,8412152194057900466201),(27,250085952787394315655435141124),(30,2089175),(31,2576143347552444667417850613768233),(32,68010268689595097966780576),(34,123155503390753),(35,250090185171618751255503347753),(36,42374010715946587046437488984683856004),(39,1013416031312281672),(40,1761406),(41,33854018585804027250221100),(42,144128933447737351),(43,21103969164385073115175331396954947616),(44,1787976884512931844),(45,378338106518446104),(47,8707903660214080274472),(49,454889953395154949),(50,218254601666564),(53,631423777865821340842898915368),(56,14610330266468010762272),(57,653661659850430338636724617220),(59,508963388110790697),(60,69825834000437),(61,38387564200849227488174121),(62,8117414167029421744180),(63,131957301747901),(65,110510717607976),(66,8449599697538193727694),(67,80274080735272),(68,67077122334797),(69,1008912430208385040),(71,240187571588616422325120868369),(72,8855009165865279627317),(74,8560320664682027982908),(75,40878588658345834333469803795362250777),(76,34564106562010543295006309156171841577),(77,132506520821961),(78,279805582297411218033504231448),(79,1008911875889078336),(80,62126769430560),(81,572018732172845116),(85,123708816752773),(86,1080980466318450781),(87,59544245623418510056718409),(88,279805280065893258483735003161),(89,8560320664683168636980),(90,33853944789827131569438764),(91,123709488177236),(92,391853303446970375),(93,33853612734920256263692329),(95,1144030862041161821),(96,8523427136951720247336),(98,314470623591221515579541758022),(99,31133160611323677587709977),(100,572010484829167641),(101,8449622218285445210325),(102,499956188252135446),(103,2662677),(104,14227513369),(105,77379554490038380328001569),(106,20937612818534210665140840690178269188),(107,1085491219684401305),(108,132506520821832),(112,4169319985165457760281),(116,277327888387290093081353134121),(117,155037179535383),(119,15436079217),(120,69823915677937673894011027),(121,3489988632),(122,1753300),(123,33853612703391211319681077),(130,72846340961481333920702609),(141,391843407506776071),(144,900789752046477365),(150,30225174866423560580309015),(152,302091525466684568991571550249),(153,12952453160),(162,122407428963142300114427974),(168,65287897906426772071981094),(176,12281446440),(184,237704134838071717271615766544),(185,1947334176547951975436590399242286),(188,125908377215129),(190,123149664821273),(196,391859350760849433),(203,55531914305581),(208,70126146939162904421793832),(210,4888650045273899197649841059971124),(211,8523395679382884524164),(214,34155733464305881229557785),(215,125905155432500),(216,508963389251969103),(217,1026915284114505769),(225,19345063864337629121290247),(226,31132976062808249782771737),(227,14647043595785652609042),(228,21460573363691889757585447),(229,62128917127173),(232,127005875298344),(233,127004801294376),(234,132506789158952),(236,4990069519723467428909853051076740),(238,819750800901324841),(239,9408924968811891384480),(241,105565330513961),(243,14430150752),(244,69827176570927),(250,20937633086084302494315055600164479001),(251,1148550411231813822),(252,14646962521644497838084),(254,8560081975006121230376),(255,418877101442629640),(258,220455974060076),(266,572010483352510489),(270,9076883578784056729640),(271,8188035117),(272,633902378027517761154866208951),(277,117659958190103),(279,2555863417153749595076360365481992),(283,33853944789827131770781740),(285,572013781216280623),(289,7047444454062500708488),(291,779210706599944244),(294,9445881507353623863456),(298,8214690355568160367837084209479712),(304,14905478150204336472081),(306,1783457341564592145),(308,15089729411561979904017),(312,594281041702271853163058503697),(319,123709353992393),(320,132503634845841),(321,97318390079528),(322,132503030833192),(323,33854018585804027250196524),(325,7933032307332046069895),(326,132504104607784),(330,4685932415214894374937),(331,215426956307248636475016888324),(339,9445818460806795624557),(340,12282388532),(341,9076816018191838306356),(342,846766898892800052),(343,38387490413867435091746860),(344,123709353959571),(345,1085494519158989007),(346,103365100068916),(351,12013838388),(352,12684927028),(353,103366039732276),(360,8560320698772660527156),(365,869289846576922764),(367,12282175540),(368,12953509928),(370,12282175528),(371,12952436776),(372,53881573171255),(373,10268082216),(374,12281446452),(375,292764214496534550),(376,572010484225024017),(377,100065759109161),(378,105565331324969),(379,572024226576769071),(380,33539064520726),(383,12282175552),(384,12013854775),(385,8187813933),(387,2576135916889377861236767328682028),(388,69824156344390),(390,328789163828887559),(392,1819489987679658030),(401,153824579472819601674008217658437920956441),(403,12953559092),(406,8523364150336397279385),(407,311995045596486653606399123481),(408,140200686117036),(409,959379433189539985),(412,9445881521099196784812),(413,9445881507354093748369),(422,5608319145300522631185),(423,824220858578214953),(424,118203204689973),(425,9408924972111030395086),(426,69825900978223),(427,77077913371533558714646569),(431,4685981962510329921594),(433,15100813328),(435,631419546256495281921452195974),(436,224855832338438),(437,990911778010693765),(438,14647093138680357363716),(439,53332018683957),(442,30240126902313),(447,125908578640077),(461,69825901289551),(467,824220858578239529),(469,9408911450314413629510),(472,1148541614736023735),(475,9076883578784258318534),(477,38387490413872933992087596),(482,26391030841349),(486,6612318096553315727870111797805062),(491,70126220951342271513641092),(492,65287897906374545269661734),(493,972861642219077777),(496,69827176046639),(498,574473397201542205999301558324),(500,463926289104052231),(501,47284704698421),(505,277328795303105814277285838852),(506,7969952765943562543145),(507,224306412503116),(508,132506789388328),(509,302091525540503078181456650265),(517,274748717549297702),(520,8523669551),(521,69826572312624),(522,9076770979995400216723),(523,247606143699950350403966803974),(528,128108608659496),(537,8892371100951109099721),(538,128108474212392),(539,572019280922140745),(542,628946084029577262529404018834),(543,7637744768020833730696),(545,3691421703),(549,132506789404712),(550,128108608430120),(558,15052948532648913477649),(567,123709689569481),(569,255044061059634071797563301913),(573,51682885427222),(574,53882311630898),(577,103366038814757),(583,1013427024415604872),(584,10268180532),(585,1026939476592099475),(586,571986292754423816),(593,14351972260597132320786),(596,67626139557933),(609,1085494519158907076),(613,232759931426677612220204359705),(614,311994743623349229471658328089),(615,7969952768692341612585),(618,47834259382294),(625,8560320698773867495464),(636,1013427027905683609),(637,1031386441974095889),(643,224854490333216),(645,8707894648066151055524),(647,67075779764269),(652,121508518387858),(653,628947897159993720095716720790),(654,66498188960755343365898293),(656,1040455223679312073),(657,69827176489007),(662,572009935476015189),(668,118211727515701),(675,8523472967),(685,866596112205286806849086701590),(686,8523726907),(688,77380661308244186030014624),(694,1148550411634614491),(709,77078282337941882249027756),(712,1824027676261490764),(713,72846562295392469364818062),(716,62127776178221),(718,118211727499304),(722,213861857525859),(724,9445881510652964077758),(727,4021845122763840700453),(731,4685936918815997894663),(733,55529901105197),(735,302088200883787143912926838834),(736,69822679785517),(741,16107167847),(745,2576145823130181102813050780991534),(746,69218825511269061469970484),(752,6376087612),(753,932347388990988431),(758,6778658893),(760,8892362092100639424552),(766,277329096538314923719679672328),(770,314473646348316744244521140240),(771,38387527302859678928003094),(773,15089819498398605377561),(774,255046176864227267148081414148),(777,1480759518735630159382039777918980),(781,15033426007),(788,7933005275835657166888),(806,74356907868122318575288452),(809,4169256924872855199766),(810,2069021205924277774537687931355140),(811,972894631326457989),(812,314470925711986946496147177516),(824,463918595274367017),(838,117661972824128),(839,72543814182997471216967728),(841,77077913330979720786182196),(848,18611220419660878860834362446597111824),(865,29319919505393918195007513),(866,56628540219439),(873,495452588557656105),(876,21103786592985056144139077716493352964),(883,628941550225671781946043662496),(886,7969952762092855926825),(890,1040457422299242536),(891,571993588077164205907767263272),(896,118478530806414892184436742),(900,213856219611140),(901,4827785482278566801817606686490711),(902,216055242866692),(903,218254266122244),(904,9445602263833211363488),(905,213858904293420),(906,222652312633348),(908,1031443076353794181),(909,97926681115942210632744964),(911,12281348136),(912,3252489),(914,3350793),(915,53332622876704),(916,69826572197948),(917,108312969494662),(918,88255274414892394825711620),(919,378315564046663684),(920,247720521641435143),(921,3252501),(922,59379802447925),(923,10805780496),(927,3252503),(929,954863183070994486),(930,3350807),(931,50581561843748),(932,3219739),(935,3318043),(936,3350811),(939,76775054691295452928295118),(940,14647178713120658104329),(941,3350817),(944,3252517),(946,7969961796234306789479),(949,69826572197941),(950,3252519),(951,123709353959557),(952,628946084029577262529404018841),(954,216057927548972),(955,14646976032994075500562),(956,217707194990636),(957,35737685041184),(958,222105241501740),(959,224854020571180),(963,76775645023141755612676297),(965,167681563672652),(967,56631425687559),(968,67076987822125),(970,27204004159657838140555282),(971,51132458672198),(975,77078097884011393944461478),(976,8523364153085175996551),(978,77078097884011393944436902),(979,3252549),(981,3318085),(986,29319956398883712532529156),(987,3318087),(989,222657145061452),(990,14757823148216879308818),(991,217709342736460),(992,218259904036963),(993,224307217989731),(994,216060880781411),(995,572024229798141991),(996,4362559520),(997,1819489987478298665),(1000,572024230469533743),(1001,8523210791),(1002,70126147164364874680680500),(1005,1002769818758124531896023425049),(1007,38084963779533401053650969),(1009,1031442526463271045),(1010,12483657775),(1011,454900949786730537),(1013,2662693),(1014,3285359),(1015,1148541615004664012),(1016,8892371098750474723463),(1019,1031448024424554697),(1023,2474731300440585523099456342704172),(1025,20937612838337926415639070233078210578),(1026,125905154768936),(1031,250093509938992619872183500836),(1032,14647106647829904506884),(1043,574474001996506921287833665669),(1044,508963389318815791),(1046,8523364146484884848772),(1047,4169455102501000265774),(1058,33551454891329966674599942),(1059,7969961783588311982121),(1070,123709756711065),(1071,131407545245776),(1072,8191327264450965594153),(1074,2576106207839850581583383564312600),(1076,125908376821832),(1077,314470925711986937148620578848),(1078,574472188349523076264823423111),(1081,55531042086985),(1083,35737148137504),(1084,62129655373872),(1085,1837530776884404256),(1086,77077913344508114606137545),(1087,328798508603850769),(1134,18777292767210844236467410588609576984),(1136,1040478),(1139,69825297309718),(1143,463922444504735766),(1144,30239925592105),(1145,69825834000444),(1146,69827176570983),(1148,990911775527551116),(1149,454917442998018099),(1150,51682885394454),(1151,3691421718),(1152,508962286787223593),(1153,8523579452),(1154,118211795820677),(1155,35187862077464),(1156,436895898468360217),(1157,3542202753600629358668),(1158,106113677860960),(1159,968384431541919879),(1160,977365238222061640),(1161,1837530777152921681),(1162,64987179143083960426365063),(1163,55530505183240),(1164,2988701341749629755430),(1165,77077913371533560258298049),(1166,436896997912944648),(1167,69823436044574059461533828),(1168,8523726942),(1171,1040494),(1173,549501282114150470),(1174,9408911456361258533036),(1176,12953264168),(1178,224854490456110),(1179,609138438975003871652071530521),(1180,3320765255823988736044),(1181,77077913376038250873282585),(1182,120960709206169),(1183,34155881069802362142638084),(1185,14905261975772955222054),(1186,118761551667401),(1189,486444289455726633),(1190,56631627382820),(1191,463924642386616327),(1192,47833453879318),(1193,8523620443),(1194,69826572509278),(1196,69823768099481484590227666),(1197,6174498869),(1198,118207768879236),(1199,100615582834820),(1200,1148550411634647206),(1205,77077913200374231879483552),(1206,70126147164355522254413862),(1208,65289632116567778698338437),(1209,436896997912944672),(1211,33854018585813373099032620),(1212,8855482116403384385732),(1213,117112082825309),(1214,32989040255012),(1215,1080994217462300832),(1216,314473646348514927917832454188),(1217,572010484829143110),(1218,3691421734),(1219,1040457421293019176),(1220,463926291520200745),(1222,77077544414123640489361580),(1223,454892702644117542),(1224,8523710556),(1230,9408924972660719100111),(1232,4685936914966969270316),(1233,4685909891719534927897),(1234,67077793128493),(1236,454914145604223049),(1239,1080989268317151304),(1240,3579060193706555678737),(1241,328801260268757017),(1242,123314566121771383975936044),(1244,8187912261),(1245,8892267487368991350926),(1247,4169401049959085973529),(1248,572019281995890765),(1249,508960089106333764),(1250,3800358077694784905233),(1251,77380144799408472895103136),(1253,6174695484),(1257,972894625084514364),(1261,328793011515498503),(1263,118761551708253),(1264,15053007084392475664460),(1265,8560320698775009263749),(1266,67076719624269),(1268,3726571094802340061209),(1270,454914143926263849),(1271,378322711275036678),(1272,3099300731502251409431),(1273,3726571094801937383449),(1275,936832844864536709),(1276,999917329071923353),(1277,67077793030189),(1278,4649007398023202455628),(1279,15301746797),(1281,118761685950660),(1285,572009935006244924),(1286,495452589698629654),(1287,4685981958111276490793),(1290,990895283725664401),(1291,77077544414117043620905126),(1292,8523409190731657134287),(1294,972895730301067411),(1295,56628540252201),(1296,59380540940324),(1297,633902378396466153429483135184),(1303,77380661380305078804144288),(1306,67077793423420),(1307,9076870067985173766183),(1308,62129185521700),(1309,118761551593565),(1310,508946894630887441),(1311,463926292795432998),(1314,463918595878494230),(1316,633902378027459203914215727257),(1319,571990141984759834),(1321,508966136420106257),(1324,117659959222405),(1325,4685981960860659458085),(1326,1080943079768596521),(1327,62127776047145),(1331,8855473062466562695209),(1332,62126769250321),(1335,31133160660864922755940356),(1338,436899747228942415),(1339,508960090381541455),(1342,118211795779737),(1343,9408924968811891458255),(1344,117112149426308),(1345,508929300297359377),(1346,454896551270432809),(1347,66498778815166203975770182),(1348,508962287257034793),(1351,4169401060404647960601),(1352,59380406648868),(1354,508960089106317320),(1356,31131979875570177766735876),(1357,1787959290313760772),(1358,4685981958111746252841),(1359,1837530776884428881),(1361,3173083187703512612868),(1362,132506252427473),(1367,30239925477401),(1368,27808430148951558582378502),(1371,15089819488502061203481),(1373,5838921747),(1374,3691192339),(1375,495452589698260999),(1377,53332421550148),(1378,572010485097603104),(1379,34156176055558711644823556),(1380,106115690905654),(1382,463918595274366998),(1386,14966317178),(1387,463924644199129120),(1391,572017632728244265),(1392,15089684372816524361732),(1393,1085494517682479270),(1394,8560320698774203703348),(1395,454896551404675113),(1396,1085498917339742412),(1398,12953329680),(1399,105560699969577),(1400,2140070039669958844441),(1402,328785314934104086),(1404,572019282331623504),(1405,62129185767492),(1407,69826572492860),(1409,2361457992901419450412),(1410,3984911086274843361324),(1411,68916889244808477935108256),(1413,33853243727977340482420752),(1415,14905216937577322717223),(1417,30239120171033),(1418,69822679752751),(1419,53330676416537),(1421,33852284393686771224117264),(1422,59380406231045),(1424,1040453574143418569),(1426,3959873574),(1428,378330957209452548),(1432,56629546901545),(1435,29017540436006924584230928),(1437,117661972742198),(1438,100061396803607),(1439,59380540940356),(1440,77078245412924138787963070),(1441,55531578957860),(1442,6778691661),(1443,688378080897443154994013593618),(1444,6174548027),(1445,8302034751048126169233),(1446,8523595835),(1447,59380406452284),(1448,418874352394715142),(1449,1085497268072390820),(1450,9408924972110560370878),(1451,1071983720276877513),(1454,120960709206212),(1455,360328107062009881),(1456,1040449725718405270),(1457,572024229395554336),(1461,436900846203306001),(1464,463893304023654407),(1466,47832447107097),(1469,972895723387936791),(1470,572010484828921881),(1472,454903699236659205),(1473,69827176439887),(1474,45633423810585),(1475,3800358072196287201305),(1479,999917878961684551),(1481,8412688192243150422148),(1483,609133602681357536392912240786),(1484,1824027674583752780),(1485,1783495277937418316),(1486,62129185620016),(1487,631424986976031819071848169606),(1488,53331481591825),(1493,7248552027),(1497,463901001410486308),(1499,10133889062),(1500,21103786568223535939442643953273323524),(1501,8191327264457543311495),(1502,8523395679932774531204),(1504,3099287214106366590982),(1506,1085494519158644788),(1507,9445746396066402181280),(1508,463926291318824992),(1509,55531914502217),(1514,2089231806845254059076751080964100),(1515,56631426162767),(1524,33853944789819433645621292),(1525,391835709717291015),(1527,9445746393866841956512),(1531,508962287794004021),(1533,1148550411634352305),(1535,508960090515742793),(1537,8191327264458147291289),(1538,508960090515644448),(1542,508962287793905705),(1545,12684615772),(1547,1013427027905290373),(1548,508960090515800137),(1549,8523368657784918974599),(1550,572019281391935567),(1551,1842020078028251140),(1552,232759931426677612220204130308),(1555,123709823836373),(1557,53332421566496),(1558,50581897322528),(1559,391858250309730311),(1561,1819516376227160096),(1565,463901001746030614),(1566,9408884439714383716527),(1568,9445881521099398504670),(1569,9445881510652964102334),(1574,574468863618817452035002777672),(1575,9076770979996205965462),(1577,53330676359185),(1578,1031448024223228109),(1581,436889297707253777),(1582,8523620439),(1583,8560329651539981819929),(1589,16108069005),(1590,8523751527),(1591,1031448024491663561),(1605,1040449724912705683),(1607,8892253978219376681096),(1611,70126220906302428560302216),(1616,29140413947945),(1618,7969714099905612628113),(1619,53332421566486),(1620,139653010940109),(1621,30829748465705265861550086),(1628,67625804152854),(1632,34155954870293305093595161),(1637,12953509940),(1638,51682885427225),(1639,302086084451810955135031590918),(1641,14832804046),(1642,67076383744045),(1643,549493036447866899),(1646,50581092057133),(1650,62129185718308),(1652,125908511531209),(1653,72846304000439192561197189),(1656,1085497268072390852),(1659,8855482116403384426692),(1660,314470926228392185669124931588),(1661,3209994707843976339481),(1664,508967235126427693),(1666,123709555384530),(1669,123314603001751481291939888),(1670,47833453633555),(1671,463918595274121235),(1672,33539064520742),(1673,2069028632356399463574783756935207),(1674,554003234219024457),(1675,97926681115946059326627910),(1677,247722171512832004),(1678,51682885181459),(1680,1085491219550249153),(1681,38085258954455229361668140),(1684,8117526774615044055237),(1685,990909030104375495),(1687,508966136890007593),(1688,14698610901),(1689,47832447107091),(1690,67075914219597),(1691,13503584176538181550119),(1693,1004423677880828044),(1696,58033752512737373753475097),(1697,139652204838999),(1698,139652339761278),(1700,9445818456959444689056),(1701,53332421533776),(1703,67076383842349),(1707,8191327264454791602311),(1708,69826370789398),(1710,38386900045993434027507756),(1711,123709689569425),(1712,124809335447748),(1713,53332622811168),(1714,53332421566544),(1715,88859811120687052333850660),(1716,1144037465621504206),(1718,4169378522063398158340),(1719,1736791),(1722,508967237542551600),(1723,436896997912944708),(1724,9445818439365111021713),(1729,3542193746401240399948),(1730,61026586763311),(1731,572024230469533775),(1734,234200376306352132),(1736,13503521126143398363185),(1738,35737282355232),(1740,990909029500002437),(1741,47832447229977),(1742,963883583378350217),(1744,59379802349605),(1745,454892702644117512),(1746,9076870068535266394247),(1747,30830929165428868883472390),(1748,3800484190580187258921),(1749,463901001410486280),(1750,1040457422299799716),(1751,62127776047141),(1752,508929300431577105),(1753,30226466282644251840389124),(1755,38387564173822132165812249),(1758,463918594066161671),(1764,47833453879321),(1765,572013783363805225),(1771,31131795439656287464644612),(1774,25993934493259411985842180),(1775,123709555384467),(1776,1148550411231912081),(1778,7248502869),(1779,56628540153878),(1780,328789163828871193),(1781,1031444175731146949),(1782,311994743623349224523654709292),(1785,2398315446753523138568),(1787,8523710524),(1790,4169428067157797052452),(1792,4685981954812607651913),(1794,255033179546553315131432206361),(1795,53332622925904),(1796,97927160843884165750923334),(1797,3959857188),(1798,14647174208971610841094),(1799,277317913642401565425711497232),(1800,572024229798355023),(1803,6107603012),(1804,55531444805705),(1807,436891499951816712),(1810,67077457748045),(1811,360328106927792153),(1814,62126769537065),(1815,360328106927726617),(1816,7248535643),(1819,7248240693),(1823,7583834157),(1824,62129789599789),(1825,53330676457497),(1826,572024230469304367),(1828,30829748429675369062522886),(1829,572009935274688588),(1832,15053052131384536809549),(1834,508960088569225241),(1837,100061397032985),(1838,240189082819664412155060797484),(1839,123314012683421475182051360),(1840,1787976884513071108),(1842,56630687752199),(1847,549501282114150408),(1849,319784162456428548),(1850,12952436760),(1851,69825095983126),(1853,4649065948117497135180),(1854,69824290562056),(1855,37936372719621),(1856,4990062091780815136696132941717512),(1857,1148541615004565708),(1860,123616465476733266517180420),(1861,52232909922372),(1864,69824827506767),(1865,105565935550637),(1866,9445881521099398504638),(1867,131945757810729),(1869,77380144857964064479494320),(1871,454917443333464069),(1873,495452590168531017),(1874,2271877491727505767392287643779116),(1875,123616428434603792144596998),(1876,7248289851),(1877,3800421132487614603289),(1878,12953329760),(1879,12953264180),(1880,12550701108),(1881,572019281995685910),(1882,3221561349),(1884,123705863905296),(1885,9408924972109151125670),(1886,508963389520404559),(1888,62126769381408),(1890,123709488275657),(1893,490921499461754888),(1895,117112150016204),(1897,1148550411634647238),(1898,463918594066292761),(1899,2028481149447986733830678185058374),(1900,463918595274367001),(1902,224853684854790),(1907,3800421132488487018521),(1908,1463717709329129476),(1909,243207575561093124),(1912,30240126918697),(1917,1967626491485306554723745220673542),(1922,436884902009708561),(1924,218256615088134),(1927,56630687965263),(1929,13429734139950069620777),(1931,79169199546393),(1935,9076811512392852299977),(1936,216195324518277127),(1937,255033179288258360753170481156),(1940,69826572460111),(1942,4169324478868675223593),(1943,17593863946245),(1944,1783476034336047136),(1945,18611443501404090506708285361907638296),(1946,110511187370000),(1947,1148550411634647175),(1949,1837521980522872908),(1950,118209782169747),(1953,572013783632502857),(1960,51133398310982),(1961,4021822604766240997454),(1962,508967237810921513),(1964,495452588758982663),(1967,222656809082886),(1970,123709353918617),(1973,15905841244),(1974,15101255893),(1976,69826572492892),(1977,62129185398829),(1978,59379735519302),(1979,4169401060405856100425),(1983,216057591832582),(1984,3210111801432408637444),(1987,53331481927712),(1988,1787969185918369801),(1992,62126769479721),(1996,4990005140187314409279372042436633),(1998,9445818456958974992544),(2005,125909182619849),(2006,8302034749398523125920),(2008,9076811514592278274198),(2011,53332018831392),(2013,569519521424225367047592394886),(2017,77077913371533560258347208),(2019,8523395679382884892825),(2024,110511187443849),(2027,98531217821736868141146180),(2032,8523395679932775022742),(2033,1013431426824708302),(2034,72846082639509208333557920),(2045,116561655931021),(2046,8523571287)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de206dc00d11f1 0x209a06ec315063a 0xd540f840e3875a 0x3f8c06540fd8376) (w 0x2dc438a40cb8ac6 0x17e2d3805e820f 0x169c0e884210bd5 0x1560b480548217)) (q (w 0x1ac44818f530d9d 0x4762a0887c821f 0x17ac34d8d291ac1 0x1a9c32281d11d76) (w 0xd2c50a412383aa 0x398468d41278662 0x52e37e824c825f 0xdac4af8ddf07b5))) (q (q (w 0x3d9427a817b07fa 0x2be43d38e0882af 0x27042a68b9b018e 0x1c3a0adc95508c6) (w 0x1b3465c80ff022a 0x15d44ad8779105e 0x20520afc54b035a 0x3474537419f8676)) (q (w 0x2a420d1c5330aea 0x26c46941a99b42 0x8f42ee41ab915e 0x7dc32582208377) (w 0x7362b98ed68383 0x1c6a0e7c0b110b1 0x73c42941db8076 0x1de472481f8839f)))) (q (q (q (w 0x14ac6c387ba83c3 0x3dc4308877d0a66 0x20aa0f5c6b1062a 0x2df445d41cf839e) (w 0x53c54d874a83ef 0x2d3417e854d11fe 0x3e44be80190d72 0xc245cc41f98536)) (q (w 0x12cc0ad885883f7 0x56c2ce885082b7 0x1b146ba415b9db2 0x56c42d42019b0a) (w 0x2f5410d8a5a82b7 0xa6c4be801901f2 0x8ec78487788407 0x18c42ae8f590536))) (q (q (w 0x82c1098d008417 0x18c411d855d0406 0xa6c0ad88cb119a 0x194165415b839e) (w 0x39047ac855d0ef2 0x118c0e586310402 0x56c420883b1086 0x342a032c29b039e)) (q (w 0x387c54a816904ea 0x3ca43dd80f91f12 0x1dfc389878112a6 0x19ba0adc7790efa) (w 0x2a8c2d98c5b04ea 0x1ec43c184631fae 0xaf400c84170e1a 0x352c25141cf81f2))))) (q (q (q (q (w 0x66c3ae85a50d16 0x9d46a5878a8337 0x16cc2d8866f0d16 0xf4401c8c5b06ba) (w 0x66c0e7805d152a 0x40c15e801901f2 0x118c0ad86b9053a 0x18dc2a986da8033)) (q (w 0x381c29984ca8073 0xe400c85511c02 0x66231815b0d72 0x118c00c86b11c89) (w 0x56e34189fa8033 0x118c00c8daf057a 0x254c73789388033 0x1ac418a80dd1f12))) (q (q (w 0x642cc86390c6e 0x216449380f908c6 0x10247eb401980ca 0x30cc43585530f6e) (w 0x118c5478db7180a 0x216c00c885902d6 0x642e5885a8033 0x301200cc82b10a6)) (q (w 0x213a032c4631f32 0x3fc6d9402d805a 0x306429581318262 0x1ac40378e6f152a) (w 0x4c20cdc9bf0a8e 0x39bc2a3819b0a9a 0x2a544df86b10122 0x216442d801900de)))) (q (q (q (w 0x76c0f7401990a6 0x1df415d87ab0e2a 0x20aa048c95b0da2 0x2c442440198032) (w 0x4c601e88508163 0x64098801102c1 0x256a008c8590162 0x3cb457840b19476)) (q (w 0x7d4443419b88c6 0x7d4428419b8336 0xd64058819b058a 0xac25986d7152a) (w 0x1bc00c803d09fe 0x1ed2008c0110786 0x3e1c5f586c301f2 0x64475340b181fe))) (q (q (w 0xf4461083f7072e 0x15d42bc85330a56 0x66e058806f123a 0x32e2008c01110b1) (w 0x1d641fd8071027a 0x118c66083d10a96 0xf44288859072a 0x4642980110032)) (q (w 0x661c7845316bd 0xb2a008c0111055 0xa6c0e582970232 0x4f62958f7680e3) (w 0x1084085885f0b89 0x21420e5c6ab0b4e 0x4406881cf9eda 0x7d67b6884e83b7)))))) (q (q (q (q (q (w 0x176a100c29b155d 0x2620e4c5d90392 0x48442d409981b6 0xf3a06dc1db0786) (w 0x4866d987bf1022 0xf42101c0031cde 0x245c6c1838f08a6 0x185c117420b8006)) (q (w 0x80c09086b508b6 0x48600c806f0006 0x14dc1058f890fb1 0x28d41ae87350d66) (w 0xc640018bf70c22 0x6a47ba8d828407 0x168c3088ebd1796 0x1c6a105c3950006))) (q (q (w 0xd640e542199dd2 0x207444d8467147a 0x263414181a08397 0x36740068049094e) (w 0x261c1b38c3d0c9e 0x169c37a84210216 0x4ca006c1d10d46 0x29a440d40499b36)) (q (w 0x29a444e41a19102 0x984529421b904a 0x18447b987151c6e 0x8e40e81cb0046) (w 0x86c0118a691029 0x8e0248d9b0342 0x34425820310a9 0x1240118e5b10ae)))) (q (q (q (w 0x15c41e180ff01f2 0x36c01584c90022 0x368c467400d83b6 0x1bc4128a6709f6) (w 0x8c13888148047 0x262011c00d0786 0x14fc04cc0a90156 0xcd46af85a91886)) (q (w 0x61c42b82f30762 0x341e186fd0046 0x8e00880db0056 0x134c3458c1f0f85) (w 0x484359849f0bc2 0x37a46d182bb0572 0x2bbc07c80ff00de 0x36c36b800d0046))) (q (q (w 0x24ac6c1400d83b6 0x32e42f089cb0c66 0xc4778a45141a 0x4ec10c4023872a) (w 0x24ac18a81728057 0x1a2424f86330c6a 0x29145068cb90046 0xaa011c3950006)) (q (w 0x15c401180ff0416 0x76c00883950006 0x249a006c859001a 0x3c4a008c8e112ee) (w 0x33ec76e895b0ffa 0x6e466740238172 0x37a40f882bb0572 0x1bc47083e10aae))))) (q (q (q (q (w 0x1fea054c6b101f2 0x38dc789840d0fb6 0x3fc03780910022 0x24605486b101f2) (w 0x245c7058d5d11cd 0x12540488193006e 0x3e407f806f0152 0x256c66e89a0806f)) (q (w 0x3fc7448d830d12 0xe6c7a1830907ee 0x20aa048cd0f072a 0x39dc2df400d801a) (w 0x64436c84a10232 0xa6c6fb897d0c2e 0xaec46e40a98d62 0x2ac54480a88157))) (q (q (w 0x14442840a9886e 0x221c01e88908157 0x235c01e88c08173 0x466344865481b7) (w 0x1a644f981b50e15 0x249a090c5490d2a 0x4ee3588b630c7e 0x4ec4ed8f7f1001)) (q (w 0x214c10086b105ee 0x16ba0d0c00d0cbe 0x187c6fb41b98f2a 0x68442441cb863a) (w 0x214c10a81608343 0x382c00841a18342 0x1bc24a819313d2 0xf843e981f083b7)))) (q (q (q (w 0xdbc01f42018d62 0x80424a801112b6 0x183c5a9403f80de 0x231c7058e370316) (w 0x80424a81db0022 0x197c01f88c900de 0x6860d0800d007f 0x1bfc0edcead1f39)) (q (w 0x1e406885711096 0x686428800d0342 0xda100c1611cb6 0x80401f85710006) (w 0x1e4006865f0342 0x228401e8896806f 0x68601b80aa807f 0x80645e803d1199))) (q (q (w 0x684024c0491095 0xdc42d417d82fa 0x3a6c14283388407 0x42c2f5899d0d2a) (w 0x15b46cd884903a2 0x80c35186450df2 0x340be88570896 0x64c2fe410b8342)) (q (w 0x212c48d885482fb 0x66c0b4895b02fa 0x216c429806f0162 0x8c26483c310ae) (w 0x42c32f80370342 0x48474a417d801a 0x246c5648b5510aa 0x191437c88491096))))))) (q (q (q (q (q (q (w 0x8c0be885710b6 0xdc006865f0786 0x4860d0810b0992 0x37ca058c16b0161) (w 0x464542417d803e 0x77c7e141198326 0x216c00388550a82 0x214c0be811902ca)) (q (w 0x3fc07c88570162 0x1bc09083190046 0xdc0d084c90216 0x8e006865f0786) (w 0x381201bc31503f1 0x170414d823b0536 0xe640fd40b1806e 0x42e3be871511c2))) (q (q (w 0x11647c389b91c5d 0x14ac0dc80f68233 0xa747058e3712b6 0x1efc6d981c68243) (w 0x72c66a852b018e 0x3e407f81031c22 0x48408586b10232 0x3fc0818e110822)) (q (w 0x8c358811901f2 0x31e429800d0cbe 0x2d3420685111c95 0xc5471b895b149e) (w 0x170407f80f917aa 0x42e2b8829b0476 0x40c0ed82e11109 0x15c442886ff0216)))) (q (q (q (w 0x212c011800d018e 0xfa438d40c78156 0x1eac38a8f890732 0xe6438d410b8ef2) (w 0x5f63d587150233 0x1ae417e8511029d 0x1d243ba829d169a 0x53e1a182770f06)) (q (w 0x10443e4810b0ef9 0x42c0b3814e8217 0x3fc18c81030822 0x309c427410b81f2) (w 0x42c3bd8851008a 0xc6448185270206 0x3432f8023018e 0x18ec77d40c78156))) (q (q (w 0x15442db8ea311de 0xc0488f431a1e 0x10c40dd88028217 0x29145068685093e) (w 0x53e687839511de 0x4540158f7f0e01 0x42c07f8d9b029e 0x31c00183950cbe)) (q (w 0x1a2a063c023001a 0x27cc0be410b8f7a 0x40c0378a990efa 0x46208ac0f901fe) (w 0x1fd43fd87090f56 0xc544ad8a851e26 0x40c32f8115053a 0x1bc07e80f901fe))))) (q (q (q (q (w 0x1a0c3e3871a822b 0x84c76e82bd0f5a 0x37a45b881ef1442 0x40c08a818d1d96) (w 0x34055806f01fe 0x24208ac0c70046 0x100c23980030aa2 0xe545af8f0f1dce)) (q (w 0x3fc06a802a8123 0x3c3c2018091029e 0xe54773800316be 0x197c01180c7022a) (w 0x1642006c82b001a 0x119435883d306ba 0x382c4f882ca8047 0xfac4f740918536))) (q (q (w 0xc6447f897d0886 0x3562d18196818f 0x73208ac2af124d 0x23bc52289cb0f2e) (w 0x260a08cc003072a 0x8a0a7c6b10a1e 0x200409d816f00da 0x3bc43ba877d0eaa)) (q (w 0x263a011c1931c16 0x4ee35883e10fa6 0x11d462181c106ad 0x59e37c8fc30bea) (w 0x3dc03680fd1271 0x268207bc3090d42 0x317407b81931c16 0xc7a1839b0612)))) (q (q (q (w 0x3dd44f040f7872a 0xe540018be91a2e 0x5120b7c77f0f5a 0x3c4c05a87fb1e1e) (w 0x256c71b87971ea2 0x1a820a2c3950006 0x35424a814f00da 0x3d0c1cd830901ee)) (q (w 0xd0a036c3950006 0x190468a40d584b2 0xfc43cb880b0da2 0xe540a2816f0efe) (w 0xd946eb406d80da 0x1b44c48a3f150a 0x3de54f866e80db 0x22fa0a2c68711f5))) (q (q (w 0x2daa0a7c8d3007a 0x5be18889391732 0x254c1af86591321 0x7820bec92711c2) (w 0xbdc01b85c10886 0x1bda01bc0ff0d62 0x21242748b610c52 0x34426885710a2)) (q (w 0x31740818037109e 0x229401e88ae806f 0xde01b80aa831b 0xda099c1331095) (w 0x1c45d40378092 0x48e0918858832f 0x2aa01bce43006d 0x18740d440b18162)))))) (q (q (q (q (q (w 0x1dfc1dd895307ee 0x222c2d185230392 0x4820cdc6b11c22 0x72c0cd895b0a66) (w 0x216404d81611116 0x384405880f918da 0x3401b884d0d62 0x390c05580d10966)) (q (w 0x4862998f3a8163 0x1acc2898d1d0299 0x3da0a6c54b093e 0x9d4090814d105e) (w 0x1df4389874f0f02 0x1a144a740f78efe 0x3b747448141073a 0x3e407f887b183e))) (q (q (w 0x15d40d184d6829b 0x39445374161994e 0x3fc55f8a0d1dba 0x53409c8ca701f2) (w 0x20bc18e86d48337 0x256c0cd863501ee 0x5a409c8ca702c2 0x2c40d880ff029a)) (q (w 0x3c3c2bf40f7806e 0x26c42a414d8a9e 0x2f5c53a41a1909a 0x3b7460f80548347) (w 0x48472f405581fe 0x50202acba100aa 0x3a2460f8685129e 0x14ac0908a6f1dba)))) (q (q (q (w 0x53407c80ff0a66 0x2c2c2f681a08363 0x6c42be85810a96 0x31740cb814d00aa) (w 0x29ba02ac8590006 0x6846f681a90c3a 0x256c07c80ff10b2 0x6c62548cd4829b)) (q (w 0x6842d181a30299 0x4e465381610362 0x31740cb80ff00aa 0x3407b88590006) (w 0xde72180370162 0x214c02ac0b710a1 0x40c01b800d109a 0x224c02788828163))) (q (q (w 0x536027884881ef 0x2212024c0490161 0x2252058c8871d8a 0x2c402788971d8a) (w 0x52e0c0814a8163 0x2fda0d0c04f1122 0x31bc263885506b2 0xc0cb84f30a82)) (q (w 0x68e3b58853109a 0x6c62a08c6f10a9 0x150442b812310b5 0x65c4268d9b1092) (w 0x68c03c88530006 0x48e00680370092 0x43c2d1814508f9 0x131c1ac831910aa))))) (q (q (q (q (w 0x51629384f318de 0xc641cd8ffd021d 0x29fc741410f8006 0x13cc2a0885b023a) (w 0x213408ec85904fe 0x43c4298003032e 0x12401b81a30246 0x1544264049801a)) (q (w 0x1260818049001a 0x214a02acec510a1 0x216a01bc0370092 0x1544264049800e) (w 0x4202ac0d1001a 0x72c705877d020e 0x40e45f81930276 0x382c3be861d0b21))) (q (q (w 0x21540c9813b07ea 0x2152083c4e90d62 0x40c42981070396 0x3e407f88590136) (w 0x2a2448081ea8207 0x142a087c6b113f6 0x38dc293818b0c1e 0x5f4091c95b1c16)) (q (w 0x22f408788bf06f2 0x214a087c6b113f6 0x27ec0878ce9020e 0xdc06886b10206) (w 0x156006884d00aa 0x447fe861d1341 0x4ec0e583f51c16 0x13c44d40118326)))) (q (q (q (w 0x13e42c809b1116 0x240c03c839b0289 0x15c4008804f0632 0x20ba008c4f30006) (w 0x3ff4211899103d2 0x31bc09183ff0a4e 0x9fc42a83790fee 0x13cc3588011099e)) (q (w 0x307474840119b36 0x446b7404f8aae 0x3401b8055109a 0x2ac008c0550c36) (w 0x3fc204836c80ab 0x184451c80dd0352 0x1e654481931202 0x212a068c15b1941))) (q (q (w 0xc0cb8d9b0342 0xc0cb84f30dda 0x215404d88588207 0x40e00181970206) (w 0x252c4f6840d008d 0x154081884c820f 0x40e00680370022 0xdc27984cf0361)) (q (w 0x4402a8003032e 0x40e006884d0206 0x231a083c319020d 0x7a019c3190066) (w 0x26c465868f02d6 0x3419f81070066 0x12cc0818055006e 0x27b45a18046803f)))))))) (q (q (q (q (q (q (q (w 0x7c42540338326 0x2fac3878264803f 0x1a40b480ff03e6 0x2b246bc8853102a) (w 0xc3c6cd801f0df6 0x3e4705885b0066 0x15400880370326 0x3442c84b30206)) (q (w 0x7e42c809b10aa 0x2132019c0071a85 0x154019800d003e 0x15d447e401f8022) (w 0x11e15e87470272 0x66c0b086630da9 0x6b402381910272 0x11c0c880d11e46))) (q (q (w 0x4fc0918857035a 0x62c6d6837901f2 0x214c42a81ad008e 0x7c00684b300f2) (w 0x15400881030066 0x153c0af4011806e 0x2a64655803b09ae 0x4fc0f981ef04ba)) (q (w 0x3fc07c82bb0272 0x3446cd8315035a 0x40c00f88530022 0x34426803700aa) (w 0x12b478f400d9056 0x13b43548787087a 0x30ec5bd86d28023 0x24c4006401f941e)))) (q (q (q (w 0xde5118c408067 0x11e42482e50019 0xde23a8567006d 0xd4a02ac2ff0019) (w 0x216a01bc6f9006e 0x4dc02d40698d46 0x11e02384b3001a 0x3409b89ef0579)) (q (w 0x13ac2528fe080b7 0x11e023884a80f3 0x186232806107a5 0x11e0068931008d) (w 0x3460038c5d1a85 0xbc38d80cf0211 0x3d2067c0e50002 0x31c4244047808e))) (q (q (w 0x1324425800d026e 0x341728033008e 0xf9c21d8d688067 0xeb4590837b1b32) (w 0xcc6298814808f 0x3e60f18032818f 0x3fe27584f10059 0x1d5a081cf051029)) (q (w 0x129462789f9007a 0x3e4356800d0256 0xcc20583488213 0x245430081b51d2e) (w 0xa2c22483ed0716 0x32a40b2851b0876 0x2045dd890f075e 0x1ab401e80330012))))) (q (q (q (q (w 0x5ba040c00d0256 0x20547828d63062e 0x1cda087c0331b2a 0x59408780bd817a) (w 0x3cf4007808d0292 0x15bc5a685030a3e 0xf46018c4f0a92 0x204006812b0d5a)) (q (w 0x31a040c0f90212 0x12b47e88149017a 0x3e4006812b0102 0x214c084802d1096) (w 0x3fc006402d80a2 0x213a016c853005a 0xc6426485711416 0x212c028802d1eda))) (q (q (w 0x206046882c805b 0x2364248a1f0065 0x7e318801f0065 0xe2a046c08d10ad) (w 0x32a4223828b16ae 0x4a43d08bbd0a36 0xeb435484f10012 0x3c02385388013)) (q (w 0x13c400480811916 0x234424800d007a 0x3401680d7008f 0x13c400f88568103) (w 0x2124006808110b2 0x3a00fc4c90156 0x322c27887f119d6 0x206290846f001a)))) (q (q (q (w 0xcb41ac8c0d10a9 0x13c404088590ee2 0x11bc0068033007a 0x7e023801f0a42) (w 0x34023c2e30059 0x1d5c03c401f803e 0x13ac25286a9189e 0x215426780228103)) (q (w 0x2134040895d0e32 0xcfc01e8033026e 0x13ac2e7801f005a 0x13240558571001a) (w 0x7e0198375011a 0x21547f284cf10b1 0x214c7d880cb07fe 0xcc6278079121a))) (q (q (w 0x13ac04686a9005a 0x8e00f84a5001a 0x133c5e386ff10b1 0x1c6460b885507fe) (w 0x214c00781851432 0xcc0168023024a 0x13ac04684a51836 0xd44427801f001a)) (q (w 0x7e00680471092 0xa7c1b28c2f0e5d 0x64c54287e70d12 0x8e019800d026e) (w 0xb600681370121 0xa6c47f844300b5 0x16e00f8850808f 0x2154046c8690019)))))) (q (q (q (q (q (w 0x215c351879e8123 0x168405ec85b109a 0x261400d81b50b72 0x23c406e82cb1cc2) (w 0x2440c98a1f15ce 0x16c62e80330536 0x18458d409190b2 0xb2c730801b1d6a)) (q (w 0xdd414d831501ba 0xa6c47880470066 0xcfc02d80910066 0x5e442a40478966) (w 0x11c0388061909a 0x16c00681370066 0x2aec5a840918966 0x2440c98a3919ca))) (q (q (w 0x3409b804700e2 0x16c019829b0236 0x348442640478966 0x117458d407190b2) (w 0x19c75a8e7d07a6 0x1a2c14b849f0036 0x1de43bf87c119ae 0x1ac4778829b005a)) (q (w 0x4dc0198375022a 0xc1c0b9402d801a 0xfd47058ffd0c3a 0x12cc038802d0326) (w 0x13d41ba829b067e 0x3bc4006804710a6 0x2a2016c05b0066 0x12cc09b8061022a)))) (q (q (q (w 0x13d401984cf06ea 0x11c016800d10a6 0x28bc524402d80b6 0x13d40c286ff10b6) (w 0x11c4298859001a 0x67a038c0f9005a 0xcc42a84fb0a82 0x216c37e800d09ea)) (q (w 0x133c016800d00c2 0x214c27a803300e2 0x212400680f9008e 0xb46b7805a805b) (w 0xdec4b88656805b 0x13dc049814912be 0x1c66988dea808f 0x40a048c54102ad))) (q (q (w 0x24e01988530632 0x98c75a80cf1dd5 0xe5408c80d500da 0xc64001802d058a) (w 0xcc02d800d026e 0x11144dd892c8153 0x3b4c23c81d70882 0x215c3228fc312c2)) (q (w 0x5e40bb801f10b6 0x2340548859001a 0xb44298c5d0b56 0x22a200fc09300b6) (w 0xb40198107008e 0x340bb805b0006 0x11c0118854808f 0x16c18c8003003e))))) (q (q (q (q (w 0x7e0198f910126 0x207c03683b71049 0xd0c136825914ba 0x123c28e8043041e) (w 0x257c00780910d22 0x34c41c28deb0982 0x5ec7b285411bbe 0x16c019833f005a)) (q (w 0x5e400f84f50632 0x15841ff4023801a 0x10e37c8a2f138e 0x13d4376802310a9) (w 0x3e4400f8033001a 0x154016400d8066 0x16c001884f001a 0x306c1d9864c801b))) (q (q (w 0xf14386401f8d52 0x47c799873d04c6 0xb3c1cc82a101da 0x6fc598863d0592) (w 0xaaa011cadf0c76 0x37ac106802d801a 0x2f14159821d0be2 0xce00686a90b4e)) (q (w 0x1a8c37a8a8100d5 0x33e2023c00d1e6e 0x18dc17c803b1772 0x39dc6e48abd059e) (w 0x3ad408b8d590686 0x33dc1f2403b84de 0x169c1bc84f30bee 0x6c0154055801a)))) (q (q (q (w 0x1bc77383950282 0x16e00682e68057 0x150419981270b51 0x1b6006871e80d7) (w 0x3ca046cce91099 0x341754091801a 0x2a60068e748127 0x1fdc279846f07c9)) (q (w 0x31e0068379086a 0xc3c39b8d570559 0x23844818c530a92 0x3425284eb13be) (w 0x19cc03c8fba8197 0x1cdc0148d5712ba 0x32c2a4862f0c1e 0x2384493899118a6))) (q (q (w 0x13ac4ef87e302f2 0xd7c46a4029894a 0x153418981a710c2 0x249c4c889030a92) (w 0x13ac4ef87e311c2 0x2444288029094a 0x212c36b85710e0a 0x21847b688c88053)) (q (w 0x37aa03cc8e10a92 0x306c00780f1003e 0x1f8c53e84eb094a 0x1b9a03cc4eb00f2) (w 0x23842a4817b0a82 0x13d442e8c5507fe 0x24436b8079117a 0xa6424140298052))))))) (q (q (q (q (q (q (w 0xa1c0db82c903da 0xc0c187831300a6 0x1ac44938dcb0146 0x108c32f8079801a) (w 0x13d462a885d07fe 0xc4c417866e8197 0x9bc1a3834301a6 0x1e42a485550c72)) (q (w 0x32c38188e1124e 0x21741ff84230dae 0x317442984f518aa 0x20ac04880291096) (w 0x1fc2e440298152 0x34402842100be 0x4c5928ac680ff 0x6fc6fe80771b56))) (q (q (w 0x48203bc00d04de 0x183c36786cd126a 0x1abc2c582330cee 0x108c21c8b9f03ba) (w 0x3cdc1ab86a30c8a 0x2f147e18ed312c2 0x215c42d800d0bea 0x13240bc82c50ce2)) (q (w 0x170c16140cb8156 0x1b3c366830f12f6 0x1abc2c586770c1e 0x10e45cf83ab0d26) (w 0x1a8c322838d0882 0x3f0c7698f3706ae 0x19c444e8bc50bea 0x3abc16280cb1142)))) (q (q (q (w 0x3405584c902f2 0x1efc033812e8197 0x2a1a067cd77152a 0x153c53b838f0a4e) (w 0x185c0678e7f1b66 0x118c09e8a5f1a5e 0x12cc2d5885904de 0x24c05588690196)) (q (w 0x3424840cb8052 0x216a065c0cb01ab 0x13d44e28eb90086 0x59c42b40d788ea) (w 0x13240bc80d710b6 0x217427a8c5507fe 0x59c338889c81af 0x5e475780d71142))) (q (q (w 0x2d2a06bc00d0992 0x54206ec8151abe 0x25440b8810d036e 0x9bc71f8e2d068e) (w 0x372076c8531d72 0x216c2b3885909f6 0x217427a8c5507fe 0x32c429886901ae)) (q (w 0xa601480930156 0x32e4a88a37059d 0x35e00681af13c5 0x1aa014c0291055) (w 0x3437e8187064e 0xb3c58782ca80d7 0x5ac181805681bb 0x22b2078c6b1162e))))) (q (q (q (q (w 0x364079c8c319d2 0x3fe02d889281f3 0x40e67488a7052a 0x40c45284351899) (w 0x3e440285ab18da 0x212a07cc0ab001a 0x34173802901e2 0x3c642986b11c22)) (q (w 0xa54081c2e71139 0x3407880290066 0xa5402d889e820f 0x41e0788029020e) (w 0x41c46480331195 0xb9c44b403381e2 0x3c401988bd052a 0x2c5a019c00d0052))) (q (q (w 0x5ac1818b8300ae 0xcc05540578d62 0x3c600681028067 0xa54081c05b1095) (w 0xa4019885318da 0x14ac0578b5c820f 0x2a3c6028f870a4e 0x108c03840af82d6)) (q (w 0x14ac27f84c713fa 0x2bc6028f870a4e 0x16c01f816b151e 0xf0c01981070402) (w 0xce014813701f2 0x1efa01fc0d910b1 0x504797805d00b2 0x329c0b58f8712e6)))) (q (q (q (w 0x2b3444e405d822e 0x45c450889f008e 0xfc02d861b00ba 0x232202ec0290066) (w 0x26c45380470fbe 0x186c02e88cd1196 0x21ea023c0330052 0x40c0b580a10a0e)) (q (w 0x214c02380290066 0x11e7b688a48067 0xca02ec2990585 0x175c4554071839e) (w 0x1b7462f8951059e 0x22b2057c1170d62 0x211207cc0d9018e 0xc0c16782a1072e))) (q (q (w 0x3b6436e82cb12a2 0x215a083c1170d62 0x1f7c1fc885b006e 0x4262b880f9020e) (w 0xfe476c8c5f1139 0xdc76c889c821f 0x16c084810f1142 0x1c442c80f907f2)) (q (w 0x1a2a038c0330052 0x8143e187bd00ba 0x7a41878313126a 0x23844d28c6d157a) (w 0x12cc2d586b10e52 0x176055800d100a 0x1747b6805b112d 0x2bc21088aa80bb)))))) (q (q (q (q (q (w 0x2be08b81071d66 0x169c02f807f12fd 0xd8c42b800d100a 0x1f7c08b887f0a82) (w 0x197c06380af109a 0x2072057c57100ba 0x74c0fe808705ce 0x18ac3ea8a3d044a)) (q (w 0x138c20c82b506b2 0x169c210805f00fe 0x17e006865f100a 0x3fc02f8acd01e1) (w 0x31c02e8117015e 0xce014803300e2 0x36543e4898111c1 0x11c453405d8d62))) (q (q (w 0xb1419f82f4808f 0x17e01481370066 0x25a01dc03b065d 0x17d446686a30c8a) (w 0x1f140854071801a 0x238431f88010fda 0x1fe3588e7d124e 0xb1c0df81b701b6)) (q (w 0x1bc0a080e5025a 0x8447074087801a 0x6fc5c38dab01fa 0x5a442b809780de) (w 0x16ac259803f010e 0x1cb43f58370815f 0x30c713801d1372 0x6fc5c38dab012e)))) (q (q (q (w 0x25e00686b100de 0x214c04b8f6d1181 0x12cc01f8087015e 0x2aa043c0ab0b56) (w 0x4b40db82c700fe 0x12cc2d5814101ca 0x21c2e7803f00de 0x54c0ec407f801a)) (q (w 0x334c042815d005a 0x17d406b8bc5064e 0x3435482b30b4e 0x1fc42881651096) (w 0x214203fc859010e 0x3bc03f4085811a 0x21e014803300be 0x23840e18e0d1735))) (q (q (w 0x1dfa046c00d1206 0x2342ba8121169a 0x19423189bf14be 0x1ac473781e91cfa) (w 0x129435481e700de 0x21c42885cf00fe 0xa4019805f010a 0x26e40ff40658156)) (q (w 0x26e4713407f9b06 0x264410f80b5080e 0x39f462e807f0d62 0x12cc2d5803f00de) (w 0xfe08b8e770d62 0x15445ba89e51a25 0x317a042c6b11346 0x2132043c8a70bee))))) (q (q (q (q (w 0x215c043805580aa 0xfc02780850cbe 0x21676a81171cee 0x5047378c5d166d) (w 0x13c042806f09f6 0xcc3588e77007e 0xa4032811700be 0x246c6f388aa807f)) (q (w 0x216404d81ab1126 0x13e08b84c90b56 0x34c45748069126d 0x21642fa85a706fe) (w 0x4dc2b884ff10ae 0x13c75583c30992 0x194019805f007e 0x59c42d40698052))) (q (q (w 0xf0c42c84c900e2 0x1a40278eab10ae 0xa4032805f0066 0x10740b1404f807e) (w 0x17dc2e2897918d6 0x2134034c5a706f2 0x215c4258aed064e 0x19401989b11daa)) (q (w 0x17c027865f0052 0x345e04071801a 0x6fc7328d33010b 0x22740a588c8810f) (w 0x22a046c8ab11ae 0xc9c0c580691506 0x197c45388991b5a 0x21c0468055001a)))) (q (q (q (w 0x17c038865f0966 0x13c01f802900ca 0x185c58240558066 0x131c12e8db30a4e) (w 0x297c19183590036 0x329c2318a9509fe 0x132409b84b30ae2 0x3aac03783c3022e)) (q (w 0x154429800d0032 0xcc02f8065009e 0x205200cc5ab0052 0x215c425885b00d6) (w 0x13ec755803f0032 0x17c032804f00aa 0xb7a00cc0290066 0xce4158029801a))) (q (q (w 0x34ba01fc0191092 0x64424404f905e 0x33a463688c080ab 0x22aa02fc00d000a) (w 0x34002805f18da 0x634674885080bf 0x17e06c80f300be 0x394399873f168d)) (q (w 0x36543e481410ef2 0x34037802110ee 0x1b466584b31096 0x6402a800d00be) (w 0x395442c4019807e 0xfc02a806d01b2 0x22b47d588ca80bf 0x1a613783a680cb))))))))) (q (q (q (q (q (q (q (q (w 0x1b402f80d900ca 0x154665884b00aa 0xac42b405f801a 0xbb2015c00d0042) (w 0x140158065801a 0x6402f85ab0966 0x3401f805500da 0x2540598990800b)) (q (w 0x1ca40564019801a 0x24007402b9206 0x18042d38c8b15ca 0x640554009801a) (w 0x8c45b403f8c02 0x3cca02ac8bb1146 0x2b7c2088d4f1c22 0x14c40558b490d62))) (q (q (w 0x17e002865f00aa 0x1ae0628e731a35 0x23cc4708eb50636 0x3a402f80db1156) (w 0x1432f85ab00aa 0x15d47b54055801a 0xc0c317805d034a 0x1435888e10dba)) (q (w 0x17600685cf0cbe 0x1ee202fc84710ad 0x1e3c1cf811f0e8a 0xb3c31d85d10546) (w 0x2b7c0118b310592 0x215a038c1bf0047 0x2ec01f818b1766 0x213c32f85ab0a62)))) (q (q (q (w 0x1400385710012 0x17405540099092 0x14004800700aa 0x20ac42880911092) (w 0x13c43b8805e8013 0x20ac0558005000e 0xd7a01fc0090122 0x14c44c889271692)) (q (w 0xfe01f885080ab 0x2ec4568eb500d5 0xc0c189817d1172 0x16ac35888e10056) (w 0x3632015c00d000a 0x348c0db8d6d061a 0x10c46978a5f00ee 0x2d242318bff1d6a))) (q (q (w 0x2fc0c6826f1aea 0x1c01588bb11b2 0x213a015c00d000a 0xfc015405d800a) (w 0x35442480090122 0x1406840099056 0x197c02b40098012 0x2b0c30583f28057)) (q (w 0x109c4da89fd0202 0x24243938fb7185a 0x16ac02e802b017e 0x197c0b58005000e) (w 0x6400287428057 0x1401588850172 0x341fc88050012 0xc00381f68057))))) (q (q (q (q (w 0x22140648890807f 0x364201fc007007e 0xbec2ae81bf16c6 0xd1c1a287cb1286) (w 0x2ac02fc80902d6 0x5ac02e87311ebe 0x1401f802b0cbe 0x9da015c8490012)) (q (w 0xda47af8a9f0f12 0x44c2988581011e 0xbbc1a28b150426 0x1ae0b58347158a) (w 0x17a03bc05d0156 0x17e0b5834704de 0x3d7c02f8e5511b1 0x1c02e80770e62))) (q (q (w 0xac424816b000a 0xae0028009007e 0x15f42c0854d046d 0x14c402e403f96c6) (w 0x2d45c28d3480bf 0x264401f89531706 0x197c2d586b1043e 0xfe02f800900ba)) (q (w 0xfc024c0050091 0x39fc060403f9092 0x22743318ab10e1e 0x31b449381c30f7e) (w 0x185c01c8abd12a6 0x240c4c886b10c32 0x15c4450809f113e 0x16c0068005000e)))) (q (q (q (w 0x24015803f00ba 0x198c73f8ab080bf 0x2af449381c30e1e 0x87c30b88e11736) (w 0x1ac448189910072 0x17c298800d10b2 0x24015803f00ba 0x2124002800710b6)) (q (w 0xae1ac8e168013 0x372c45884ef108d 0x1441b819705d6 0x1400488b3001a) (w 0x1417588368073 0x2b542cb403f801a 0x1ac44518911090e 0x14459817b032e))) (q (q (w 0x6dc7fd896c80bf 0xc6c029828702c6 0x2384218830f0626 0x17c1e189270146) (w 0x169c7578895032e 0x5ec45c88b70bea 0x3400280091166 0x164c2c1867a80a7)) (q (w 0x2b8c0ee824b0482 0x191c23a87f10752 0x2d4c2ea8cf080bf 0xffc02f89910c1e) (w 0x14c29385430a76 0x17d40cb80091166 0x3400288b9116e 0x1441b8039007e)))))) (q (q (q (q (q (w 0xfe0068cca8073 0xc7a029c00d0585 0x340cc405f801a 0x21e00682a880ef) (w 0x672045c00d057d 0x34160408d801a 0x2560068906811f 0x2ca204bc00d0eed)) (q (w 0x3401a409b801a 0x27e0068b02806b 0x692056c00d05a1 0x345e240af801a) (w 0x2d600683268167 0x138a05dc00d1d61 0x3440240bf801a 0x30e0068eae8183))) (q (q (w 0x82062c00d048d 0x3403e4021801a 0x36006812c80fb 0xc0c00c85351d49) (w 0x16ac493863d0c76 0x1400388430d62 0xe404983f90182 0x31c02d8832818f)) (q (w 0x2442940c78126 0x13bc42380508193 0x3514011868c81a3 0x30c0df80070006) (w 0x31c06480d1000a 0xa843ff40238072 0x10442a383030d12 0x1ac40df8b310592)))) (q (q (q (w 0x8e011882a818f 0x34601180931081 0x16ac00380c711b1 0x2104061889f000a) (w 0x8e01c802301a2 0x25da068c02d0fc9 0x238449383130636 0x5ec1ec40a38146)) (q (w 0x13bc0518259036e 0x2ac01180c90126 0x30c42580390006 0x35e0c580528187) (w 0xe400180c310a1 0x14d406889388187 0x26446f28ea907fe 0x238430786230862))) (q (q (w 0x249c31780af0606 0x1ac405985a7000a 0x772068c6a90566 0x3662f58da50e22) (w 0x15240168d4907fd 0x18bc3248921041a 0x1aa40c080b501b2 0x34441980950dfe)) (q (w 0xc42188390566 0x169c05985f5006e 0x8c01c80c3107e 0xb3a011c8590192) (w 0x85c04f400d801a 0x37dc0f782331a22 0x17ac30781b503ba 0x169c00280af1b4a))))) (q (q (q (q (w 0x1b7a01bc6a90bea 0x6201cc6b70a0a 0x24002884f0a5a 0x1441fc80c10992) (w 0x34406388568033 0x6400285ab109e 0x1407a401980a2 0x40c00cc019000b)) (q (w 0x149c756859e80a3 0x215c2768846812b 0x132406480ab0866 0x6fc00640af80a2) (w 0x30e01180510b56 0x1004261802b1215 0x2484106802d07fe 0xae01b862f0c92))) (q (q (w 0x6dc31f83691015 0x39f4493800d037a 0x2132006c8ab00de 0x24015402d815e) (w 0xacc05985a70992 0xb40378e7d0d52 0x2bc061805d001a 0x16ac011801900a2)) (q (w 0x216400284c90156 0x215c636800d9092 0x1d4407582ca8033 0xfdc1508313149e) (w 0xc0400b40239272 0x10643158207015a 0x1aa421085c7017e 0x197c06080190b4e)))) (q (q (q (w 0x213200bc6d7001a 0x2fbc02040118022 0x1c0c00888ab09da 0x1524006865f067e) (w 0x19c73f83cc8057 0xa8c01586130002 0xd7c281850d0d16 0x34c3dc87c31a5e)) (q (w 0xd1c189893502ca 0x18e42a48e2d1c7e 0x249c38188e10826 0x132436b865f0b56) (w 0x23d4137833f0192 0xae00686b1002e 0x32436b80110031 0x3a02008c00d0cbe))) (q (q (w 0x18bc71886610cc6 0x39bc49388e11c96 0x20aa016c06f0d62 0x44016803781aa) (w 0x2400c85a70d52 0xac00680170992 0x164248049000a 0xa4002400980da)) (q (w 0x2dc4051400d9056 0x1d84046877d1ebe 0x21dc2d581010ef2 0x1740068d950f92) (w 0x4600480050042 0x441378f211ebd 0x1de43be8761011a 0x21dc3e48d950202))))))) (q (q (q (q (q (q (w 0x17401085ab001a 0x212c0248009000a 0x2122002c005007e 0x562004c857108e) (w 0x50c05d81551826 0x313c20a872b004e 0x1aa460d801f0766 0x12946988cd30012)) (q (w 0x149c04984eb14fa 0x26428882b127a 0x213a006c5fb0209 0xd402b40098012) (w 0x214c004884b000a 0xbc430283468013 0x1ac43e4879116c6 0x3e1c12a877c8023))) (q (q (w 0xd40088854802f 0x2400280210066 0xd4419401190a6 0x4444c802900da) (w 0x2132004c0050012 0x4a4092800f120a 0x18454e88568023 0x24c36b80811092)) (q (w 0x20ac00880091056 0x15247e388568023 0x270c60c807b071a 0x24c29383590022) (w 0x24415893d14fa 0x13a43b282948023 0x212200cc849109a 0x5ac00c810d0ca6)))) (q (q (q (w 0x97c3e480168033 0x5ac00c834704d6 0x214442780090022 0xca004c84b10a6) (w 0x14008c06d006a 0x26a2004c00910a6 0x2134439853110ca 0x1c440a8857001a)) (q (w 0x2154424809118a6 0x24002882b10b2 0x38645a28e4a801b 0x360068852802f) (w 0x24006895300a9 0x1ac424400d90a6 0x344298005006a 0x2152004c84b0012))) (q (q (w 0x44004400d800a 0x264288853000a 0xd4054401180b6 0x214c00280110012) (w 0x1e6c174805e8013 0x14347458a9b0b5a 0x87c4708e4b1a36 0x1ac448181010d9a)) (q (w 0x3ec5704011968a 0x1d6c55b81751b62 0x3174004401987ee 0x20f4014888a8013) (w 0x940d9401f800a 0x25440668606804b 0x214a015c1171ab2 0x127c40740098012))))) (q (q (q (q (w 0x25c0ca80630d16 0x1bc1d0402d8e2a 0x1284686814109aa 0x2562020cbeb0222) (w 0x12627784a510ba 0x2c5411e8b13068d 0x2132028c6b10dba 0xbc6ee4055802e)) (q (w 0x7c40f682c90026 0x28c3038259036e 0x2122009c00d108e 0x2427780130052) (w 0x35441588510126 0x12942498b968027 0x4c415402f800a 0xba40e2860c8027))) (q (q (w 0x126c01c85a30202 0x1445a280230146 0xc0c49388e10862 0x4c0068abd0d62) (w 0x22011c00903ea 0x1b44244039816e 0x242b8805480a3 0x146011805080ab)) (q (w 0xf5a02bc3e91ebd 0xeb448f8a1d0d36 0x17627685fb01c6 0x1df402e805710ad) (w 0x212401087c91b2a 0x1ac43c880090072 0x240e7884e80af 0x14402b805500bb)))) (q (q (q (w 0x8e011800d0026 0x25414682a71321 0x212c00485710dfe 0x2424384ed03aa) (w 0x1bfc04a801080a3 0x121c27685711096 0x4c01c80510012 0x32008c00d0046)) (q (w 0x46008805d00aa 0x26ca028c3c30161 0x13041ac8585171e 0x5940a0810d1406) (w 0x1bc25284e71f3a 0x4cc42586ff109e 0x4c004805101ee 0x212a009c0110046))) (q (q (w 0xf0c0a640518046 0x5c07b40558012 0x15c4009805100aa 0x44011800d0012) (w 0x262008c85910a2 0x1874712401382fe 0x181c2eb8dc8802f 0x344248d5916ea)) (q (w 0x8e4258011167a 0xae006802b0021 0x40c19f806d0045 0x155c03c40518122) (w 0xcc424801111c2 0x3474016405580a2 0x168c044839b1aba 0x1de400886b1001a)))))) (q (q (q (q (q (w 0x32ac042402d8efa 0x1dfc3dc802d0082 0xb60088beb0006 0x32ac3dc80410109) (w 0xb2020cbeb0efe 0x1e440108d950f92 0x8c015800d0d62 0xae0288055067e)) (q (w 0x8a40d9402d806e 0x1a7c02ac07d00a6 0x348402bc163160e 0x15c47568541016a) (w 0x8e0118009000a 0x8a02ec7bb01b9 0x1540b1402380ca 0x8c4274055800a))) (q (q (w 0x44001802b005a 0x94029401180a2 0x4442c4023800a 0x15644ff8e308023) (w 0x18dc47989350fd2 0x31b447089270c72 0x1400880090ae2 0xae02388a2804b)) (q (w 0x1da016c0251095 0xb2023c7130eba 0x9401b402d80b6 0x3794080801880a3) (w 0x940048571002e 0x4435886111b0e 0x1fc71888e0802f 0x5c01c802b00de)))) (q (q (q (w 0x18446c380090ae2 0x340288f710d62 0x5e4248011005a 0x5e00b802500c9) (w 0x214200cc4f3160d 0x39241644017802e 0x16d402386870002 0x18e46ae89b91686)) (q (w 0x249c47083130636 0x5c30889911bee 0x340088c6d0d62 0xc4c069804e8003) (w 0x15242aa8e2d068e 0x249c47084130c72 0x5c004800104de 0x4432f833f0e06))) (q (q (w 0x1b4000c8490dae 0x1db406b8d66804b 0xc4c6ca8c6d0ef2 0x9bc1a78349061e) (w 0xb140438021004a 0x16ea000c0110002 0x15c42e9809f1372 0x1f446c380090006)) (q (w 0x4400b86110d62 0x408b8e7705f2 0x5c00886111bee 0x9402d8880804b) (w 0xae000800d006e 0x40068025006d 0x1a7c00c84c0804b 0x2cec00cc18100aa))))) (q (q (q (q (w 0xc3c29380251102 0xac0068aff1ee2 0x5c26480110012 0x1b400bc0050002) (w 0xa401f8832804b 0x5fc0c58d408057 0x2401f805500a6 0x401580870022)) (q (w 0x149c57f830f002e 0x44012800d1ee2 0x2d42a080188003 0x40554009800a) (w 0x5e000885a8023 0x14ac09082691271 0x15f46168e5c8033 0x2f2456b8ba10032))) (q (q (w 0x660b685a30f92 0x1c9439081211e61 0x3cbc76c801900ea 0x5ac56b8bc90282) (w 0x666de81170b46 0x400c811d10a5 0x1acc2f68d82804b 0xc6c4d28daf0daa)) (q (w 0x743088ea9008e 0x2bec5108ebd1052 0xc2d180250c22 0x643ef884d0032) (w 0x65c04888490002 0x4008800d0006 0x21b4007400380da 0x34c44a2876f0106)))) (q (q (q (w 0x334c695400f8562 0x62200ccebb15c6 0x13cc007401d82d6 0x215c226801d10a6) (w 0xc42480070966 0x3e04880170022 0x156a012c44b1275 0x24fc25087e11c62)) (q (w 0x276c797809b00b2 0xae0008611022e 0x21e4666845b1cf5 0xb600083410cde) (w 0x1a0435984d51b05 0x2d3c51a86d506ba 0x2164308802b005a 0x2134002811710aa))) (q (q (w 0x12cc42b8025003a 0x3c00b8003000e 0x1b442480910022 0x233a001c05b1096) (w 0x3e002888b1db2 0xa00ec001032d 0x3cd40a440259bce 0x2edc015c73709ee)) (q (w 0xc0df884b18a6 0xa016c01d109a 0x325a01cc84b18a6 0x11c442b8f350bf6) (w 0x13dc4a28d3107fe 0x740168039109a 0x2a442988591056 0xb641580291092)))))))) (q (q (q (q (q (w 0x13e423787ef1f59 0x10a01cc17b10ba 0x5ec01c88ad154a 0x5c2b8891110ba) (w 0xb600e882b005a 0x17ec012c02510ad 0x140018035022e 0x11c49d8024808f)) (q (w 0x140018035022e 0x214c00b802d1092 0x6c4a6402590b2 0x2c5c3e481e51532) (w 0xd4088816b10ee 0x2fac04280050006 0xd442a811102d6 0x6200dc0050006))) (q (q (w 0x442b80bd0d36 0x640da80848033 0x5c0b58beb0036 0xc01680350222) (w 0x17b42c04019800a 0x1dfc49c8121008f 0x168c5e4868b0d6a 0x11a027c00310ee)) (q (w 0x21540278da70a66 0x12840738d0d09aa 0x646158f2f0136 0xb401a816b17d6) (w 0xfc4258003000a 0x21344298859004a 0x9fc53f8ece8033 0x6427985411a0a)))) (q (q (q (w 0x65c4268859002e 0x1a6c50b40198002 0x2e4c025804d0176 0x296409a80c50366) (w 0xc0028493194a 0x9c69d8b40804b 0x3b3c26286bd0712 0x9e0028cd307fe)) (q (w 0x10fc06f80a70bc5 0xa04647802708f2 0x334c76784c4805b 0x29406f838908f2) (w 0xb419e8243049e 0x2ec1408147191e 0x11e44fb4047800a 0x6cc5a080270892))) (q (q (w 0x23c10486bf0666 0x9e0028003005a 0x6cc182800b0a31 0x23c749802300aa) (w 0x1400180270116 0x20540128047028e 0x20ac42b8c530e6e 0xf0c01e833f0ce2)) (q (w 0x212400188530262 0x15a005c0170032 0x2a011c003000a 0x11457a400b8066) (w 0xf400181370456 0x9600580170032 0x215c2d0838d0f49 0x6c74f8b81036a))))) (q (q (q (q (w 0x2fac42a809b010a 0x50407286a7006a 0xc010801900de 0x9400b8853000a) (w 0x6e01b800b8016 0x2d44b580a705b5 0x215c40a816517f6 0x8ac75589b115ea)) (q (w 0xc01e884b1092 0x4dc01e84ff0926 0x214442980050786 0x5c00c801b007a) (w 0x65c00580650016 0x10a005c8590002 0x217427a8aa502f6 0x2c00b801d1056))) (q (q (w 0x310434a80ca8037 0x11ec2a486450d46 0x77c00983fe804b 0x3c5c2a08de1091a) (w 0x5040018165026e 0xc1e1806f022e 0xba009c0111092 0x9e27385650d4a)) (q (w 0x6c00c8013032d 0x4e000800b002e 0xb1442b84cd10a9 0x102016c0050002) (w 0x21dc3e4834704b2 0x6c008802d0b9e 0x4c01082c50032 0x36a442b40138006)))) (q (q (q (w 0x3e00780031092 0x1be401280091101 0xc09b80270456 0x9c428800f0786) (w 0x5c0cb81370786 0x4c00d800b0032 0x216400980650002 0x21e422f805c8017)) (q (w 0x2e7418d810d1756 0x13dc4e9802b0c22 0xc137882b10aa 0xc4298c53000a) (w 0xc400a8072801f 0x190c69b80a103e2 0x244c3dd87251012 0x3d545d5887908be))) (w 0x3c45489af173a 0x44137865f013a 0x14000800310a6 0x7c00b1092))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127),(1,40),(2,229),(3,2089172),(4,123709353893929),(5,917588),(6,100),(7,67707705031095950554701848),(8,86),(11,254),(14,1736788),(15,6711328792),(16,12281454625),(17,990909029433180320),(20,1499289),(26,1026874047126118425),(27,524312),(28,1148541614333436057),(29,34155696570824331819819033),(31,1581239),(36,1040455223410860185),(52,100612897775657),(67,1499315),(92,100064014549046),(103,18777313057048994928976364639963414569),(107,12617924645),(112,4169319985165457760281),(118,294029388797260214945325910602614611050512),(152,2089046),(167,125352782102614),(203,14228111444),(256,123153758814294),(378,105565331324969),(422,5608319145300522631185),(1084,62129655373872),(1164,2988701341749629755430),(1257,972894625084514364),(1281,118761685950660),(1321,508966136420106257),(1327,62127776047145),(1339,508960090381541455),(1422,59380406231045),(1439,59380540940356),(1486,62129185620016),(1681,38085258954455229361668140),(1714,53332421566544),(1748,3800484190580187258921),(1753,30226466282644251840389124),(1814,62126769537065),(1834,508960088569225241),(1855,37936372719621),(1876,7248289851),(1888,62126769381408),(1962,508967237810921513),(1984,3210111801432408637444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x802009ce550005 0x400180130076 0x4c72a88888027 0x3b0400540138006) (w 0x65c001800f0042 0xe4415400f8002 0x744268017001e 0x1401a8200801f)) (q (w 0xa00ac0010006 0x4e005801300d2 0xec4244019801e 0x2c2b880110037) (w 0x3e00c800f0006 0x840058ec10005 0x140a7400f801e 0x9bc5ce80118002))) (q (q (w 0x66001885308c6 0x39fc3658a771b65 0x222c30b80cf1c5a 0x359452f8b9d0cde) (w 0x3c005846304de 0x214c00c80050006 0x7a002c00f0016 0x2c231826f173a)) (q (w 0x141628003001e 0x235a002c01310a6 0x280c0248359167e 0x65c42188c509ea) (w 0x8a009c0010022 0x4c400940198a82 0x2c00280110c22 0x3b40db89188027)))) (q (q (q (w 0x13d44e9831b1a46 0x3d547548a530ae2 0x9bc30888790cde 0x20ac00080031b52) (w 0x274c1878018803b 0x20c440d84f50306 0xf0c1378a53003a 0x4c00680030c22)) (q (w 0x65c002800f0016 0x348c7aa40138002 0x6fc0db8ea901c2 0x2e40f981f1031e) (w 0x4308806f04de 0x6a008c0110006 0x4c00880030ae2 0x46002800f0016))) (q (q (w 0xc3c409817f0031 0x9bc1a48029069a 0x2c00180210786 0x440cb8005001e) (w 0xc3c06b40058002 0xc037834903e6 0xc010808704de 0x2c0078011000a)) (q (w 0x212a007c037000b 0x2c747c04005800a 0x45c30882cf037a 0x5400780030016) (w 0x2e424800d001e 0x2c002c03f0009 0x2417a80028017 0x3c0058137032e))))) (w 0x12cc00280030002 0x400380168003 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h10 h14 h15 h28 h31 h44 h52 h58 h59 h60 h62 h64 h79 h92 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3820,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1046 21),Z1905,Z2685⟩,⟨⟨Z176,Z4050,Z176,Z176⟩,Z1218,Z2051,(R u57 Z2924 57)⟩,⟨(R u10 Z474 10),(R u85 Z1481 85),(R Z2275 u124 124),(R (R Z3311 u124 124) u126 126)⟩,⟨(R u78 Z819 78),Z1756,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3908,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1102 u150 150),Z1957,(R Z2776 u53 53)⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z4078,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u57 Z1248 57),(R u57 Z2080 57),(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z538 u15 15),(R u78 Z1529 78),(R u101 Z2320 101),Z3353⟩,⟨Z922,(R Z1788 u33 33),Z2488,Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3936,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1156 85),(R u101 Z1995 101),(R Z2830 u53 53)⟩,⟨⟨Z372,Z4126,Z372,Z372⟩,(R u92 Z1325 92),(R (R Z2166 u74 74) u122 122),(R u121 Z3150 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1620,(R u78 Z2368 78),Z3427⟩,⟨Z946,(R Z1817 u97 97),Z2583,Z3666⟩⟩,⟨⟨⟨Z154,Z4019,Z154,Z154⟩,Z1192,Z2026,Z2862⟩,⟨Z405,(R u92 Z1425 92),Z2220,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u78 (R Z722 u74 74) 78),Z1726,Z2411,Z3491⟩,⟨(R Z988 u81 81),Z1855,Z2626,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1062 85),(R u37 Z1910 37),(R Z2697 u124 124)⟩,⟨⟨Z180,Z4056,Z180,Z180⟩,Z1223,Z2055,(R u57 Z2928 57)⟩,⟨(R (R u10 Z481 10) u14 14),(R u85 Z1490 85),(R u37 Z2284 37),Z3317⟩,⟨(R Z828 u79 79),(R Z1761 u97 97),Z2469,Z3550⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3917,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1108 85),(R u37 Z1961 37),Z2798⟩,⟨⟨(R u78 Z288 78),Z4106,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u121 Z1265 121),(R u121 Z2100 121),(R u121 Z3039 121)⟩,⟨Z547,(R u78 Z1540 78),Z2330,Z3375⟩,⟨Z926,Z1797,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3637⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3965 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1166 85),(R u101 Z1999 101),Z2839⟩,⟨⟨(R Z376 u136 136),Z4134,(R Z376 u136 136),(R Z376 u136 136)⟩,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2170,(R u62 Z3168 62)⟩,⟨(R Z613 u74 74),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2382,Z3443⟩,⟨(R Z957 u17 17),Z1825,(R Z2591 u122 122),Z3690⟩⟩,⟨⟨⟨Z158,Z4025,Z158,Z158⟩,Z1196,Z2031,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u10 (R u1 Z415 1) 10),(R u92 Z1432 92),Z2251,Z3252⟩,⟨Z795,Z1730,Z2420,Z3498⟩,⟨Z995,Z1867,Z2641,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3868,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u21 Z1077 21),(R u101 Z1933 101),(R u62 Z2764 62)⟩,⟨⟨Z184,Z4064,Z184,Z184⟩,Z1228,Z2060,(R u121 Z2937 121)⟩,⟨Z516,Z1501,(R u37 Z2291 37),Z3322⟩,⟨Z897,Z1771,Z2478,Z3557⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3924,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1128,(R u37 Z1972 37),Z2811⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4114,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u121 Z1277 121),(R Z2112 u97 97),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R Z559 u79 79),Z1583,(R u62 Z2341 62),Z3413⟩,⟨(R Z930 u81 81),Z1801,Z2551,Z3644⟩⟩,⟨⟨⟨Z139,(R (R Z3971 u15 15) u79 79),Z139,Z139⟩,(R u85 Z1170 85),Z2016,Z2850⟩,⟨⟨Z388,Z4144,Z388,Z388⟩,(R u92 Z1372 92),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u78 Z650 78),(R u92 Z1649 92),Z2388,Z3449⟩,⟨Z971,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2606,Z3696⟩⟩,⟨⟨⟨Z162,Z4038,Z162,Z162⟩,Z1201,Z2043,Z2900⟩,⟨(R u65 Z446 65),(R (R u92 Z1443 92) u124 124),Z2258,Z3260⟩,⟨(R (R Z799 u14 14) u15 15),(R Z1737 u33 33),Z2435,Z3505⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1873 37),Z2645,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3901,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u21 Z1082 21),(R u101 Z1937 101),(R u62 Z2768 62)⟩,⟨⟨Z191,Z4070,Z191,Z191⟩,Z1235,(R u57 Z2067 57),(R u121 Z2941 121)⟩,⟨Z528,(R u62 Z1513 62),(R u101 Z2311 101),Z3327⟩,⟨(R Z904 u17 17),Z1775,Z2484,Z3599⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3930,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1133 21),(R u101 Z1985 101),Z2815⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4120,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u10 Z1296 10),(R u10 Z2135 10),(R u57 Z3118 57)⟩,⟨(R u10 Z566 10),Z1592,Z2356,Z3420⟩,⟨Z942,Z1811,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨Z148,(R (R Z3977 u15 15) u79 79),Z148,Z148⟩,Z1187,Z2022,(R Z2855 u117 117)⟩,⟨⟨Z401,Z4164,Z401,Z401⟩,Z1393,Z2205,Z3225⟩,⟨(R u78 (R Z718 u74 74) 78),Z1712,(R Z2404 u15 15),Z3473⟩,⟨Z981,Z1849,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3745⟩⟩,⟨⟨⟨Z172,Z4042,Z172,Z172⟩,Z1206,Z2047,Z2909⟩,⟨(R u10 Z462 10),(R u21 Z1452 21),Z2267,Z3298⟩,⟨(R u78 Z815 78),Z1752,Z2450,Z3521⟩,⟨Z1027,(R u101 Z1889 101),Z2677,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3821,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1050 21),(R u37 Z1906 37),Z2686⟩,⟨⟨Z177,Z4053,Z177,Z177⟩,Z1220,Z2052,(R u57 Z2925 57)⟩,⟨(R u10 Z475 10),(R u85 Z1482 85),Z2276,(R (R Z3312 u124 124) u126 126)⟩,⟨Z821,Z1757,Z2464,Z3546⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3909,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1103 85),Z1958,Z2791⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4103,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u57 Z1251 57),(R Z2086 u33 33),(R u121 Z3036 121)⟩,⟨Z541,(R u78 Z1532 78),(R u101 Z2322 101),Z3357⟩,⟨Z923,(R Z1789 u33 33),(R u57 Z2490 57),Z3632⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3939,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1157 85),(R u101 Z1996 101),(R Z2832 u53 53)⟩,⟨⟨Z373,Z4129,Z373,Z373⟩,(R (R Z1339 u74 74) u122 122),(R (R Z2167 u74 74) u122 122),(R (R Z3155 u117 117) u126 126)⟩,⟨(R u92 Z597 92),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R u78 Z2370 78),Z3428⟩,⟨Z953,Z1818,Z2586,Z3668⟩⟩,⟨⟨⟨Z155,Z4022,Z155,Z155⟩,Z1193,Z2028,Z2863⟩,⟨Z406,(R u92 Z1426 92),Z2221,Z3245⟩,⟨(R u78 (R Z723 u74 74) 78),Z1727,Z2413,Z3493⟩,⟨Z989,Z1859,Z2627,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1066 85),(R u37 Z1911 37),(R Z2698 u124 124)⟩,⟨⟨Z181,Z4057,Z181,Z181⟩,Z1224,Z2056,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R u10 Z484 10) u14 14),(R u85 Z1493 85),(R u37 Z2285 37),Z3318⟩,⟨Z883,(R Z1763 u97 97),Z2471,Z3551⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z3919 u15 15) u79 79),(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1109 85),(R u37 Z1969 37),(R (R Z2803 u117 117) u126 126)⟩,⟨⟨(R u78 Z291 78),Z4107,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u121 Z1268 121),(R u121 Z2102 121),(R u121 Z3040 121)⟩,⟨Z548,(R u78 Z1543 78),(R u62 Z2332 62),Z3376⟩,⟨Z927,Z1798,Z2541,Z3639⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3966 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1167 85),(R u101 Z2000 101),Z2840⟩,⟨⟨(R Z377 u136 136),Z4137,(R Z377 u136 136),(R Z377 u136 136)⟩,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2181,(R u62 Z3178 62)⟩,⟨Z618,(R u92 Z1633 92),Z2383,Z3445⟩,⟨(R Z959 u17 17),(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2592 u122 122),Z3691⟩⟩,⟨⟨⟨Z159,Z4027,Z159,Z159⟩,Z1197,Z2034,(R (R Z2882 u52 52) u184 184)⟩,⟨(R u1 Z417 1),(R u92 Z1434 92),Z2253,Z3257⟩,⟨Z796,Z1732,Z2425,Z3500⟩,⟨Z1001,Z1868,Z2642,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3895,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1078 21),(R u101 Z1934 101),Z2765⟩,⟨⟨Z185,Z4067,Z185,Z185⟩,Z1230,Z2062,(R u121 Z2938 121)⟩,⟨Z520,(R u62 Z1504 62),(R Z2299 u173 173),Z3323⟩,⟨Z898,Z1772,Z2479,Z3559⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3925,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1129,(R u37 Z1973 37),Z2812⟩,⟨⟨Z332,Z4115,Z332,Z332⟩,(R u121 Z1280 121),Z2117,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R Z560 u79 79),Z1584,(R u62 Z2343 62),Z3415⟩,⟨(R Z932 u81 81),Z1808,Z2560,Z3645⟩⟩,⟨⟨⟨Z141,(R (R Z3972 u15 15) u79 79),Z141,Z141⟩,(R u85 Z1171 85),Z2017,Z2851⟩,⟨⟨Z395,Z4147,Z395,Z395⟩,(R u92 Z1373 92),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨(R u78 Z651 78),(R u92 Z1650 92),Z2390,Z3469⟩,⟨Z972,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2607,Z3697⟩⟩,⟨⟨⟨Z163,Z4039,Z163,Z163⟩,Z1202,Z2044,Z2906⟩,⟨(R u65 Z447 65),(R (R u92 Z1444 92) u124 124),Z2260,Z3261⟩,⟨(R (R Z800 u14 14) u15 15),Z1749,Z2437,Z3506⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1875 37),Z2646,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3902,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u21 Z1083 21),(R u101 Z1938 101),Z2769⟩,⟨⟨Z192,Z4071,Z192,Z192⟩,(R u57 Z1239 57),(R u57 Z2070 57),(R u121 Z2942 121)⟩,⟨Z532,(R u62 Z1515 62),(R u101 Z2313 101),Z3328⟩,⟨(R Z906 u17 17),Z1782,Z2485,Z3601⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3931,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1141 21),(R u101 Z1986 101),Z2823⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4123,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u10 Z1305 10),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3124 57)⟩,⟨(R u10 Z567 10),Z1597,(R u78 Z2359 78),Z3422⟩,⟨Z943,(R Z1813 u97 97),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3661⟩⟩,⟨⟨⟨Z149,(R (R Z3980 u15 15) u79 79),Z149,Z149⟩,Z1188,Z2023,(R Z2856 u117 117)⟩,⟨Z402,(R u92 Z1421 92),Z2217,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 (R Z719 u74 74) 78),Z1723,(R Z2406 u15 15),Z3475⟩,⟨Z982,Z1852,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3747⟩⟩,⟨⟨⟨Z173,Z4043,Z173,Z173⟩,Z1215,Z2048,Z2910⟩,⟨(R u10 Z463 10),(R u21 Z1456 21),(R Z2270 u124 124),Z3299⟩,⟨(R u78 Z816 78),Z1753,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3522⟩,⟨(R u92 Z1035 92),(R u101 Z1891 101),Z2679,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3822,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1907 37),Z2689⟩,⟨⟨Z178,Z4054,Z178,Z178⟩,Z1221,Z2053,(R u57 Z2926 57)⟩,⟨(R u10 Z479 10),(R u85 Z1487 85),(R u37 Z2278 37),(R (R Z3313 u124 124) u126 126)⟩,⟨Z822,Z1758,Z2465,Z3547⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3911,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1106 85),(R u37 Z1959 37),Z2792⟩,⟨⟨(R u78 Z284 78),Z4104,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u57 Z1254 57),(R u121 Z2093 121),(R u121 Z3037 121)⟩,⟨Z542,Z1537,Z2325,Z3359⟩,⟨Z924,(R Z1791 u33 33),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3633⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3963 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1158 85),(R u101 Z1997 101),Z2837⟩,⟨⟨(R Z374 u136 136),Z4132,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1341,(R (R Z2168 u74 74) u122 122),(R u62 Z3166 62)⟩,⟨(R u92 Z610 92),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R u78 Z2373 78),Z3430⟩,⟨Z954,Z1819,(R Z2588 u122 122),Z3670⟩⟩,⟨⟨⟨Z156,Z4023,Z156,Z156⟩,Z1194,Z2029,Z2875⟩,⟨(R u10 (R u1 Z408 1) 10),(R u92 Z1428 92),Z2222,Z3247⟩,⟨Z777,Z1728,Z2414,Z3495⟩,⟨Z990,Z1865,Z2630,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1913 37),(R Z2699 u124 124)⟩,⟨⟨Z182,Z4058,Z182,Z182⟩,Z1226,Z2057,(R u121 Z2935 121)⟩,⟨Z512,Z1496,(R u37 Z2287 37),Z3319⟩,⟨Z894,Z1765,Z2472,Z3553⟩⟩,⟨⟨⟨Z88,Z3922,Z88,Z88⟩,(R u85 Z1111 85),(R u37 Z1970 37),(R (R Z2804 u117 117) u126 126)⟩,⟨⟨(R u78 Z293 78),Z4110,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u121 Z1271 121),(R u121 Z2106 121),(R u121 Z3041 121)⟩,⟨Z554,(R Z1548 u126 126),(R u62 Z2335 62),Z3384⟩,⟨Z928,Z1799,Z2547,Z3641⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3969 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1168 85),Z2009,Z2841⟩,⟨⟨(R Z379 u136 136),Z4140,(R Z379 u136 136),(R Z379 u136 136)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2183,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u92 Z1639 92),Z2385,Z3446⟩,⟨(R Z962 u17 17),(R (R Z1841 u52 52) u164 164),(R Z2593 u122 122),Z3692⟩⟩,⟨⟨⟨Z160,Z4030,Z160,Z160⟩,Z1199,Z2035,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z420 1),(R u92 Z1437 92),Z2254,Z3258⟩,⟨Z797,(R Z1734 u33 33),(R Z2430 u79 79),Z3501⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1869,Z2643,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3897 u15 15) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1080 21),(R u101 Z1935 101),Z2766⟩,⟨⟨Z186,Z4068,Z186,Z186⟩,Z1233,Z2063,(R u121 Z2939 121)⟩,⟨Z521,(R u62 Z1507 62),(R u101 Z2304 101),Z3325⟩,⟨Z899,Z1773,Z2482,Z3560⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3928,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1130 21),(R u37 Z1974 37),Z2813⟩,⟨⟨Z333,Z4116,Z333,Z333⟩,Z1288,(R u10 Z2124 10),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R Z564 u79 79),Z1586,(R u62 Z2346 62),Z3417⟩,⟨Z936,Z1809,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3647⟩⟩,⟨⟨⟨Z146,(R (R Z3973 u15 15) u79 79),Z146,Z146⟩,Z1180,Z2019,Z2852⟩,⟨⟨Z396,Z4150,Z396,Z396⟩,(R u92 Z1375 92),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z670 u69 69) u79 79),(R u92 Z1651 92),Z2394,Z3470⟩,⟨Z979,Z1845,Z2610,Z3703⟩⟩,⟨⟨⟨Z164,Z4040,Z164,Z164⟩,Z1203,Z2045,Z2907⟩,⟨(R u65 Z450 65),(R (R u92 Z1445 92) u124 124),Z2262,Z3262⟩,⟨(R (R Z801 u14 14) u15 15),Z1750,Z2439,Z3517⟩,⟨(R u92 Z1020 92),(R u37 Z1879 37),Z2674,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3903,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1084 21),(R u101 Z1939 101),(R u62 Z2770 62)⟩,⟨⟨Z193,Z4072,Z193,Z193⟩,(R u57 Z1242 57),(R u57 Z2074 57),(R u121 Z2943 121)⟩,⟨(R Z533 u15 15),(R u62 Z1518 62),(R u101 Z2316 101),Z3351⟩,⟨(R Z908 u17 17),Z1785,Z2486,Z3602⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3932,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1142 21),(R u101 Z1987 101),Z2824⟩,⟨⟨Z353,Z4124,Z353,Z353⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2144,(R u121 Z3143 121)⟩,⟨Z570,(R Z1600 u79 79),(R u78 Z2362 78),Z3424⟩,⟨Z944,(R Z1814 u97 97),Z2574,Z3663⟩⟩,⟨⟨⟨Z150,Z4017,Z150,Z150⟩,Z1189,Z2024,(R Z2858 u117 117)⟩,⟨Z403,(R u92 Z1422 92),Z2218,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u78 (R Z720 u74 74) 78),Z1724,(R Z2408 u15 15),Z3488⟩,⟨(R Z983 u81 81),Z1853,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3750⟩⟩,⟨⟨⟨Z174,Z4046,Z174,Z174⟩,Z1216,Z2049,Z2911⟩,⟨(R u10 Z469 10),(R (R Z1470 u31 31) u157 157),(R Z2273 u124 124),Z3300⟩,⟨(R u78 Z817 78),Z1754,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3524⟩,⟨Z1038,(R u101 Z1895 101),Z2680,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3823,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1060 85),(R u37 Z1908 37),Z2692⟩,⟨⟨Z179,Z4055,Z179,Z179⟩,Z1222,Z2054,(R u57 Z2927 57)⟩,⟨(R (R u10 Z480 10) u14 14),(R u85 Z1488 85),(R u37 Z2281 37),(R (R Z3316 u124 124) u126 126)⟩,⟨Z823,(R Z1760 u97 97),Z2468,Z3548⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3914,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1107 85),(R u37 Z1960 37),Z2795⟩,⟨⟨(R u78 Z287 78),Z4105,(R u78 Z287 78),(R u78 Z287 78)⟩,(R Z1256 u17 17),(R u121 Z2096 121),(R u121 Z3038 121)⟩,⟨Z546,(R u78 Z1538 78),Z2329,Z3372⟩,⟨Z925,Z1796,(R u121 Z2516 121),Z3635⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3964 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1159 85),(R u101 Z1998 101),Z2838⟩,⟨⟨(R Z375 u136 136),Z4133,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1355,(R (R Z2169 u74 74) u122 122),(R u62 Z3167 62)⟩,⟨(R u92 Z611 92),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R Z2376 u126 126),Z3441⟩,⟨Z956,Z1822,(R Z2589 u122 122),Z3689⟩⟩,⟨⟨⟨Z157,Z4024,Z157,Z157⟩,Z1195,Z2030,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u10 (R u1 Z414 1) 10),(R u92 Z1431 92),Z2250,Z3251⟩,⟨Z794,Z1729,Z2416,Z3496⟩,⟨Z992,Z1866,Z2639,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3866,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1076,(R u101 Z1932 101),Z2753⟩,⟨⟨Z183,Z4061,Z183,Z183⟩,Z1227,Z2058,(R u121 Z2936 121)⟩,⟨Z515,Z1500,(R u37 Z2290 37),Z3321⟩,⟨Z896,Z1770,Z2473,Z3555⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3923,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1112 85),(R u37 Z1971 37),Z2806⟩,⟨⟨(R Z296 u69 69),Z4113,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1274 121),(R u121 Z2109 121),Z3105⟩,⟨Z558,Z1580,Z2340,Z3412⟩,⟨Z929,Z1800,Z2548,Z3642⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3970 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1169 85),Z2011,Z2849⟩,⟨⟨Z384,Z4141,Z384,Z384⟩,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2188,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1642,Z2387,Z3447⟩,⟨Z969,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2594,Z3694⟩⟩,⟨⟨⟨Z161,Z4034,Z161,Z161⟩,Z1200,Z2042,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u65 Z443 65),(R (R u92 Z1442 92) u124 124),Z2256,Z3259⟩,⟨(R (R Z798 u14 14) u15 15),(R Z1735 u33 33),(R Z2432 u79 79),Z3503⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1870,Z2644,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3900,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R u21 Z1081 21),(R u101 Z1936 101),(R u62 Z2767 62)⟩,⟨⟨Z187,Z4069,Z187,Z187⟩,Z1234,Z2064,(R u121 Z2940 121)⟩,⟨Z522,Z1511,(R u101 Z2310 101),Z3326⟩,⟨Z901,Z1774,Z2483,Z3598⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3929,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1132 21),(R Z1983 u167 167),Z2814⟩,⟨⟨Z336,Z4117,Z336,Z336⟩,(R u10 Z1294 10),(R u10 Z2126 10),(R u57 Z3117 57)⟩,⟨Z565,Z1588,(R Z2351 u14 14),Z3418⟩,⟨Z941,Z1810,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3649⟩⟩,⟨⟨⟨Z147,(R (R Z3974 u15 15) u79 79),Z147,Z147⟩,Z1182,Z2020,(R Z2853 u117 117)⟩,⟨⟨Z400,Z4153,Z400,Z400⟩,Z1384,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3211⟩,⟨(R u78 Z711 78),Z1656,Z2399,Z3471⟩,⟨Z980,Z1846,Z2613,Z3742⟩⟩,⟨⟨⟨Z165,Z4041,Z165,Z165⟩,Z1205,Z2046,Z2908⟩,⟨(R Z455 u74 74),(R (R u92 Z1446 92) u124 124),Z2264,Z3263⟩,⟨(R u78 Z814 78),Z1751,Z2444,Z3519⟩,⟨(R u92 Z1026 92),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2676,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3906,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1085 21),(R u101 Z1941 101),(R u62 Z2771 62)⟩,⟨⟨Z247,Z4075,Z247,Z247⟩,(R u57 Z1245 57),(R u57 Z2076 57),(R u121 Z2944 121)⟩,⟨(R Z534 u15 15),(R Z1521 u14 14),(R u101 Z2317 101),Z3352⟩,⟨Z920,(R Z1787 u33 33),Z2487,Z3604⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3933,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1154 u31 31) u151 151),(R u101 Z1988 101),(R Z2829 u53 53)⟩,⟨⟨Z370,Z4125,Z370,Z370⟩,(R u92 Z1316 92),(R Z2164 u122 122),(R u121 Z3144 121)⟩,⟨(R u10 Z576 10),Z1606,Z2366,Z3425⟩,⟨Z945,(R Z1815 u97 97),Z2580,Z3665⟩⟩,⟨⟨⟨Z151,Z4018,Z151,Z151⟩,Z1191,Z2025,Z2859⟩,⟨Z404,(R u92 Z1423 92),Z2219,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u78 Z721 78),Z1725,Z2409,Z3489⟩,⟨(R Z985 u81 81),Z1854,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3752⟩⟩,⟨⟨⟨Z175,Z4049,Z175,Z175⟩,Z1217,Z2050,(R u57 Z2923 57)⟩,⟨(R u10 Z473 10),(R u85 Z1475 85),(R Z2274 u124 124),Z3310⟩,⟨(R u78 Z818 78),Z1755,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3525⟩,⟨(R u21 Z1044 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2683,Z3818⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
