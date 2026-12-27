import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100065759117336) (lf 57349) (lf 57349)) (lf 128104447385737) (lf 44535120437257) (lf 128108608430249)) (node (node (lf 110511187370119) (lf 126457259802696) (lf 110511187370119) (lf 110511187370119)) (lf 62126769446929) (lf 62127843434513) (lf 16175177937)) (node (lf 30238247673863) (lf 12685107355) (lf 51682885648454) (lf 17114587327)) (node (lf 29140078370853) (lf 35738154827808) (lf 140202833862871) (lf 3244337))) (node (node (node (lf 10000375941) (lf 1736788) (lf 10000375941) (lf 10000375941)) (lf 4094042157) (lf 1695949) (lf 68726792429645)) (node (node (lf 112711552868493) (lf 139652339056726) (lf 112711552868493) (lf 112711552868493)) (lf 8855301943827497320592) (lf 123709085573265) (lf 2056419)) (node (lf 963853893275631750) (lf 68723839311925) (lf 9076798001593970114710) (lf 139654890127552)) (node (lf 125905424130181) (lf 46734143692805) (lf 15101304993) (lf 3195211))) (node (node (node (lf 11208302727) (lf 138549740404776) (lf 11208302727) (lf 11208302727)) (lf 1433647) (lf 15906480325) (lf 62129856897071)) (node (lf 44533509529617) (lf 4026966066) (lf 6107619411) (lf 8389615675)) (node (lf 972861642219094152) (lf 1135012671898730668) (lf 549490837693284378) (lf 3326217)) (node (lf 56628540203047) (lf 125908377182341) (lf 130307497681061) (lf 3342687))) (node (node (node (lf 22541129293829) (lf 131953610063926) (lf 22541129293829) (lf 22541129293829)) (lf 12819226767) (lf 14027448519) (lf 131407143362735)) (node (lf 12013723795) (lf 100617327796375) (lf 121510599237843) (lf 139105067180253)) (node (lf 4362346513) (lf 106115691405495) (lf 1135030266232520916) (lf 3309861)) (node (lf 1035923583082487942) (lf 118211393167559) (lf 56631426072614) (lf 92368640737296)))) (node (node (node (node (lf 1106053) (lf 117657945423896) (lf 1106053) (lf 1106053)) (lf 1044928033423917192) (lf 43985364615176) (lf 132506789159081)) (node (node (lf 110510650499205) (lf 117661971955796) (lf 110510650499205) (lf 110510650499205)) (lf 106114751783081) (lf 53331750395921) (lf 8892402629997261095088)) (node (lf 47832446984199) (lf 12550824091) (lf 119311441748167) (lf 9408965512754617893054)) (node (lf 55528894308389) (lf 12953575601) (lf 1144037465621479630) (lf 3350935))) (node (node (node (lf 13221666949) (lf 1884262) (lf 13221666949) (lf 13221666949)) (lf 7315365933) (lf 1679437) (lf 13429788191944442740780)) (node (node (lf 1216014781417381894) (lf 138553498501216) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 3557187603) (lf 123709085556881) (lf 1859763)) (node (lf 2147688470) (lf 4094074925) (lf 123709622509769) (lf 3162371)) (node (lf 125906229436549) (lf 11953868503918762827780) (lf 194620404039779) (lf 3178833))) (node (node (node (lf 13355835527) (lf 123157382692916) (lf 13355835527) (lf 13355835527)) (lf 4228243495) (lf 8707854109071898083468) (lf 69826438291503)) (node (lf 7674638247921714299016) (lf 103366241173668) (lf 14430150867) (lf 16980599003)) (node (lf 12483518610) (lf 35738356244535) (lf 14967070931) (lf 3162383)) (node (lf 10847144912193109417990) (lf 1630279) (lf 130307497435301) (lf 3309933))) (node (node (node (lf 40134925950981) (lf 116561118134336) (lf 40134925950981) (lf 40134925950981)) (lf 1450033) (lf 14966972615) (lf 1080995317645164718)) (node (lf 117108257235091) (lf 1107989974220161174) (lf 121510599237781) (lf 139104127525053)) (node (lf 53328528744465) (lf 140200686117039) (lf 53332690034775) (lf 3227943)) (node (lf 22542605918217) (lf 118210990497927) (lf 131407143297191) (lf 109960827043856)))) (node (node (node (node (lf 1089541) (lf 131951596797976) (lf 1089541) (lf 1089541)) (lf 483375) (lf 7969930299079227113608) (lf 1080992018976014504)) (node (node (lf 92919001391241) (lf 131955623329876) (lf 92919001391241) (lf 92919001391241)) (lf 106114751766697) (lf 62128917192721) (lf 811091)) (node (lf 100615582834835) (lf 35738222026805) (lf 122609976631495) (lf 17114734817)) (node (lf 10773132750418941878276) (lf 12953559201) (lf 6510329936) (lf 3293509))) (node (node (node (lf 1543577607) (lf 100066832859176) (lf 1543577607) (lf 1543577607)) (lf 15906250925) (lf 7315497029) (lf 139104127590605)) (node (node (lf 113261375783055) (lf 138553766936676) (lf 113261375783055) (lf 113261375783055)) (lf 12550840499) (lf 8855378520966094717072) (lf 17114783959)) (node (lf 88520954929301) (lf 106115557187765) (lf 123709622493337) (lf 3252619)) (node (lf 1368103) (lf 125907840344261) (lf 59930162520133) (lf 3342673))) (node (node (node (lf 7305658333200028598407) (lf 139650057355316) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449600047) (lf 7449747535) (lf 13503584176538181550126)) (node (lf 1204243) (lf 103366241058964) (lf 14430134419) (lf 16846119099)) (node (lf 4093911053) (lf 69823350956079) (lf 9224371956933029675162) (lf 3293463)) (node (lf 100616656707719) (lf 56630687899719) (lf 1062975421309026468) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 126456722931776) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446959) (lf 14966972559) (lf 62129856946257)) (node (lf 117110136316053) (lf 4228358203) (lf 972894631594852500) (lf 69827243663423)) (node (lf 123705863905425) (lf 1144019321196298414) (lf 69825498701903) (lf 3162411)) (node (lf 216195324652584968) (lf 127007486173319) (lf 9076843046387410583718) (lf 125353990062096)))) (node (node (node (node (lf 9463472261) (lf 1474612) (lf 9463472261) (lf 9463472261)) (lf 1532079) (lf 8560262142083443753096) (lf 62129722662957)) (node (node (lf 6198790635083801870468) (lf 125358687682646) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 132504104607913) (lf 123709085573321) (lf 2056439)) (node (lf 118209782161559) (lf 68723570860085) (lf 8191327264458147414166) (lf 16980517057)) (node (lf 95119098552453) (lf 46734412161093) (lf 15101321433) (lf 3227975))) (node (node (node (lf 4764917767) (lf 117659019165736) (lf 4764917767) (lf 4764917767)) (lf 12684992653) (lf 14832771277) (lf 1135039063399170220)) (node (node (lf 44531361882121) (lf 139653412798566) (lf 44531361882121) (lf 44531361882121)) (lf 12550824083) (lf 1728595) (lf 16577650871)) (node (lf 119307817394313) (lf 139101174472885) (lf 1794139) (lf 3326211)) (node (lf 30239321546759) (lf 125907571875973) (lf 59380406698052) (lf 3211615))) (node (node (node (lf 22541666164743) (lf 117659958689846) (lf 22541666164743) (lf 22541666164743)) (lf 16040468655) (lf 7449862223) (lf 140203907735759)) (node (lf 10134659219) (lf 34088551858214) (lf 696402) (lf 8389607532)) (node (lf 1318945) (lf 11732696719620923932726) (lf 123709890928845) (lf 3326235)) (node (lf 127005338427527) (lf 56630687883271) (lf 56631493189671) (lf 3187075))) (node (node (node (lf 84122371432583) (lf 116561655005256) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446957) (lf 53331750412361) (lf 62129789829200)) (node (lf 954862087049461892) (lf 4228341787) (lf 52232641470535) (lf 69827176415294)) (node (lf 123156108083344) (lf 35738221944865) (lf 12913288357932669026382) (lf 3309867)) (node (lf 97318121824421) (lf 1035941177416278150) (lf 128108608659657) (lf 139647641436176))))) (node (node (node (node (node (lf 155653) (lf 105563317338136) (lf 155653) (lf 155653)) (lf 792726454291169416) (lf 43985364631620) (lf 132506789388489)) (node (node (lf 110512261111943) (lf 131954818023496) (lf 110512261111943) (lf 110512261111943)) (lf 91880723694654925561987088) (lf 53331750395977) (lf 16175177905)) (node (lf 47830433718279) (lf 16845873339) (lf 51682885648406) (lf 140204578824415)) (node (lf 24741763391493) (lf 106115691421873) (lf 140202699612375) (lf 3162431))) (node (node (node (lf 11074117765) (lf 1753174) (lf 11074117765) (lf 11074117765)) (lf 7315267629) (lf 1794253) (lf 68726792429613)) (node (node (lf 112711552835717) (lf 125359358771296) (lf 112711552835717) (lf 112711552835717)) (lf 1466419) (lf 123709085556937) (lf 2056403)) (node (lf 963870385950048390) (lf 4362575917) (lf 123709622509781) (lf 139654889996480)) (node (lf 99517413499013) (lf 55530236715013) (lf 8302034753247350751392) (lf 3244363))) (node (node (node (lf 13355786375) (lf 139649252048936) (lf 13355786375) (lf 13355786375)) (lf 3288719399) (lf 13758931085) (lf 69826572574799)) (node (lf 114910844690577) (lf 3557179428) (lf 5839151123) (lf 8523833435)) (node (lf 972865490711134344) (lf 1135011022429913260) (lf 14967087323) (lf 3195149)) (node (lf 56628540137479) (lf 954875284611965060) (lf 130307766132933) (lf 3195235))) (node (node (node (lf 40133315338245) (lf 138550679928886) (lf 40133315338245) (lf 40133315338245)) (lf 16040583343) (lf 14966989007) (lf 140203773255855)) (node (lf 14161207443) (lf 105015642742935) (lf 119311307530389) (lf 139105067180221)) (node (lf 6509830161) (lf 140200686117051) (lf 1135030266232520908) (lf 3326245)) (node (lf 1035927981531652230) (lf 127007486189767) (lf 60480052314150) (lf 98965710602256)))) (node (node (node (node (lf 1204357) (lf 123155503644696) (lf 1204357) (lf 1204357)) (lf 1044931881915957384) (lf 114912455614661) (lf 1080992019110461640)) (node (node (lf 92919001325701) (lf 123159530176596) (lf 92919001325701) (lf 92919001325701)) (lf 97318524493969) (lf 62128917192777) (lf 1007715)) (node (lf 10256632912558071889926) (lf 16845856923) (lf 122610110881991) (lf 17114833137)) (node (lf 55528088969221) (lf 12953575585) (lf 1144037465621446862) (lf 3178821))) (node (node (node (lf 13221798021) (lf 1966192) (lf 13221798021) (lf 13221798021)) (lf 7315234829) (lf 5436448837) (lf 139104396091621)) (node (node (lf 96216999387271) (lf 139653010145376) (lf 96216999387271) (lf 96216999387271)) (lf 3959873587) (lf 132506252353737) (lf 1728691)) (node (lf 1677901832) (lf 68723570810925) (lf 123709622509721) (lf 3187075)) (node (lf 810742502202318980) (lf 11953940561512800755716) (lf 15504023779) (lf 3211601))) (node (node (node (lf 11208417415) (lf 125356405981236) (lf 11208417415) (lf 11208417415)) (lf 3154436111) (lf 1695823) (lf 13503584177088541540430)) (node (lf 7674638256168252850316) (lf 103366241173652) (lf 14698586323) (lf 16980598971)) (node (lf 14631002258) (lf 69823350956091) (lf 16846151899) (lf 3211543)) (node (lf 100617059377319) (lf 47834058006599) (lf 1062977070778040516) (lf 3342701))) (node (node (node (lf 22541666230281) (lf 117660629778496) (lf 22541666230281) (lf 22541666230281)) (lf 35737416622121) (lf 16040714439) (lf 1144046262788145326)) (node (lf 117110136283283) (lf 1107986125593821334) (lf 121510330671253) (lf 1139548160517701820)) (node (lf 53330676293657) (lf 140200551866551) (lf 69825498701915) (lf 3260711)) (node (lf 26940786663433) (lf 127007083520135) (lf 9076870068535266394310) (lf 116557896908816)))) (node (node (node (node (lf 2483101701) (lf 138548666662936) (lf 2483101701) (lf 2483101701)) (lf 163831125229612) (lf 8560226109437932765320) (lf 1941613)) (node (node (lf 110511187435657) (lf 138552693194836) (lf 110511187435657) (lf 110511187435657)) (lf 132503030833321) (lf 101553310987325458780586000) (lf 811059)) (node (lf 118207768879251) (lf 4362575931) (lf 118211661586583) (lf 17114734785)) (node (lf 10773348923201055662084) (lf 12953460897) (lf 6510329888) (lf 3342661))) (node (node (node (lf 2617319431) (lf 105564391079976) (lf 2617319431) (lf 2617319431)) (lf 12684992677) (lf 5167947789) (lf 139104127590573)) (node (node (lf 113261375774854) (lf 139653278580836) (lf 113261375774854) (lf 113261375774854)) (lf 12148170899) (lf 8855446076609906966672) (lf 17114783927)) (node (lf 88520954929289) (lf 139101174472891) (lf 119311307448473) (lf 3260675)) (node (lf 30239724216359) (lf 112713432342661) (lf 59930162520101) (lf 3277139))) (node (node (node (lf 1122313) (lf 105565330604086) (lf 1122313) (lf 1122313)) (lf 4058562945784431820814) (lf 6375989319) (lf 140203907735783)) (node (lf 1812127763) (lf 1499191) (lf 14698569875) (lf 1144052860663316666)) (node (lf 2147696652) (lf 69823216705591) (lf 123709890978005) (lf 3326231)) (node (lf 127005875314855) (lf 47833655336967) (lf 1062977070777794724) (lf 3309935))) (node (node (node (lf 79790579942186610048679940) (lf 131954281152576) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 62125695688721) (lf 16040714383) (lf 62129856946225)) (node (lf 117110136283269) (lf 4094124083) (lf 990909030104334484) (lf 69826438225983)) (node (lf 123708011454617) (lf 1581121) (lf 69825364451415) (lf 3195179)) (node (lf 22542538801160) (lf 127008023044231) (lf 9076870068535266164902) (lf 126453501706256)))) (node (node (node (node (lf 10000343173) (lf 1490998) (lf 10000343173) (lf 10000343173)) (lf 12483674284) (lf 647245) (lf 68727060930637)) (node (node (lf 7379454313395251101828) (lf 126458199326806) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132503030800529) (lf 132505178595529) (lf 2023651)) (node (lf 118209782145171) (lf 8389107771) (lf 9076798002144061571222) (lf 16980385985)) (node (lf 125905692598437) (lf 55530505183301) (lf 15101321377) (lf 3293511))) (node (node (node (lf 4765048839) (lf 123156577386536) (lf 4765048839) (lf 4765048839)) (lf 15906349229) (lf 15906513101) (lf 1957999)) (node (node (lf 26940249612297) (lf 138554572243056) (lf 26940249612297) (lf 26940249612297)) (lf 1482805) (lf 5839167571) (lf 2056315)) (node (lf 720660063086346376) (lf 139101174472877) (lf 6376087635) (lf 3350935)) (node (lf 56628540153895) (lf 125908377247941) (lf 59380406698020) (lf 3277151))) (node (node (node (lf 40133852209159) (lf 123157516910646) (lf 40133852209159) (lf 40133852209159)) (lf 12819226791) (lf 6375989263) (lf 140203907735727)) (node (lf 10403094675) (lf 34088551858198) (lf 5704925252) (lf 68727664902204)) (node (lf 2214797329) (lf 11732696719620923932718) (lf 139103322218709) (lf 3178789)) (node (lf 127005875298439) (lf 12027664488512367419398) (lf 61029808136231) (lf 3219847))) (node (node (node (lf 92918464454791) (lf 117661166649416) (lf 92918464454791) (lf 92918464454791)) (lf 35737416572945) (lf 62127843434569) (lf 62129789829168)) (node (lf 1237015) (lf 8254906427) (lf 52232641470487) (lf 69826371108926)) (node (lf 123158188531864) (lf 35738289143856) (lf 12913288357382577635406) (lf 3326251)) (node (lf 92919941079177) (lf 1035945575865442438) (lf 128108608659625) (lf 1245208))))) (node (node (node (node (node (lf 155655) (lf 109961363914776) (lf 155655) (lf 155655)) (lf 1044931881915957412) (lf 40136872591368) (lf 132506789388457)) (node (node (lf 84122371432581) (lf 138551887888456) (lf 84122371432581) (lf 84122371432581)) (lf 91882494582086001678942224) (lf 62127843418185) (lf 132507057660081)) (node (lf 47832447000599) (lf 12819325083) (lf 47834259308566) (lf 140204578824383)) (node (lf 55528357437477) (lf 12953575613) (lf 140202699579599) (lf 3211583))) (node (node (node (lf 13221601413) (lf 1835104) (lf 13221601413) (lf 13221601413)) (lf 4094009381) (lf 1794255) (lf 13429734148748914294828)) (node (node (lf 112161729937549) (lf 126458870415456) (lf 112161729937549) (lf 112161729937549)) (lf 3691421747) (lf 132505178579145) (lf 2056371)) (node (lf 1253401) (lf 68723839311917) (lf 119311441764553) (lf 139654084690112)) (node (lf 125906229502117) (lf 55531042086981) (lf 1859683) (lf 3293515))) (node (node (node (lf 10134610055) (lf 105565196386356) (lf 10134610055) (lf 10134610055)) (lf 4228259887) (lf 15906611405) (lf 69826572574767)) (node (lf 6493974569610265067656) (lf 4026966052) (lf 6107586579) (lf 8523833403)) (node (lf 972865490711117960) (lf 1135012671898681516) (lf 16846135515) (lf 3293453)) (node (lf 10846928735012546469894) (lf 1026932878649892996) (lf 130307766132901) (lf 3342691))) (node (node (node (lf 22541666164741) (lf 139650191573046) (lf 22541666164741) (lf 22541666164741)) (lf 16040452239) (lf 16040730831) (lf 1144046262788341966)) (node (lf 7748434236364146507923) (lf 855784546461073558) (lf 121510330785941) (lf 16980484285)) (node (lf 6510092321) (lf 106115691372719) (lf 1135030266232471756) (lf 3162407)) (node (lf 1384489) (lf 113812943986823) (lf 128108608413863) (lf 100065222246416)))) (node (node (node (node (lf 1204359) (lf 125354526933016) (lf 1204359) (lf 1204359)) (lf 1044931881915941000) (lf 119310502125765) (lf 1080992019110461608)) (node (node (lf 110511187370117) (lf 125358553464916) (lf 110511187370117) (lf 110511187370117)) (lf 132503030849705) (lf 53331750363153) (lf 1007699)) (node (lf 10256777027746147745798) (lf 9224227824150620029082) (lf 122610110881943) (lf 17114833121)) (node (lf 55528894341157) (lf 106115557105825) (lf 1843297) (lf 3195205))) (node (node (node (lf 7231862348606289805445) (lf 2064508) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686309) (lf 7315529805) (lf 132507057823949)) (node (node (lf 113809185431687) (lf 126459138850916) (lf 113809185431687) (lf 113809185431687)) (lf 3691405331) (lf 123709085524113) (lf 1126035161941164210)) (node (lf 17593863946248) (lf 8389107765) (lf 119311441666201) (lf 3195139)) (node (lf 1026915284316102788) (lf 11953940565911115702276) (lf 15436906723) (lf 3244369))) (node (node (node (lf 13355901063) (lf 126455917625396) (lf 13355901063) (lf 13355901063)) (lf 7449468967) (lf 5436465223) (lf 13503521126143398363182)) (node (lf 7674638256168252850312) (lf 99517749035156) (lf 14295916691) (lf 17114816731)) (node (lf 14631256219) (lf 35738356211759) (lf 14967070875) (lf 3227927)) (node (lf 96218610196615) (lf 56630151028807) (lf 1062977070778040484) (lf 3162479))) (node (node (node (lf 40133852274697) (lf 123158187999296) (lf 40133852274697) (lf 40133852274697)) (lf 62125695688745) (lf 13893165199) (lf 1144045712428351662)) (node (lf 99516071190661) (lf 1107989974220062870) (lf 990910679573217476) (lf 2089087)) (node (lf 53330676293649) (lf 140200551833775) (lf 53332690001999) (lf 3309863)) (node (lf 26940786647049) (lf 127008023109831) (lf 9076870068535266394278) (lf 117657408552976)))) (node (node (node (node (lf 4630585349) (lf 139648178307096) (lf 4630585349) (lf 4630585349)) (lf 1433773) (lf 8560262138234951729288) (lf 68727060930661)) (node (node (lf 110512261177481) (lf 139652204838996) (lf 110512261177481) (lf 110512261177481)) (lf 106114751766673) (lf 101553901283135817486237712) (lf 679987)) (node (lf 100615582834823) (lf 68723839311931) (lf 135804653068439) (lf 17114603713)) (node (lf 10773348927599370608644) (lf 869299194305052832) (lf 53332622835744) (lf 3162439))) (node (node (node (lf 4764803079) (lf 109962437656616) (lf 4764803079) (lf 4764803079)) (lf 11611185293) (lf 486432745389064204) (lf 130307497500845)) (node (node (lf 1187857) (lf 131956831289446) (lf 1187857) (lf 1187857)) (lf 12550856883) (lf 8855446076609906933904) (lf 16577781975)) (node (lf 119307280507017) (lf 139100906021045) (lf 123709622395033) (lf 3293443)) (node (lf 25841275035655) (lf 125908377215173) (lf 55531981545509) (lf 3342675))) (node (node (node (lf 13745036271623) (lf 109963377180726) (lf 13745036271623) (lf 13745036271623)) (lf 11879702695) (lf 7449731143) (lf 132507192058063)) (node (lf 3422740499) (lf 30239992635415) (lf 1744981) (lf 2072701)) (node (lf 4026794010) (lf 69823216672815) (lf 139103322218715) (lf 3244315)) (node (lf 127004935774343) (lf 56629748359175) (lf 1892455) (lf 3342703))) (node (node (node (lf 79791760533807327459983364) (lf 138551351017536) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 35737416605737) (lf 8781650092566125265038) (lf 62129856716849)) (node (lf 810731505810817156) (lf 8254890043) (lf 990910679573102740) (lf 69827176546398)) (node (lf 123708011454609) (lf 35738356260897) (lf 69825364418639) (lf 3244331)) (node (lf 26391030841352) (lf 1035945575865450695) (lf 9076870067985174806694) (lf 131951059927056)))) (node (node (node (node (lf 11074084997) (lf 1572928) (lf 11074084997) (lf 11074084997)) (lf 1417261) (lf 745549) (lf 68727060930605)) (node (node (lf 5167521805) (lf 131955757547606) (lf 5167521805) (lf 5167521805)) (lf 132504104607889) (lf 114912858284177) (lf 2023635)) (node (lf 118209782145159) (lf 35738221977645) (lf 9076770979996205891734) (lf 16175079617)) (node (lf 99517145063557) (lf 42336097181701) (lf 15101305049) (lf 3342663))) (node (node (node (lf 9597689991) (lf 125355600674856) (lf 9597689991) (lf 9597689991)) (lf 15906218125) (lf 14027432077) (lf 69826572574823)) (node (node (lf 44532435656713) (lf 139654083887216) (lf 44532435656713) (lf 44532435656713)) (lf 33538661834789) (lf 6107603027) (lf 8523849851)) (node (lf 7969714099905612644488) (lf 139100905971885) (lf 8255168603) (lf 3178761)) (node (lf 56627600613383) (lf 117111747289221) (lf 55531914428452) (lf 3293535))) (node (node (node (lf 40134925950983) (lf 125356540198966) (lf 40134925950983) (lf 40134925950983)) (lf 11745419407) (lf 7449731087) (lf 140203773452495)) (node (lf 12013707411) (lf 30239925518358) (lf 5704925252) (lf 8389607484)) (node (lf 4362346521) (lf 11732696719620923899950) (lf 139103322218701) (lf 3195173)) (node (lf 819750800968704134) (lf 12027736546106405347334) (lf 60480052543558) (lf 83572547584016))) (node (node (node (lf 110510650499207) (lf 123158724870216) (lf 110510650499207) (lf 110510650499207)) (lf 62126769446953) (lf 62128917192783) (lf 62129789599792)) (node (lf 30238247673875) (lf 4501284810151336230938) (lf 47834326425623) (lf 17114718431)) (node (lf 123158188531856) (lf 35738289143840) (lf 123710025195735) (lf 3178801)) (node (lf 97318121808009) (lf 1646665) (lf 132506789404873) (lf 92369177608216))))) (node (node (node (node (node (lf 141838207991812) (lf 116558433779736) (lf 141838207991812) (lf 141838207991812)) (lf 8560081976655523119240) (lf 43985364631560) (lf 128108474212521)) (node (node (lf 92918464454789) (lf 139651399532616) (lf 92918464454789) (lf 92918464454789)) (lf 91882494649641645491191824) (lf 62128917192781) (lf 16175145137)) (node (lf 47832446984211) (lf 16845889723) (lf 51682885550102) (lf 140203773386943)) (node (lf 29139809902597) (lf 106115691323553) (lf 1144037465621479638) (lf 3277119))) (node (node (node (lf 11074183301) (lf 1867876) (lf 11074183301) (lf 11074183301)) (lf 7315234853) (lf 14631420108) (lf 13429788193594314162220)) (node (node (lf 112161729912964) (lf 131956428636256) (lf 112161729912964) (lf 112161729912964)) (lf 3959857203) (lf 114912724066449) (lf 1859795)) (node (lf 18143619768329) (lf 8389140541) (lf 119311441764505) (lf 138554573062336)) (node (lf 125905692565637) (lf 55531042021381) (lf 6913040483) (lf 3342667))) (node (node (node (lf 11208351879) (lf 109963242962996) (lf 11208351879) (lf 11208351879)) (lf 7449485359) (lf 15906480269) (lf 69826438291535)) (node (lf 7674566190327676371080) (lf 103915996881045) (lf 12470404365078758055954) (lf 17114833147)) (node (lf 1270064576834265106) (lf 1564735) (lf 14832853147) (lf 3326221)) (node (lf 10847144907794660253702) (lf 1026937276964839556) (lf 128108474179749) (lf 3178861))) (node (node (node (lf 40133852209157) (lf 109964048269376) (lf 40133852209157) (lf 40133852209157)) (lf 8781505959783715618958) (lf 14027448463) (lf 1144046262788341934)) (node (lf 99516071190675) (lf 1107989974220161190) (lf 117112149942421) (lf 16980353213)) (node (lf 35736342700049) (lf 140200686117047) (lf 1826911) (lf 3211559)) (node (lf 26940786663461) (lf 127008023060679) (lf 131407143526599) (lf 105562780467216)))) (node (node (node (node (lf 9798992004) (lf 126454038577176) (lf 9798992004) (lf 9798992004)) (lf 385069) (lf 8560262142083443769540) (lf 1080992019110232232)) (node (node (lf 110512261111941) (lf 126458065109076) (lf 110512261111941) (lf 110512261111941)) (lf 106114751783057) (lf 62127843385361) (lf 1007667)) (node (lf 10256777044238822162438) (lf 1548349) (lf 119311441649815) (lf 17114833089)) (node (lf 55528894275589) (lf 12953559217) (lf 53332689952801) (lf 3227973))) (node (node (node (lf 1105927) (lf 2080894) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 5436448781) (lf 132507057823917)) (node (node (lf 113811198713999) (lf 131956697071716) (lf 113811198713999) (lf 113811198713999)) (lf 12282405043) (lf 132505178546321) (lf 17114783975)) (node (lf 2147688456) (lf 8389107757) (lf 123709622493385) (lf 3227907)) (node (lf 1026919682631049348) (lf 117111747322053) (lf 1876069) (lf 3293521))) (node (node (node (lf 13356032135) (lf 131953475846196) (lf 13356032135) (lf 13356032135)) (lf 4228243471) (lf 6376005711) (lf 13503584177088541343790)) (node (lf 7674638256168252833928) (lf 846776247694688404) (lf 14698602707) (lf 17114816699)) (node (lf 4093911067) (lf 69823350956087) (lf 16846119067) (lf 3277079)) (node (lf 127005338443943) (lf 43435608825863) (lf 1044961022799544484) (lf 3211631))) (node (node (node (lf 40134926016521) (lf 125357211287616) (lf 40134926016521) (lf 40134926016521)) (lf 35737416622097) (lf 16040845519) (lf 1974385)) (node (lf 117108257235077) (lf 9076653868811560468630) (lf 990910679573217428) (lf 69827243663455)) (node (lf 106113677861009) (lf 1144019871287689390) (lf 69825498701911) (lf 3326247)) (node (lf 26391030841380) (lf 118211393151111) (lf 8781695141208057757862) (lf 123154966773776)))) (node (node (node (node (lf 4630814725) (lf 1376296) (lf 4630814725) (lf 4630814725)) (lf 1532077) (lf 8560262142083443769480) (lf 62129722662989)) (node (node (lf 110512261243017) (lf 123159664394326) (lf 110512261243017) (lf 110512261243017)) (lf 106114751733905) (lf 101553901350691461298487312) (lf 67076786634802)) (node (lf 118207768879239) (lf 4094124085) (lf 9076798002144061571270) (lf 16980517089)) (node (lf 99517413531813) (lf 1613893) (lf 6510215200) (lf 3211591))) (node (node (node (lf 2617434119) (lf 116559507521576) (lf 2617434119) (lf 2617434119)) (lf 15906218149) (lf 14027432133) (lf 1080994217999302828)) (node (node (lf 26939175837705) (lf 138553901154406) (lf 26939175837705) (lf 26939175837705)) (lf 12282388627) (lf 8855446076609772716176) (lf 16577781943)) (node (lf 119307280490633) (lf 106115557138605) (lf 1008925627771322520) (lf 3318163)) (node (lf 56628003282983) (lf 117111478853765) (lf 59930162274341) (lf 3162463))) (node (node (node (lf 22541129293831) (lf 116560447045686) (lf 22541129293831) (lf 22541129293831)) (lf 12819243183) (lf 5302181903) (lf 132507192058031)) (node (lf 5570224147) (lf 34638307581975) (lf 5704925252) (lf 68727732019261)) (node (lf 4026744844) (lf 11732417495893935570990) (lf 139103053766869) (lf 3277083)) (node (lf 127005875364007) (lf 56630687948871) (lf 61029808365639) (lf 3252619))) (node (node (node (lf 79791760605864921497911300) (lf 139650862661696) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62125695672361) (lf 1712209) (lf 62129722499121)) (node (lf 954846693886673028) (lf 4228341811) (lf 1761367) (lf 69827176546366)) (node (lf 105563922038928) (lf 35738356162593) (lf 12913153249393756520526) (lf 3260715)) (node (lf 26391030824968) (lf 963883583378350214) (lf 132506789404901) (lf 138548129792016)))) (node (node (node (node (lf 13221568645) (lf 1638472) (lf 13221568645) (lf 13221568645)) (lf 3288703013) (lf 181425459019852) (lf 62129722466349)) (node (node (lf 9887797121270329483268) (lf 138552827412566) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8855301943827497320616) (lf 132506252353743) (lf 2023603)) (node (lf 819738705199775878) (lf 4362575925) (lf 9076798002144061472918) (lf 139654890127584)) (node (lf 125906229469349) (lf 55531042054213) (lf 15101305041) (lf 3162443))) (node (node (node (lf 10134560903) (lf 131952670539816) (lf 10134560903) (lf 10134560903)) (lf 8707709976289488437388) (lf 14832738501) (lf 62129856897103)) (node (node (lf 44533509398537) (lf 139654889193596) (lf 44533509398537) (lf 44533509398537)) (lf 32988906012708) (lf 5704933395) (lf 8389615707)) (node (lf 972865490711134356) (lf 1135012671898730676) (lf 6376087579) (lf 3211529)) (node (lf 30239724199943) (lf 125907840311429) (lf 59380406452260) (lf 3318163))) (node (node (node (lf 13745036271621) (lf 126456051843126) (lf 13745036271621) (lf 13745036271621)) (lf 16040452263) (lf 4058707078566841466894) (lf 140203773452463)) (node (lf 14161191059) (lf 34088551759894) (lf 696388) (lf 8389492796)) (node (lf 6509830169) (lf 11732696719070832541742) (lf 139103053717709) (lf 3227941)) (node (lf 1035927981531660455) (lf 12027736550504854511622) (lf 60480052543526) (lf 1179664))) (node (node (node (lf 92919001325703) (lf 125357748158536) (lf 92919001325703) (lf 92919001325703)) (lf 62125695639569) (lf 53331750412305) (lf 62129655382064)) (node (lf 47830433718291) (lf 12819341499) (lf 52232641372183) (lf 17114718399)) (node (lf 1351717) (lf 35738289045536) (lf 123710025162959) (lf 3211569)) (node (lf 128104984289445) (lf 44535120453641) (lf 132506789404841) (lf 98966247473176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbb2460c3d10a01 0x109a172c2e50d3e 0xabc17442ed8b06 0x231635e86f89187) (w 0x1b64463c68d09ad 0xd8c1b4821a9193 0xda634686f886c7 0x145a465c2a50581)) (q (w 0xb72466c6b10b0a 0x141a467c5e10d26 0x19400348d187a2 0x6cc16c48d380b2) (w 0x1dd40c9821306aa 0x1cbc39587310eb6 0x17b246ac0070e52 0x4a246bc69f0d52))) (q (q (w 0x18f437b48d9820a 0x67c0cb863691b7 0x1aac2738441059e 0x29c05680c891bb) (w 0x1a3c16d40ad884e 0x238634a850291bf 0x146a471c2a505b5 0x1af436e48e58d62)) (q (w 0x146434e851e91cf 0x147e2bf83e10a33 0x3cc474c3b709e1 0x23b618f82c091d7) (w 0x17723b5c7d10ed5 0x3c427748ef8b4e 0x23ce3ed87a091e3 0x50c47ac1731049)))) (q (q (q (w 0x21f4299888a91ef 0x14d4298887891f3 0x14b444b48f991f2 0x14d443d48fb90fa) (w 0x21b247dc8fb0a56 0x5cc40e48fd91ee 0x14247ec14311fa 0x1a442de48ff87d2)) (q (w 0x240e30385ca9203 0x1472482c3e70be1 0x1af437a490787ce 0x242e15282c29213) (w 0x1404486c68d0de9 0x24461d784ec921f 0x1462489c6bd0ded 0xd3c37c491587d2))) (q (q (w 0x24660cb821a922f 0x43248dc69f0595 0xa4410d491d8e96 0x2486009890a923f) (w 0x92e127824b05b1 0x211a127c34706fd 0x1d42491c87901e2 0x3c444a47378e6e)) (q (w 0x3c4448475190a2 0x1efc3d24925909e 0x249e109841f0ef2 0xbaa494c65b0435) (w 0xacc165492b83a2 0x1174487492d81d6 0xfa4007445788ae 0x243e1a382e888bb))))) (q (q (q (q (w 0x1dee109873b0ef5 0xba2497c4c909dd 0x1a4c2de49318d66 0x1d363eb874c9267) (w 0x24d620a8437082d 0x86a3a9c73b0ea5 0xd3c1bf4937845a 0x24ee15b800e9273)) (q (w 0x86a49ec1cb05c9 0xa64106493f86d6 0x250e2d385bc9283 0x1be248ac57d1229) (w 0x1aac17549458d86 0x1acc17549478d3a 0x252e34a84da9293 0x1bea3bcc7790425))) (q (q (w 0x754105494d8c7a 0x18f42ee494f8c02 0x8324a9c5a712a3 0x3a4aac291032e) (w 0xbaa4abc1170226 0x44400749598d72 0xa64105495b822a 0x624162495d8c12)) (q (w 0x258630a86de92bf 0x10624b1c5450d59 0x50a4b2c47700a6 0xd3c16c49678126) (w 0x25ae1da85ce92d3 0xb02368c6d10d59 0x23cc3e7496d8d2a 0x25c6326896f883e)))) (q (q (q (w 0x25a44b9c68f122d 0x1f724bbc56f12eb 0x1f5c397497980de 0x25f6003877512f7) (w 0x172c2e782370c71 0xcd419e821a92ff 0x1c4bd87a29303 0xa9415f497b883e)) (q (w 0x26163eb87a29307 0x14024c3c68b0b75 0x21c10649898ade 0x263631885ca9317) (w 0xae615c86cb0d59 0x16f24c7c2a505b1 0x1cec39c49918312 0x1cee15980e48e73))) (q (q (w 0x264e26b86910b71 0x7ba4cac2b50d59 0xad410d49978312 0x266e35e86d89333) (w 0x1ab24cec34f131d 0xe7c433499f8d92 0x185443049a190de 0x122c2cb49a390ba)) (q (w 0x269e367821a934b 0x1b6a4d4c1050a0d 0x9a41c049ab8c3a 0x26be33986da935b) (w 0x135a4d8c0fb0259 0x1cbc00349b3873e 0x1a5426c49b58e62 0x4b24dcc2c3136f)))))) (q (q (q (q (q (w 0x133c36849bb80d6 0x26f603884048da3 0x1f524dfc3210db9 0x3ec09449c18ef6) (w 0x271621886d89387 0x271e0eb899905d1 0x1ab24e4c2af0591 0x86c4e382b5060e)) (q (w 0x73c10d49cb83ae 0xe541a386f6939b 0x101a4e7c2690ce6 0x274e03889d18916) (w 0x27561d383a110fd 0xb024bec97d0425 0x26fc19089d78d1e 0x27662458402937f))) (q (q (w 0xb623bac7750425 0x1a3436c49db8d26 0x1a2c2dc49dd89b2 0x1e8e3d1841e93bf) (w 0x1b724f0c3310435 0x279626b89e38d1a 0x265a4f3c39f0805 0x8cc16549e984fa)) (q (w 0x122c24887e893d7 0x1c403687e093db 0x1cc439788d28fc3 0x1cc631985cc8e5f) (w 0x1a469c68f0df1 0x164a394c72b0e52 0x3ec283472b82be 0x27c62b3859293df)))) (q (q (q (w 0xc324f9c1010259 0x19c09749f5856a 0x27e615282dc93ef 0x27ee282869505b9) (w 0x14124fec3c10b9d 0x185436c49ff8d2a 0x280e0c481f29403 0x1b72502c5670a35)) (q (w 0xba2503c2c10d1e 0x1c440b4a098546 0x1c45014a0b903e 0x20e42b788429407) (w 0x133415b86ac941b 0x284619682c0941f 0x1ab2509c4c90a35 0x1ee2184c30b0612))) (q (q (w 0x15ec185c41f11e6 0x285604b814491e7 0x20ac50bc615104d 0x286e245882a9433) (w 0xd124f0c33713c1 0x13d219fc33f042e 0x184c2e64345872e 0x287e26484f0943b)) (q (w 0x2886193815d0701 0x16ea511c15906f9 0x2ca512c2c30d26 0x1c40fa425d84ba) (w 0x28a634885dc944f 0x36407b4a2b8a0a 0x28be31e86f4945b 0x28c610a821706dd))))) (q (q (q (q (w 0x28ce1b083650435 0x28d600580090241 0x145a51bc65f0435 0x15f428b4a398afe) (w 0x134428e4a3b899e 0x136a51ec6b90236 0x1fa2480c39f1202 0x177a51fc07100d6)) (q (w 0x1f6c3c64a418b4e 0x6b4164478d8f56 0xbaa521c2170562 0xb42522c04d009e) (w 0x11ac3354a4782fe 0x191c32489269493 0x293634885e09497 0x782527c5ab0bd9))) (q (q (w 0x1040a14a5184b6 0xba45228a5094a7 0x294608c851d05d6 0x174252ac68b0bb9) (w 0xcb44734a57858e 0x296e30a86da94b3 0x18ec52ec3c90be9 0x298607d82ea94bf)) (q (w 0x6c09f4a638362 0x1342fa4a658286 0x6c41e485f094cf 0x169c1e885e094d3) (w 0x29b6526850494d7 0x29be359836705cd 0xb42538c5231425 0x1402539c01b003a)))) (q (q (q (w 0x772526c3d1149a 0x29d612d82e30096 0x24da53bc3d10a09 0x10c2f8493784ae) (w 0x29ee07884f094f3 0xb2253ec63d1211 0x1aa41664a7f8d52 0x2a0e2648a7a9503)) (q (w 0x1a542c447014d 0x15f428c47398e72 0x2a262c08518950f 0x17dc545c6b50be1) (w 0x1bc2044a8d8b56 0x2a46247867e951f 0x2782549c1db05d5 0x9fc3fc4a9586ca))) (q (q (w 0xf442f14a97917a 0x2a6e17f836e9533 0xd0249fc36d127d 0x6a41664a9d8432) (w 0x2a8612f82e6953f 0xabc461825b05d5 0x2a9635b88c29547 0x2a6e4618aa31535)) (q (w 0xb32553c3eb082d 0x160447249eb93d6 0x2c00481229553 0x2ab61a382e49557) (w 0x18f433d4aaf8362 0x291e1878a469563 0x2ace13e827b0fe9 0x230a55ac32711cd))))))) (q (q (q (q (q (q (w 0x169c2f04ab7927e 0x2aee35d86ea9573 0x2a6e1578a9b0595 0x230a55bc6b3156d) (w 0x6b255ec3670d66 0xb342788abf876a 0x12ac2fe84169583 0x10402380c49587)) (q (w 0x220c13f87e8958b 0x3400480f6958f 0x2b2e24787dc9593 0x86a566c55b09dd) (w 0xd0a199c33b0666 0x17aa19dc2150432 0x7c27843438b56 0x2b0e1f58ac2959f))) (q (q (w 0x22da568c32710c5 0xc9c4424ad3864e 0x107c4c2878e95ab 0x22141cf88b0930b) (w 0xabc159812295af 0x8c11a81ac95b3 0x11e023825c95b7 0x2a0a12ec5290a3d)) (q (w 0x20c4a7451f8a4e 0x271e35b89c6929f 0x272a22bc57508ad 0x1cd400349cb8d6e) (w 0x1cb639680068e6b 0x84a003c733000d 0x1dcc10947338ee2 0x84e3bb82128ee3)))) (q (q (q (w 0x107a3b9c79f083d 0x1e9420f47778f42 0x107e3d3841e8f3f 0x131a3d0c7b3098d) (w 0x1f142d444c78f6a 0x16a63e185a88f4b 0x1d223c1c7d90f05 0x1f643b247498fb2)) (q (w 0x1e563ec87948ecb 0x1f323d3c7d90f6d 0x1f6439947b38fb2 0x1dce3ec87728e67) (w 0x1d723a1c7db0e85 0x1f6c396475d8fb6 0x1dc63ed87708e5b 0x16a23bbc7db0eed))) (q (q (w 0x1f5c3af45a98fb6 0x1da63eb87688ebf 0x1e623c7c7d70f1d 0x1f4400347998fae) (w 0x84e3e88212800f 0x1e423a2c7bf0e89 0x1efc3cd47918f7e 0x1ebe3df87ae8f37)) (q (w 0x1cd23dac7bf0f79 0x1efc3cf47358f7e 0x1d8e3c487628f3f 0x1dba3acc7890eb1) (w 0x1e243a0476f8f12 0x1d1e3c487468e83 0x29423c4c9c705c9 0x2405647b78d72))))) (q (q (q (q (w 0x1ef634982c2815b 0x17423dfc1891449 0x16fa3e1c6df0c26 0x20456147c58312) (w 0x13341db800e8f9b 0x1f462ad84ef09ea 0x1f5e15482a712f9 0x1f6616282c1030e)) (q (w 0x12ac30183b50831 0x12ac1dc84188fb7 0xc7c1c049c78c06 0x294635b85f0944b) (w 0x95c1504a8383a6 0x67c15982cc8543 0x2b7649f89309587 0x3a456fc0ef001d))) (q (q (w 0xa0430a8a9095c3 0x12ac30484169523 0x130c1e989b495c7 0x2132572c5030a0e) (w 0xdfa426c84f0c7a 0x4540074ae78502 0x2bae0ce82cc95d3 0x13340074aed855e)) (q (w 0x1ac0fb4aef91e2 0x62415f4af184fe 0x2bd652d868f15e7 0x1ae408e8ac505d5) (w 0x2bde0b589a4958b 0x2be612b82610189 0xac457dc0270591 0x1a2c36c4a439486)))) (q (q (q (w 0x12f44bd4afd8b76 0x122c2044aff897e 0x2c0e24385969603 0x2bfa582c2370c6d) (w 0x159c2904b0780b2 0x2c2e4a582c09613 0x2c360db81bd12f9 0xb9c0bf81b103dd)) (q (w 0xb2a587c2af1392 0x86a521c2b11486 0x26d2588c295051e 0xd1c1ca4b1381fa) (w 0x18f40dd85de962b 0x6143bc4b178b4e 0xd5416b835303de 0x25162b589449633))) (q (q (w 0x2c6e23e8487083d 0x19fc2b88617083d 0x2c644a28b1b0b2a 0x16407e87390e6a) (w 0x2c76097812900ca 0x4aa58fc6c30a81 0x1642590c1f505ae 0x1b0c37a4b238de6)) (q (w 0x2c9e30b8678964b 0x2c92594c6a30a39 0x2c9633a8b1b0ad6 0x2c6c37b86c50ef5) (w 0x2902595c9450cea 0x1d3c0874b2d8376 0x1e141af4b2f800e 0x2cc6178835f8ee2)))))) (q (q (q (q (q (w 0x2cce09682d703e9 0x2cd633e86f30b29 0x136259bc27d0701 0x2ce623e848715fe) (w 0x16459c8b230cf9 0x3a590cb2100ca 0x2c443f24b23805e 0x2ce435c8b0e9673)) (q (w 0x5a452183951642 0x2c3e1a381e502b2 0x16407e87351631 0x2c66599812900ca) (w 0x4bc26c8065160d 0x2cd4583c47d090e 0x20ba587c821161e 0x2c3e5878b218e1e))) (q (q (w 0x2cd63cf87c90c51 0x136259cc43109bd 0x3f40944b3b897a 0x2cfe58d8596967b) (w 0x3f45a0c2ad05b5 0x1bbc2d886969687 0x209c2ca867f0cfa 0x35458380d709b6)) (q (w 0x19402c87390252 0x57c4a28b3f025e 0x1dd206bc821161e 0x35c41745b18366) (w 0x164a06bc8230e1e 0x298c0944b0f8ad6 0x8441ae4a6383de 0xd9c417435986b2)))) (q (q (q (w 0x1a5416d435d9036 0x2d1e0b5881c968b 0x2d1c583cb070b2d 0x29a06bc82101ae) (w 0x2c744134b498886 0x62c1d44b1d905e 0x298a5a5c5b90b76 0x1ae415789c902fe)) (q (w 0x298c58e881a94c7 0xe0258ec70f02be 0x159c37c4b4d8646 0x19bc2c68724969f) (w 0x3cc0074b51963a 0x2ccc397877496a7 0xc8c1bf8349069a 0x1cbe40e8b3d0702))) (q (q (w 0x2d561f389c30a39 0x149415786ad0b5a 0x1ac4264886710a6 0x16b41f3841096af) (w 0xb3c37586ad09d6 0x14c30982af0a4a 0x19ec40d881f02fe 0x92412881ef03ea)) (q (w 0x122c23b84c91662 0xe04191837f0b2e 0x1bb458e872f16ae 0x1b1c2cb848b0d62) (w 0x35e06b815f16a2 0x208a397c1bb0bc1 0xf9420840d781ae 0x2332598c427163b))))) (q (q (q (q (w 0x157c4884b5187c2 0x7dc2db867e96af 0x2d66038848b0812 0x57c18783811039) (w 0xb6206bc0d70672 0x2b140074b5b8d1e 0x2d7e13e881c96bb 0x2c1e0af8b071041)) (q (w 0x4b2589c1011625 0x3ac5ae4b6180e2 0x27241658adb004e 0x79440d87df055e) (w 0x4ba5aec27f04d2 0x7b42df4b6380e2 0xd4c3bd4b65825e 0x9b42cb8b251656))) (q (q (w 0x2d5445c4b6784ee 0x22cc4438b2d0a4a 0x22e25aac4c90e1e 0x1ac435a88b3165a) (w 0x19d62cb867516aa 0x2d565b18b5d16ce 0x16542b389c30a35 0x2d545af4b5d8992)) (q (w 0x57c58380d71046 0x149435c8b5c96ab 0x5525aec81f1036 0x2cac3bd82f105f2) (w 0x9dc1368b5d164a 0x3a0aacb6716c6 0x146c01380eb023a 0xabc29282c90596)))) (q (q (q (w 0x132443288870d72 0x2d8c5af89f10e1e 0x19d40bd42f982aa 0x4945b1815505f2) (w 0x57c5aa88230b1a 0x2d7a0aacb0701ae 0x35e06b81550672 0x296a0aac6150b71)) (q (w 0x1dec58d417b8d7a 0x1b642cb86bf05ea 0xd9c38f42f58dbe 0x185457e42f9872a) (w 0x2c1e30a89dc8ceb 0x35c410882d104e 0xd6c1098786964b 0x2d2a1adc2f10427))) (q (q (w 0x1b6434586bf130a 0x2d6433f847d090e 0x14942774b2b8c2a 0x18540af82f49697) (w 0xbd6416827704da 0x239c36e86bf11e5 0x35c17a882696ab 0x2d6636086dc85eb)) (q (w 0x1cd43b04b5d8636 0x2cae595882696bf 0xd8c5b3c6b10e11 0xbd4595882c96d3) (w 0x35e06b8b2509aa 0xbd632081b70bbd 0x2c9612282470ded 0x1bea595c7191055)))))))) (q (q (q (q (q (q (q (w 0x1eaa5b5c245048e 0x2dbe24a8b6d8eee 0x189a5b8c06b025d 0x88c5b9c7730f8e) (w 0x90c5ad8b2496eb 0x1ccc3be4b5b848a 0x145a5bcc28716ef 0x189a5bdc6b507ce)) (q (w 0x10b45b246278446 0xf842134b658856 0x2dfe39c879296fb 0xabc1654b818752) (w 0x1324292851a9707 0xff45b28b6e970b 0x2d96227856b16e2 0x20bc5c3c70b1055))) (q (q (w 0x2e2e032812e9713 0x2e3639687b90af5 0x165c06b8b651711 0x4ba5b2c15f0b26) (w 0x57c5b281e51416 0x2d9634985e09417 0x2e2608e811b001d 0x13242928b8511d6)) (q (w 0x282e505882c971f 0x249a5c8c24505b1 0x15ac2cb844f0636 0x18844738221164a) (w 0x1b7a5c9c6bd0db2 0x188e3118b958442 0x2e5e31083a51325 0x2de25ccc31516b1)))) (q (q (q (w 0x2e1442b4b9b96ba 0x27c0a94b9d90aa 0x19424a87ab0e86 0x23cc29f812f00e2) (w 0x1b623a1c597089e 0x2e7e310842b13be 0x165c5cf86230e85 0x1e3424a474382be)) (q (w 0x16ce2d986969743 0x57c5c98b710e85 0x1d0e3958a0b01ae 0x2902505c0390bc1) (w 0x16ea5c9c2470486 0xe9457f4ba38b4e 0xb425d2c4d909be 0x11642ee4ba793c2))) (q (q (w 0xce45c14ba988a6 0x282e01b8a0a9757 0xea23c0c9b50f01 0xd1c16c4bad8856) (w 0x17f41f38a8a975f 0x2a2e45e88871172 0x27225d8c5a70b71 0xd5c37b4bb38672)) (q (w 0x2d2e2648b4a976b 0x189e313877b0f95 0xd2c5dbc6c50df1 0x1c2c38788729773) (w 0x21dc38c88bc9777 0x1c4c45f4bbb9776 0x2eee5dd88bb10ea 0x17f45dec3e70bd5))))) (q (q (q (q (w 0x13242794bbf8ca6 0x2f0e189837c9783 0x1bd25e2c071080d 0x2f1e2b8859508a2) (w 0x3a5e4c9df0db5 0x1644f94bcb8056 0x1d0e3a18826979b 0x1c9a5cac2231729)) (q (w 0x7da5e7c7090ca6 0x22125e8c18b00ca 0x2e3e35c8893171e 0x2f4e2648525120d) (w 0x230a5eac1e905b9 0x194c2f94bd78d72 0xd1c37c4bd98d62 0x2f76027852097b7))) (q (q (w 0x2e725efc5670a31 0x15ac07e88650d62 0x3ec2b387770e5a 0x7d419785b0973b) (w 0x1eb424a806b16aa 0x113c5e68b3d136a 0x16c65ae85970b26 0x2d56215842d1325)) (q (w 0x1ac4da87ad0929 0x136409784bf00b2 0x165c2c9844f16aa 0x2f7a3d6c0d71716) (w 0x2f8607d8bdf8792 0x14dc09684050b26 0x1eb41fe8071073e 0x1eb626a858d024a)))) (q (q (q (w 0x2e865d6842b1741 0x27c24a87470f61 0x1c3ab442f885e 0x54c069853f028e) (w 0x1ac1918129085e 0xdfc178812f00b2 0x164c2278bd10702 0x1d0c06b881d0b2e)) (q (w 0x1afc2bd442f96c6 0x2f622bdc8e70dba 0x1bdc54585fd07ce 0x169440f886110be) (w 0x6dc12681b30dae 0x2bf42de81b10492 0x2c3c3bb46d783de 0x165c22785b106b2))) (q (q (w 0x2c3c3b945b18b26 0x2ae42d882530c96 0xcbc3b886d703d2 0x15ec1878a6316ba) (w 0x1e9c3d980a907b6 0x1ea43c187490f2a 0x1ac5d084950f56 0x164c2278bd100b2)) (q (w 0x4bc2cb8b9f06e6 0x1eac5ce81288153 0x2e322bdc44f092a 0xb7416c80fd1632) (w 0x16e42df869303d2 0x1642bd841d085a 0x2f44227806b1742 0x16c6531881b0af7)))))) (q (q (q (q (q (w 0xce45c7857b10c5 0x1bda2bdc5670b62 0x15ec09745b18d8a 0x2d8c2cb85930152) (w 0x2a63a180d7085e 0x158a06bc5a50b79 0x2a2217c4f1087e 0x111421340a98f5a)) (q (w 0x209c0af80a88af7 0x10ac21688c88153 0x1e7c3e486248c97 0x19323a1c2290daf) (w 0x1afc36e47498faa 0x9ac13a87788eaf 0x1e9e1a8837e8f07 0x1ea632b81d70bd9))) (q (q (w 0x1c22054c0a91045 0x27ac56047ad8d42 0x298e47582b301d6 0x1ae41f4811d0a39) (w 0x2b0626485209517 0x1baa58cc4bd09ad 0x25cc16d4b8d8d96 0x2e3e1d1840492e7)) (q (w 0x1b625cec1bb03e5 0x11542f04ba18c42 0x2f660dd85a7165a 0x2dee29284c916f5) (w 0x105a5f1c3c90a31 0x2f9e2fe8be587ce 0x13bc278843f0789 0x2fae00580eb17d3)))) (q (q (q (w 0x10125f6c44f0b25 0x15ac3cf4bef872e 0x15ac3d14bf18ae2 0x18ec37d4bf38ae2) (w 0x2fde30a867e97eb 0x165a5fcc46b0e11 0x12342ca44898912 0x1fae24687ea97f7)) (q (w 0x14825fec6a50599 0x17c25ffc0fb0792 0x264a600c5210d4e 0x10ac2dc4c038c2a) (w 0x301e26488ea980b 0xe02604c6bf0db1 0xf9c28c4c0b864a 0x24d41e38414981b))) (q (q (w 0x2d4e0758b52981f 0x7724b9c34f12e5 0x30462f885eb04be 0x304e03e84af082d) (w 0x305620b89350965 0x305e20b801f081d 0x13c260cc3c7081d 0x2bec1654c1b81d6)) (q (w 0x30760dd81ee95f7 0xb7a60fc03f0821 0x1042610c51901f6 0x22604483b3094e) (w 0x14621d9c63d1051 0x3a611c3e9023a 0x11943354c2589a2 0x100c2298594984f))))) (q (q (q (q (w 0x2e4c1bf4c2988f2 0xe6c31085b89857 0x30be22083c4985b 0xf6a5d4cba90b29) (w 0x1e443e44c318076 0x165a619c6250756 0x14c1034bed97da 0xd340e082d8986b)) (q (w 0x30e60e182dc986f 0x1de43ba87351626 0x114422685dc9877 0x193a5d4cba9187b) (w 0x72c1734c3f8f9e 0x310e2c185169883 0x2efa622c2270321 0xe9c26f4bbf8d62))) (q (q (w 0x1c2431d85de988f 0x312636e86bb0d16 0xfe2625c3210db5 0x154c2134c4d88d6) (w 0x15942118560989f 0x1ccc3e386248ac3 0x2fee0b48bfa8acb 0x29a628c109038d)) (q (w 0x6606580cd0032 0xdf2629c1650b25 0x3ec1724c55869e 0xfea62cc1b118af) (w 0x2040074c5b88d2 0x234076814498bb 0x31862ad84f498bf 0x2a4a631c39f09bd)))) (q (q (q (w 0xe7c2024a938d6e 0x15fc02183f898cb 0x29e2633c51b0a3a 0x1040a04a798082) (w 0x46428d4c6985d6 0x31b6245859498d7 0x31be08c89470a39 0x3a638c4910b2d)) (q (w 0x11a41fc4c738566 0x147463bc51b18eb 0x18fc1e685dc98f3 0x31f60e08a4098f7) (w 0x51263fc3d10805 0xb42640c13f007e 0xac0a28c838722 0xedc55f4c85803e))) (q (q (w 0x1ca43c583aa957f 0x32264f581ac990f 0x5642c94c8b859a 0x323e3098ab0991b) (w 0x1732648c30f11cd 0x1642649c62f034a 0x16ac2e64c958916 0x2a861318aa0992f)) (q (w 0x13d264cc4c90a39 0x12c0f04c9b957e 0x327e32186f4993b 0x328607f81030e71) (w 0x328e3d1841f15ca 0xf2c22bc45708bd 0x1d7c3d1445f8c86 0x329e1cb84ec994b))))))) (q (q (q (q (q (q (w 0x16f2654c4c909d9 0xed42764cab873e 0x14bc64d4cad8a5e 0x32be1b089369937) (w 0x2722658c25503c1 0x47464c4caf995e 0xc945ca83809967 0x32de29d84d8996b)) (q (w 0x1ab265cc1050a09 0xa42774cbb8b56 0x57c2cb4cbd89da 0xb2c1598bca997f) (w 0x57c0944cc185a2 0x33160b581289987 0x1bda663ccc109e5 0x14c447849af935e))) (q (q (w 0x332e1f185ea9993 0x168a666c6af0cba 0x2ef2667c57f0932 0xa944764cd18d6a) (w 0x335635a851c99a7 0x50266bc2370355 0x1ad44834cd9812e 0x336e0cf82d0920f)) (q (w 0x306266ec3b509e1 0x16ac4b54c19982e 0x33861da85d299bf 0x1472671c6310dd5) (w 0x164a672c51b08d2 0x10fc2784ce782d6 0x10bc2774ce989de 0x23361f688cc885f)))) (q (q (q (w 0x245a675c27b06fd 0x156427a49178d7a 0x145c026851a99db 0x33c6220863699df) (w 0x232a679c3ef0a31 0x18ac2e64cf58642 0x33e6025851c99ef 0x82a67dc56f122d)) (q (w 0x14945ab4cfd80fe 0x6c416f4cff8992 0x340e1f584149a03 0x341634c86a319dd) (w 0xc9c683c15d06f9 0x128c1d884109a13 0x343631e89129a17 0x3c4687c3b509e9))) (q (q (w 0xacc26880e49a23 0x109a689c11301ce 0xe0248ac25d122a 0x45c6794d1582c2) (w 0x271a68bc57f19e7 0x342c48a49c7811a 0x2456040811707d2 0x173a685c4cd19b9)) (q (w 0xd3c1bd4d198b56 0x347604684109a37 0x347e35a83e70be5 0xb6a690c3251355) (w 0x34961528d23869e 0x349e140848f0cf9 0x33ba694c23b0c71 0x9f433e4d2b899e))))) (q (q (q (q (w 0x34be19082be9a5b 0x165a698c4d1120d 0x103a4b2c12f12ca 0xf8424d8603076a) (w 0x34d60b2837c9a67 0x20469bc4630821 0x145a69cc1170a32 0x10942a18d3b87f2)) (q (w 0x344269ecce90ac6 0x149c4974d118a66 0xed4654492f81e2 0x34fe267851a9953) (w 0x1a9c2e54d418ace 0x173c66b85ca9a87 0xc7c1be4cd78d4e 0x351e0748d0a9a8b))) (q (q (w 0x4546a4c0810285 0x31a608a8c689a97 0x193a6a6c6b905dd 0x6c42f04d4f849a) (w 0x354e1b382e49aa3 0xbaa6aac55b09d9 0x3c41664d5783a6 0x7c01481409ab3)) (q (w 0x1040218c6e9ab7 0x108c2c44d5d8d72 0x284e35c8a129abf 0xb326b0c5670b45) (w 0x39c1664d63855e 0x25c0a14d65833e 0x35a63b481c89acf 0x358a6b5c2350355)))) (q (q (q (w 0x238416e4d6d833e 0x39c076800e9adf 0x146c1f98c249ae3 0x19aa612c6b50a32) (w 0xac41644d7384b2 0xa2448f4d75833e 0x35de35b82e6923f 0x1064235804307f5)) (q (w 0x1abc2f54d79881e 0x17bc35a83f69af7 0x1ad45e94d7d8bda 0x265635b899497a7) (w 0x35fe1a98355124d 0x17742f0824d0389 0x360e2d58a829b03 0x1cea6c2c16b0ff5))) (q (q (w 0x18a239dc4cd01d6 0x109a6c3c1890642 0x1baa251c4990946 0x295e35386a314ae) (w 0x362608288e105b5 0x310a3ebc7d70581 0x1b72621c6b1099e 0x14cc0a24d8b8656)) (q (w 0x14ac28c4d8d812e 0x18d42e84d8f8232 0x360e2fd8d829b23 0x1b7a6c9c5591221) (w 0x11cc3344d95844e 0x365415f4d9784ca 0x11341ee4d958656 0x366e1b28c409b33)))))) (q (q (q (q (q (w 0x24aa575c0f315d5 0x1494603492b823a 0x93e1278930980f 0x23aa6cec15d0251) (w 0x159c2814d9f8a66 0x75c5274da18e12 0x24364868502949f 0x24ba6d1cd5d0285)) (q (w 0x1aac1664da58ab6 0x13242928cdc9b4f 0x36ae3a98b1a9b53 0x36b6248816d0b2d) (w 0x179e35685e70a41 0x100a5dec5ab1779 0x65c1024daf8862 0x36ce22083c29b63))) (q (q (w 0x36d635e856f0de9 0x36de0b980f11b19 0x35d2531c4cd14c5 0x56c0974db98662) (w 0x17b423583f69b77 0x36fe03f813a9b7b 0x2a0a6e0c3b509e5 0x10ec2e54dbd9b7a)) (q (w 0x371615a82e69b87 0x164a50ac5351429 0x15bc6734dc78ade 0x1134346898899cf) (w 0x1adc5274dc9978e 0x372e0458144949f 0xf0a698c1131a61 0x14b44834dcd8056)))) (q (q (q (w 0x373e5f185e0920f 0x374626485231599 0x374e0a1838b05c9 0x351a654c5251951) (w 0x14b46984d478a66 0x1f6e29787da9a63 0x333a3e6c5350f99 0x1ae46594ccf8a52)) (q (w 0x271e29a89c69967 0x34ca495c6b91255 0x14bc3e84d338a4a 0x31be35c8c6e8fa3) (w 0x321248ac52d1229 0x8946c34c858052 0x117e2ba845e9b0f 0x2f3a2f3c6b50bcd))) (q (q (w 0x108425a4bcf8d5e 0x10942c544b5896e 0x1a6c2f944b78b0e 0xacc6b245878bde) (w 0x17be2668bea8b17 0x303a22fc47b08bd 0x242a2f9c4150052 0x169c4c84beb8312)) (q (w 0x28fc4bc88049323 0x28fe0c782c292f3 0x35960de805903e5 0x1f226eac1bb05b9) (w 0x10fc6e647c98f5e 0x130c07f85049b9b 0xa126ecc3d11baf 0xbcc16c47818f02))))) (q (q (q (q (w 0x276c2ef4ddb85e2 0x3a4edc247048a 0xf442ee4ddd80fe 0x4aa6f0c5a71bbf) (w 0x1acc3564de3820a 0x109a6f3c6c71bcb 0x13622aac5550aba 0xcc0e2455d8d22)) (q (w 0x3400480f89bd3 0x1ddc3dc85789bd7 0xe6c30b85b89bdb 0x10342774def8d22) (w 0xb726f8cb5309e6 0x135a6f9c107055a 0x39c09f4df5938a 0x4146b74df78226))) (q (q (w 0x3c46448d589bf3 0x14c40b981449913 0x27840e78d3c9bf7 0x5041c68aab0406) (w 0x22c0048145197a 0xb4419c82af0d3e 0x1aac6cf80f1033a 0x6746414d3d95d6)) (q (w 0x58c2cb4c8381e2 0x80a6ffc48d1bfb 0x278448f8e0184be 0x2bac1578aaa9c07) (w 0x34f42938c830276 0x182a641c0f10116 0x17d410182090532 0x380c007804b009a)))) (q (q (q (w 0xb34540869f0566 0xf142794d3d8662 0x3816462882e9c07 0x381e411856f105d) (w 0x20aa702ce051059 0x20b4704c8270cea 0x3836473882e9c17 0x382c416830f0e26)) (q (w 0x320c0788d3d02fe 0x34f609a83390a66 0x3c025891f0405 0x4d469e858b033e) (w 0x278269ec3311906 0x4ec1c68203039a 0x162c0cf800f00fe 0x383e69e8c8301e2))) (q (q (w 0x4ea708cc6d1055 0x384e0788d3d0722 0x53421185471c05 0x1fc00784cd0e76) (w 0xcc469e8e0f1c26 0x108e2998c8301e2 0xacc67eccfd001d 0x34f614480f10596)) (q (w 0xb2c15981cd001d 0x197c3844e0381e2 0x381c1b185671c0e 0x98c5334e0f8b26) (w 0x299e09d83950246 0x182c53381591c1d 0xa247018d3d0402 0x336c29385331906))))))))) (q (q (q (q (q (q (q (q (w 0x1aa4352869f1706 0xb440cb82cb0566 0xac410d80f10846 0x108c16881970596) (w 0x2f6c1ca4a6781e2 0x381c38c8e0497b7 0xe541a385270e26 0x1c4c7038c8d0532)) (q (w 0x108e2118a670a4e 0x80a533ce070b25 0x261c52d4d3d839a 0x108e2118824930f) (w 0x51267ecc8319f9 0x17ba701c38d03fa 0x67c1058cfd012e 0x33f607884231c06))) (q (q (w 0x1fc48f8d3d0435 0xcdc19882b3001e 0x320c07882d1059a 0x380e1c881449a7b) (w 0x108c0788d3d03f6 0x330428f8ad89c0b 0x5040258e050596 0x34f421180f103f6)) (q (w 0x25740bf8e0a9c0b 0x3814674819f078a 0x1aac278800f00fe 0x320c16582b30846) (w 0x299a4aec0f11a7a 0x50408b895d0e1e 0x3c640807f02b2 0x320c07882cb0566)))) (q (q (q (w 0x380a4aec8250846 0x38144ae8cfd0402 0x108e21180f11a7a 0x17d24aec1630fbd) (w 0x220a51bc6af146e 0x2bfa533c491091a 0x186c26c84df0742 0x1ac42c085209907)) (q (w 0x90c126867c99fb 0x327e3468c9e9a7b 0x2cd2701c5231aa9 0x381633c867d0446) (w 0x4323d0c53b0f41 0x382e16d82d9006e 0x2b0e0758ac30bdd 0x383e025804f0a31))) (q (q (w 0x384e01f80430a31 0x16ec2188619124d 0xf9c51d4e158b7a 0x15cc37a4a3b8d6a) (w 0x237c37b4e178d86 0x38663ce83dc91bf 0x386e2b98575124d 0x109a70ec2a70581)) (q (w 0x13ca250c4a90942 0x191c45a44a98d4e 0x1db40e34e1f8c86 0x150c2c44e218e6a) (w 0x389628e84691c47 0x21ec44c8cdf1135 0x2ef62fc8bbc99bf 0x1a22713c8d705d5))))) (q (q (q (q (w 0x1cf2116c237045a 0x38a603b873d8e52 0x7125afcb5f0325 0x19f2715c7750ed2) (w 0xd243c14e2d8916 0x100a717c37d0702 0x177a718c4790796 0x6ec719c2dd0d26)) (q (w 0x1ae408d851a9c6b 0x6241614e3789a2 0x38ee047800e9c73 0x2b2e4088acb1009) (w 0x1aac34e811905d1 0x284e08c8a129c7b 0x190c37a844f0cf1 0x39061f985f09c7f))) (q (q (w 0x1e8a721c6b503aa 0x2a7a722c56d0ad2 0x24fc3844e4781da 0x392e11e80a49c93) (w 0x355a726c39912f5 0x14cc27a4d578d6e 0x39461db80ef1c9f 0x394e35086a90619)) (q (w 0xb6a52ec1b114b9 0x17d272ac2a5020a 0x10c1fb4e578362 0x396e2fb85ec9cb3) (w 0x330472ec6ab14f5 0x397e0788c810596 0x39862f6804f0bd5 0xf72731c0711bc5)))) (q (q (q (w 0x29aa732c7a30f32 0x4641754e678376 0x39ae0dd82d89cd3 0x39aa736c1bb03e9) (w 0x3640a24e6b854a 0x292c37b4e6f8286 0x31c60b48c709ce3 0x249a5f1cbe30bc5)) (q (w 0x32741744e738c3a 0x1bcc16f4c9d85ce 0x367e6cf8c889ceb 0x23473bc0ef1bf5) (w 0x39ee07781449cf3 0x108a73ec0f11429 0xf242c34db79b6e 0x386639c8e189cff))) (q (q (w 0x27be17783c913dd 0x3a0616e86951971 0x41c2814e83820a 0x294e0258a529d0b) (w 0x3a1e08980e90281 0x3a744c1190285 0x322206dc02901b6 0x113c4bd4c89855e)) (q (w 0x3a361e489e69d17 0x32e2747c8d305b1 0x380a748c105168a 0x132465e4e038992) (w 0x251c28d4e938ab6 0x3a5e15782e69d2b 0x16ea74cc4ff05bd 0x105a74dc2250452)))))) (q (q (q (q (q (w 0xaa45864e9d8126 0x2d944b44e9f854e 0x14b474e4b658376 0x2476396891c9d3b) (w 0x3a861a380fb05dd 0x29b239ec73d00e9 0xdfa536c3d90212 0x1d7c3ba4ea382d6)) (q (w 0x3a9e193837a9d4b 0xb924bbc1bb12ed 0x1a7c1644ea98232 0x3ab62b38e8e9d57) (w 0x315a757c07103ed 0x3a647474c57868e 0x3a660dd834f16ca 0x193a67cc04f19f1))) (q (q (w 0x13e434b4eb19382 0x3ace02783f889f3 0x1b6a75ac641124d 0xd3c6864eb78d7a) (w 0x3aee39a876c9d73 0x15bc2c84ebd9b02 0x185c4934ebf8916 0x1e40a14ec18c32)) (q (w 0x3b1658987749d87 0x26a2763c0270355 0x31142dc49a98ade 0x3f446a4c458b7a) (w 0x3b2e15582d89d93 0x3b362b886470de9 0x3b3e39c87930759 0x7da768c2a9165d)))) (q (q (q (w 0x125a769c18504ea 0xe9c2de449796da 0xf6455c4b6d8316 0x120c2cb4ed5837a) (w 0x3b661a585b09daf 0x3b6e2268c9f0a01 0x124a76ec0710255 0x1c42044edf80d6)) (q (w 0x3b8e12481f49dc3 0x3b963ba81b91369 0xd1c773c27d06f5 0x1b0418c86da9dd3) (w 0x3bb632287749dd7 0xdea777c221124d 0x88c33c4ef184f2 0x9c43bc4ef38cfa))) (q (q (w 0xd40198e809deb 0x1dc43b34ef7820a 0x3bee30d86d89df3 0x3bf622784530805) (w 0x1de277ccef9038d 0x236a77fc3510696 0x177a780c63d14aa 0x18f45178f038d16)) (q (w 0x3c1e0b285969e0b 0x29b2784c1091369 0x9442ef4a6d8386 0x3bc0a04f0b8492) (w 0x263c0f382be9e1b 0x2fba787c2a506f6 0x14b466c4bef80a6 0x3c461d084de99b3))))) (q (q (q (q (w 0x19fa789c4770821 0x14b46b34f158452 0x33ae0b68cea9acf 0x4aa4dbc9b711d9) (w 0x7d278bc0590206 0x3c661ee80350076 0x3c6e22c844f0cf9 0x3bfa78ec16715cd)) (q (w 0x7da78fc3810646 0xf642824f21802e 0x2ee2791cca10e72 0x2422792c41f0ae6) (w 0x15d42808f2788aa 0x3cae385882e9e53 0x20aa6cccd990a01 0x1c6c4124f2d84fa))) (q (q (w 0x7dc12181c89e5f 0x1640954f3183e6 0x3cd636086da9e67 0x20b279bc15d1039) (w 0x9f40fa4f399e5e 0x237c2ed82de9e77 0x1e0c78f837e9e7b 0x3cfe18f82c49e3f)) (q (w 0x10ac6434f418312 0x2e8c0f38a40990f 0x17f4255840e9e87 0x3d1e386882e9e8b) (w 0x161a7a4c0e7001d 0x1cdc0854bf597ea 0xc5479a4f4b8eda 0x3d3e38d882c9e9b)))) (q (q (q (w 0x3d461eb81b7124d 0x3c826b4cd690ee9 0x11547324f21802a 0x3d561b382e89ea7) (w 0x2abe7828aaf1299 0xba27abc1db0be1 0xabc4a44f599466 0x3d6e0b887de9293)) (q (w 0x19e27aec7671e61 0xb127afc44d08aa 0x7da7b0c181063a 0x191437d4f638446) (w 0x2ede1a98bb69ecb 0x624152818111a9 0x1b1417886f89ecf 0x194c2d58d7a9ed3))) (q (q (w 0x1acc7aa4d7b8bee 0x3dae35982ee9eab 0x3db613b826d0ee9 0x3dbe31586030ba5) (w 0x242a5a6c2751699 0x10c436f4f71830e 0xb6417d86969ee7 0x3dde34786d89eeb)) (q (w 0x21b27bccb871059 0x35aa7bdc7170e32 0xdea6b5c5d10046 0x1c6c4554f7d863a) (w 0x3e0640e870f1eff 0x3e0e387870d10d9 0x381c7c2c70f1039 0x60419482c49f0f))))))) (q (q (q (q (q (q (w 0x3cbe797881c9f13 0x396a7c5c1070a09 0x396e35785ab0ca6 0x20aa7c6c1bb0bc5) (w 0x1c5c4304f8f8e2e 0x1c6c4394f9190b6 0x3e562fb85ca9f27 0x19fa5a0c1071681)) (q (w 0x16ac7ca4f9784fa 0x3dd61558f749f2b 0x19e4328826d0cfd 0x3e6e4cd882c9f33) (w 0xe527cec8f50ff5 0xd343bc4f9f84d2 0x2bf452386de9f43 0x9244894a478c2a))) (q (q (w 0x2a847244fa3849a 0x3e9e6bf8dec9f4b 0x20727d4c68f0db5 0x18f46964fab9e72) (w 0x3ebe7a388249f5b 0x27827d8c9b3110d 0x18bc2e64fb38396 0x1f0a7dac6050336)) (q (w 0x18bc2e947c3872e 0x1c227dbc6050336 0x3ee635282b11252 0x36027ddcb831035) (w 0xc8436f4d819416 0x3efe34782be9f7b 0x1de268cc5fb1a31 0x1b727e0c311063a)))) (q (q (q (w 0x3f162db8fc39f7e 0x3e9636386b31f49 0x3f1e2cb84910fb9 0xdf27e4c70d1059) (w 0x67c68c4fcb862a 0x310649f8c409a33 0x218a7e6c70d10e9 0x1c344314fcf8e1e)) (q (w 0x3f4e0cf89c89fa3 0x228a7eac0531e25 0x12ca6c1c8a51b06 0x3f5e20a84110c12) (w 0xdfa7ecc2af1aad 0x28927edc34d04e2 0x9240e34fdd8502 0x3f8646c881a9fbf))) (q (q (w 0x22a27f1c71b1025 0x8327f2c85b1756 0x67c6dc8607123e 0x73403f82029fcf) (w 0x3fae29a8d4a9fd3 0x39327f6c9811391 0x87c1c04e4d8742 0x3fc632286f69fdf)) (q (w 0x236a7f9c08b001d 0x2b9c7ad4ff58d16 0x26027fbc82b02b2 0xafa7fcc347127a) (w 0x1c6c40e4ffb844e 0x3ffe322867a9ffb 0x40063b8878506ad 0x1362801c2250325))))) (q (q (q (q (w 0x29242f644bb8976 0x27ac7ac8a9aa00b 0x366c4f05007855e 0x2408a80f69b37) (w 0xabc6cd500981b2 0x402e0cd87309b37 0x2952806c6570bd9 0x1cc410d500f8c7a)) (q (w 0x9544c08d7514fe 0x181c398c209041a 0x28026bac19f012e 0x22c6ee49df93be) (w 0x173c6d985cca023 0x1cc60cf8730a027 0x173c2e680291b65 0x1a6c34f82cd1b67))) (q (q (w 0xb441588918a02b 0x186c73949198596 0x405e69e8e209ce7 0x406633f84510cf5) (w 0x162c30290110e61 0x18b41d885d2a023 0x40761f28426a037 0x4aa80fc2711ffd)) (q (w 0x18ec2c3502180b6 0x40961e88952a047 0x173a813c65d07ed 0x291400750298d36) (w 0x40b612a81e2a057 0x2c52817c20d0412 0x9241ad4b15861e 0x3712819c2dd2063)))) (q (q (q (w 0x16426e2c91f0712 0xf242094d999b32 0x39bc574503580a6 0x44417550378286) (w 0x40ee0e1897ca073 0x1be2811c3c92045 0x3a940c9503d8d16 0x40fe3ae873e9d4b)) (q (w 0xb127d0c3491f41 0xf6451550418026 0x9e471550438206 0x3d9e0c38f66a08b) (w 0x411e28180fb155d 0x26ea824c48d151d 0x5a45b849bb82d2 0x7dc3b48f6ca097))) (q (q (w 0xc3c162504d9e62 0x414631e882aa09f 0x19a2829cf890fb1 0x8cc0d5505584be) (w 0xee40d485cea0af 0x416e32f85eca0b3 0x17c282ec259149d 0x1ac6dd5005a00a)) (q (w 0x41863458a2ea0bf 0x232a831c1051035 0x416a801c90b2006 0x416e357821b139a) (w 0x200a4c6c3b11319 0x389a6bac8331aea 0x19546654e278d6e 0x408e0d890229997)))))) (q (q (q (q (q (w 0xe0264bc5f7192d 0x59c097506582ca 0x1cd47e0406b80d6 0x41a623e8b34a0cf) (w 0x2cd2835c3510fb1 0xe8439a506d885a 0x41c6379867ca0df 0x100a839c05d13a1)) (q (w 0x9c47e05075890a 0x41e632f8a4ea0ef 0xafa75ac63f1d69 0x1740fa507b8302) (w 0x41fe1f885f0a0fb 0x392a5a4c0251691 0x14a451d4447888e 0x2ef635a8bbc9477))) (q (q (w 0x391a509c5271425 0x148c7494e47855e 0x3a4e301901a9c97 0x1ea2743c5271d0d) (w 0x17f466547a98d6e 0x189e11186269997 0x39221c1c383195d 0x1ad46004caf8d66)) (q (w 0x392635c8e949803 0x3e9274ac69f1f71 0x7044ed4fa5842a 0x3b6e2278eda93b7) (w 0x25ea503c32d140d 0x41b433e497b80d2 0x406e1a78e549f73 0x4ba836c3e50825)))) (q (q (q (w 0x420e0b3908180da 0x105a842c6a10dd5 0x18f470c50878102 0x8a433d4e198c86) (w 0x39960dc8e64a113 0x422e4c081971391 0xb0a4e0c9c10ca1 0x14c209508d830e)) (q (w 0xcd4521508f825a 0x26d472285929487 0x24664c08918a123 0x1bea849c0fb1fb1) (w 0x262484ace8f2046 0x332c21350978ade 0x102c21b83c2a133 0x1a6c35482e88817))) (q (q (w 0x42761f5800ea137 0x18ec17783470df5 0x3ec2f885870d52 0x1adc4c485030792) (w 0x57446c509f8ade 0x428e18882c0a143 0xdfa852c2a90585 0x3fc09450a79dfe)) (q (w 0x41dc18e90a6a153 0x42b62618e18a157 0x109a857c0330391 0x2832858c5570abe) (w 0x9c27a4a0d8e1e 0x429a859c3c113fa 0x12ec41050a78f06 0xe040f682c4a16b))))) (q (q (q (q (w 0x424285bc31f03db 0x42dc40c50b9890e 0x282285bc12f103a 0x28261be82c1068e) (w 0x2eea85bd0b7102d 0x164c2cb856f2172 0x4bc094806501fe 0x42e61b986d51e2e)) (q (w 0x42dc85c8a0d0b25 0x3da48264a0d89ee 0x130458d504d858a 0x1ce43cb85911b32) (w 0x24326ccc56f0e5a 0x42de2b785071c32 0x41340c38ebf1b31 0x36662b780ff024e))) (q (q (w 0x243403880652159 0x366409585030a0e 0x2064415882f1c0e 0x2d1c38c870f1e2e) (w 0x205c50685d509ee 0x36660eb821a941b 0x1e9a506ca0d0ff5 0x1c2c455504d84d6)) (q (w 0xc4485350ad8e2e 0x3dec7b081ed0e6a 0x20ac39a90aaa14f 0x3ebc853881d03da) (w 0x4bc08180ff00ca 0xdf483b837e83db 0x28340f688169f5f 0x7b679b81291032)))) (q (q (q (w 0x25aa79bc15d10a5 0x174283bc5ab0bf2 0x2092853c6310776 0x87c33f4a0d941a) (w 0x1c6c50650ab844e 0x81a0f6c7fb03da 0x95c10d4a0d9ae6 0x74c35b8dbca173)) (q (w 0x42ee24286789b7b 0x5746ce8ea106f9 0xc7c16082a31d43 0x4bc1348c34a17b) (w 0x9e477f4c358702 0x1adc0e990bca17f 0x16ac0d089fca183 0x43068608818a187))) (q (q (w 0x18ec2c388d713dd 0x1a341b486f5068e 0x27be35b856f213e 0x2a0c0bf846b1419) (w 0xa8c35488d70586 0x10c470d4a0d83a6 0x234c7f885bd0b76 0x2a0e3478693057a)) (q (w 0x283453c8e3b1b79 0x283635b86a9056e 0xb1416182a71505 0x7b4860881c9507) (w 0xc8c77a837e9b7b 0xbbc75083470626 0x38ee6ce80fb02ba 0x3a8618983230ef1)))))))) (q (q (q (q (q (q (q (w 0x3bd61be90bf0701 0x185c1cd84850869 0x15cc2608b1e886b 0x107c30b90ba963f) (w 0xca43bc509f9c2e 0x6343eb50bb862e 0x427c32290bb058a 0x40c07f8ca10e6a)) (q (w 0x28fc1d18932a13f 0x2a0c7c04933831e 0x381c10e8d83114e 0x14141a38a330792) (w 0xc3c34a88e1072a 0x80c0bf82c50586 0x564029870f1b8a 0xdcc27b81290256))) (q (q (w 0x24cc22f909e9507 0x20ac40f882706ba 0x175454180fb05ca 0x206438d81d30d6e) (w 0x2a0e2fd86010bfe 0x14c5068a610255 0x1c643878dc50416 0x2142506c1d30d6e)) (q (w 0x13dc506884913de 0x2a0c387871b03a6 0x3a8a0f6c1ed1b7a 0x7b440d426f84de) (w 0x1aa46bb41ed8ff6 0xf2431d83470bea 0x140c283890d06d2 0x39fc74848498d6e)))) (q (q (q (w 0x340408288df0c76 0xbc477c4a0d820a 0x232c1248ef7044a 0x242c72a82dd1bc6) (w 0x2432530c105054a 0x26a46b78a83a046 0x242c5ea8a609a03 0x378c40c8105054a)) (q (w 0xb120f6c1ed0baa 0x34025eac31d1fde 0x1fea680c56f020a 0x34f412941ed83da) (w 0x15bc1b490969b07 0xb7401d85069b7b 0x12842584dc58212 0x109a258c43708c2))) (q (q (w 0x11ac2134e5588c2 0x27341dd85f10bda 0x1a8c36586c909e6 0x13ce2fd85ab0d32) (w 0x205a365c52f1a1d 0xeec2134ab39566 0x39fe0e989ee9a1f 0x39fa77bc16b06f9)) (q (w 0x10b433d4fef8bfe 0x3d763968f5ca047 0x39fa84bc78b0759 0x7c0634e7f8c02) (w 0x13042814025804a 0x3bb284fc573018f 0x121433f867d0c3e 0x3a12776c7a31eda))))) (q (q (q (q (w 0x6cc4c74e858986 0x122c7834f6d86aa 0x3d84835837aa17f 0xa8c5748d56a0d7) (w 0x297c2804d578582 0x20ac13e8816a183 0x76c177834706f6 0xb04151800f022a)) (q (w 0x355c862c31f0d6e 0x7b407480ef063e 0x343c23785a29aaf 0x102430885f508ee) (w 0x4f40298a790086 0xff435b811503b6 0x431e29884f5072e 0xdf40ac8ff30289))) (q (q (w 0x74c6bb8c69068e 0x2acc5124ff38d6e 0x512559c15902e2 0x2acc863800f003e) (w 0xc7c7f984cb09ea 0x14c435586a7099a 0x20942ad853109de 0x207a863cd5703da)) (q (w 0x432608a800f1ca2 0x4f2862c4cd2189 0x3fcc862801f1566 0x31842ad81ed2192) (w 0xc7c56684cd0d56 0x3fce2398050803f 0x431c47c8d57003d 0x7e41281ed0976)))) (q (q (q (w 0x23e61f88ff30be9 0x1bea00fc01f1ff9 0x20926abc3692182 0xa8200fc819003e) (w 0x334c40d42a19462 0x430666988609fe7 0x5644158fdd1eb5 0x7e00f8ff29eb7)) (q (w 0x3f7621b8465084d 0x209440c801f1ff9 0x1dec3a4401f8e2e 0x431651987888e93) (w 0x367e34e869f1b3d 0xed43018d4319b9 0x132c2764d438c56 0xca41ad50c78aae))) (q (q (w 0xb4c8318cc2a193 0x3752866c7fb2197 0x2fac4134dd5854a 0x1a7435582e6a19f) (w 0x1fcc2468880a1a3 0x43560dd8a4ca1a7 0x206286bc3391031 0x4144dd4ba7974e)) (q (w 0x43660cb82c89377 0x214a86dc4cb0d59 0x12443f850dd863e 0x438634a8988a1bf) (w 0xb2a871c15f16c5 0xac6ac50e581e2 0x14c41578c8918c2 0xe8c2de4c8981e2)))))) (q (q (q (q (q (w 0x5745b150e78316 0x1aac57583c4a1d3 0x14c466480f118c2 0x14cc5ab4aeb8ab6) (w 0x6ec1e88e8296af 0x7641f885f49d07 0x36407a41d98cc2 0xe6c74d8b7287e3)) (q (w 0x6244c88af31746 0xd4c3bc4af38b4e 0x13043238af2a1d7 0x2bce4608de10d2a) (w 0x38ba876c15f101d 0x9ac1bf4e2f9d42 0x3c7a717ce2f069a 0x16546e48b0f0f3e))) (q (q (w 0x2f0e1a58bc29b93 0x421a78fc15f0ff5 0x42bc0f750878a66 0x18f47a150af83ee) (w 0x257c4224f439562 0x43c60b187dca1df 0x249a879c2510cf5 0x352c00750f59c3a)) (q (w 0x43de04984109a97 0x253451782fb06ad 0x28bc34688c085f7 0x43942998e5ca1f3) (w 0xed429984ec9cbb 0x43f60ed8d76a1f7 0x3c1287fc1d9084d 0x6c478251018376)))) (q (q (q (w 0x10b47c48b34a207 0x18f45588e170cfa 0x6dc70b8e14a20b 0x37e270ac63d0b4e) (w 0x13f44864e759cea 0x13f631e8953208e 0x3e82823c5331cbd 0x441e1c0837d04f2)) (q (w 0x5943858dc71085 0x442e38c881ca213 0x33a886c56f0e55 0x2b6c4408cc714f2) (w 0x2c5c35486ab1622 0x439452182d11236 0x2eac0b7833910aa 0x184449187e9108e))) (q (q (w 0x206419c8e5e998f 0x1aac478510f8a66 0x5bc1c887e321ca 0x12ec6638533221e) (w 0x23c6885882a8fc7 0x238408585411b55 0x2fac34786950552 0xcc4af814f1c72)) (q (w 0x1efc33b899703ee 0x20622a0c1890b22 0xce48234cc781e2 0x206219cc851110e) (w 0x1b9c40f85331cbe 0x207438783390fc6 0x15042c884770916 0x564092910b102e))))) (q (q (q (q (w 0x209c478859302c6 0x15063878e068673 0x15023f1c4f71f0d 0x1f8c19c4dab89ee) (w 0x1f8e24385908673 0x4a272fc72b0ff5 0x107c7c3cb8b1942 0x443e0af8b03208f)) (q (w 0x443c4015111902a 0x1b545dd91110e1e 0x397c2b7856d0ad2 0x18fc1eb88ee9cbf) (w 0x205c19c8e5ea21f 0x37265dc8dc88673 0x381a72fcc530671 0x397c888c4f70e16))) (q (q (w 0x140a38152a227 0x7d40c58075013e 0xc4c750824903de 0x1d643a087470646) (w 0x2c6c59b837f0f3e 0x9f42458491090e 0x5948898f071056 0x15b409288170672)) (q (w 0x2042002ce5f0ad2 0x130c2824075a08e 0x1fec02c8ca10e72 0x7d4520818b1e32) (w 0x1e64124825103de 0x15b4722841f124e 0xc4c191837f0ad2 0x9f459b85970916)))) (q (q (q (w 0x15b40b2807502ca 0x20aa03acc530ad2 0x59488980751606 0x1600288170672) (w 0x1d60b2856f1b91 0xbea002c005104d 0x62e782894d0492 0xbee37a82510c99)) (q (w 0x274420180690759 0x83c59a43398916 0xce41e88f990ca2 0x1dcc3bb878b0f9e) (w 0x1c9219cc48b1c0a 0x164c2c68dab1f0a 0x16ac3074747a216 0x5fc3acc5d10ba6))) (q (q (w 0x19fc0fb83970c26 0xff413f806f151e 0x381c64a8b2a951f 0x372640e84f70e1e) (w 0xf4425c8ca70809 0x42ec1604ca79182 0x29ec3cf82511032 0x130464f83690dea)) (q (w 0x1f8c34a868d0972 0x1f7a3f1c533076a 0xf242c8847721ee 0xed429987e30a02) (w 0x37244788b21103e 0x15043a38163000a 0x1d1c78f881d09ee 0x1f8e0db864e8a83))))))) (q (q (q (q (q (q (w 0x141a6e4cc6d170d 0x23041e886911b02 0x205c03a882e9cbf 0x1d676b85411b92) (w 0x1c2c40b83391055 0x142d784bb0daa 0x15a42b6856f1dae 0x13dc03a8e0700ea)) (q (w 0xce62b4859280eb 0x207a6e4cb3521e5 0x3174208407580ea 0x2f5413587d89e0f) (w 0x213c017831f144a 0x351c7288d11001e 0x5fc79f87509e33 0xdcc3928f6f1a86))) (q (q (w 0x3a82879c533076a 0x1e7c1bf83231b92 0x372640b827d166e 0x15b48798b871606) (w 0xce403a85930ade 0x16bc2c684bb0daa 0x4b203ac541000a 0x1c45c5841f1942)) (q (w 0x221c40a8b879dae 0x15bc19c870b2212 0x2e1c40850f38ada 0xce48798883107e) (w 0x13fc8474b878ada 0x1f8c2f0508f8792 0x3e1c3ea908f0bba 0x16ac45c859708ee)))) (q (q (q (w 0x442440a85cb0b4a 0x15bc385862b0c06 0xed44158b870ada 0x1d40028593170e) (w 0x15b46e440758a82 0xce403a8b030b26 0x150400285af0daa 0x1d61b488c0800b)) (q (w 0x150219cc3b51c9d 0x109a002c00502ca 0x3ec85b45418996 0x2542998a3f0286) (w 0x5644ae881f104e 0xa946e28c950b26 0x1c64590882b1d0a 0x16342118819000a))) (q (q (w 0x3fbc41447e3800a 0x13f44144b879036 0x206c40f88271cfe 0x2c84002882b1d7e) (w 0x207227ec7e30e32 0x13f627e87e382ca 0x234401b84c31e95 0x2e1c52688c11cbe)) (q (w 0x49400281e51e56 0x441c7ed8ea0949b 0x256c0a04b218f3e 0x371613c90f4970f) (w 0x35fa27ec4fd0b25 0x232c37d8e170652 0x11e43448bbb0c76 0xa6c2c884770906))))) (q (q (q (q (w 0x404438c87e7108a 0x1b5433786050c56 0x58c0b284fd000a 0x325441547e78b26) (w 0x1f9e52687e71b93 0x3722211c4231031 0x181c20c47e78fce 0x29361da8533012e)) (q (w 0x142c88477103e 0x35b227ec7e709fa 0x1f9e430884f124a 0x39bc0778d4b1035) (w 0x56429980971b1a 0x41e0838f089a97 0x363640e8dab09f9 0x20aa6d5d11109f9))) (q (q (w 0x36ac6c68e4fa17e 0x206407889189b1b 0x1ddc1268c3e9233 0x441a61fcde114d6) (w 0xeb272fc79f1d42 0x39fe2038403002a 0x3e9275fc9a51055 0x206c40c8919055e)) (q (w 0x3cae0b28f849e13 0x1cfc39684c31f15 0x100c203801500e6 0x17d239fc3d114da) (w 0x1a9c4c64f4b8d42 0x1e7c18f91069f0f 0x165c385882b090e 0x13f47c285690ada)))) (q (q (q (w 0x397a7c5cf8502ca 0x246441582411606 0x397e5818b209233 0x15b4002870b1231) (w 0x3e2c7c284fd0ad2 0x13f427b8e071e56 0x35161a38d449233 0xc7c58182711b89)) (q (w 0x20ac2b4856d144a 0x36ae27e8f851b56 0x3c226a5cd4b103d 0x159c0028d4b1b56) (w 0x381c48c8d8d09fa 0x433427ec4f709fa 0x352e27e87fa9233 0x363630383b50825))) (q (q (w 0x26026d5c6070e61 0x1acc157833d1882 0x1e1470b87769883 0x36020c5c18b0c7a) (w 0x13fc65080130f7a 0x107c3b48129025e 0x2c0c2b4856d1c8a 0x2fc00987808f7b)) (q (w 0x2f5412282a90206 0xb141608129025e 0x165c512831f1dee 0x352c3a3800503ca) (w 0x24646a585930f7a 0x20a440c800503ca 0x352a05fc4fd03da 0x422c55b44fd9fc2)))))) (q (q (q (q (q (w 0x3ec27e86b31546 0x352c00280bf0252 0x2fe303896a800b 0x13dc2c980051c0d) (w 0x109a002cd4b02be 0x427420a44fda18e 0x14cc04b8d47076a 0x37743984747a186)) (q (w 0x1ab22c5c8110b16 0x416c19a82b111ba 0x2d5a398c6c70d5e 0x105423084271f0e) (w 0x14cc04b8a4d218e 0x413c3754781876a 0x40c5af47bd8d42 0x4a45ea82c50552))) (q (q (w 0x4ba46ec31f0582 0xc7c46e8919a082 0x1d1c0cf81ec91bb 0x3a0c4144747a0ee) (w 0x2d7e1e889bc96af 0x1cd26a5c0051049 0xe041a587832152 0x3c926c0c15d06fa)) (q (w 0xe8c61e8b0d0e72 0x169c76a8a6b1da6 0x40c5bf47398856 0x5745c5812d075a) (w 0x2d7c5e2842b0e72 0x1ce61e880711bb2 0x209a5bfc7171a95 0x2ab437b4dc5a04a)))) (q (q (q (w 0x178c07d868b0362 0x3e344298a2b1bbe 0x21cc433863d07a2 0x1c6c7c0883310e2) (w 0x2ab66a58b7f000a 0x1f4c1c0827d0c9d 0x6dc58687350626 0x29ac76983a3187a)) (q (w 0x5742d38ed51bc2 0x37645af8bc5104e 0x12ec1e8873900e2 0x20f44a988428747) (w 0x3df45b94739907e 0x387c2b986f316ea 0x37845798ba30736 0x22bc45e81891322))) (q (q (w 0x3a7c71c483d909e 0x6248738ba30c32 0x22cc42889e90b4e 0x1ce436a883d1b8a) (w 0x2dfc3868aad07a2 0x18f476c483d9a96 0x265c0c4910f1c2a 0x211c43f888704fa)) (q (w 0x2dfc41e88351106 0x20f66a5870d155a 0x219464483a31029 0x2ab441e88b31cce) (w 0x352c38683d10e72 0x3abc40643a396fe 0x10b459a8c89044e 0x2ac46968e1710ba))))) (q (q (q (q (w 0x3a6431e902508be 0x1ce4415827d0746 0x2ab45bf86d507a2 0xe8e41e8d4b0e1a) (w 0x385c39cced91ea1 0x186430b89530bbe 0x221c2d3863d1e86 0xe8c41a888310fe)) (q (w 0x352c3868aad16fe 0x19f421687768747 0x71413c87671562 0xd2c1a8834f1c56) (w 0x385c345803711b6 0x18f46ef8a2b0bc6 0xf4441f884308be 0x5c46b088c0907b))) (q (q (w 0x34b43fc869108ee 0x35524f4cd271bbe 0x184c1cb85cb0d4e 0x25ea579cf970806) (w 0x1a4426084c31416 0x159c46088d1194e 0x123c3fc81710b46 0x18fc5798477090a)) (q (w 0xf442ad853113d2 0x6f400b8ece891f 0x2f1451381f7090a 0xf446ec807116be) (w 0x130c24788148987 0x16bc25d88bd04fa 0x42c0698156891f 0x2cd43a982290456)))) (q (q (q (w 0x34b421681bd083e 0x130c51585e31c2e 0x9f422f863d1562 0x20f42478e991056) (w 0x1c3425d86d507a2 0x2f40fb410b8b5e 0x8a411384930702 0x3b6c3bb8b350f56)) (q (w 0x385c5588d2d085a 0x221c05ec63d04fa 0x16bc08588351106 0x1436a870d0746) (w 0x2ab46a58b7f0c1e 0x3c74249410b9052 0x1e7c3bb8eff0f56 0x19ec33e86190c2e))) (q (q (w 0x15d48308c3c8457 0xe8e31e91050cfa 0x13e2247c6931e15 0x62c36285b105ee) (w 0x385c30c86171ea2 0x3d0c4a98b171482 0x443c2d38f810c7a 0x1eac76f81f68317)) (q (w 0x3b6c59a8777044e 0x385c558867d085a 0xbc487744c38c7a 0x214c7a88c890b62) (w 0x254c58b8a411c2e 0x18f47a186190c2e 0x1c6c7c0880310de 0x213a27cc0051f26)))))))))) (q (q (q (q (q (q (w 0x3a644308c891e82 0x13e44578811117a 0x431c25184188f57 0x26440fb839700a6) (w 0x1ce241ec52f0312 0x290470b86190c2e 0x213439ccab112a6 0x3d424bdc27d10a2)) (q (w 0x254c1a58a411c2e 0xc3c1bd882f0c7a 0x184c30c86170dd6 0x318435183971762) (w 0x14bc2ad80f11992 0x1ce24f4c27d0e1a 0x25ec4f488150c7a 0x1c345bf810b107a))) (q (q (w 0x1ce640b827d1a96 0x421a1d1c27d0745 0x132c25183af203a 0x3c46648aef18c2) (w 0x22cc72883a31096 0x1c343d58739101a 0x156c40b86d509f2 0x18340858d4b0a5e)) (q (w 0x62c43743a396fe 0x2dfc002871b10e6 0x103a0c5cd4b102e 0x20aa27cc4190086) (w 0x3c2c4be473996fe 0xdfc07f83130646 0x169c0ae8d9d0702 0x9f41d18ed517a2)))) (q (q (q (w 0xe8e40b818b0e72 0x1ce41d180bd1165 0x1436a818b0e1a 0x352c40b810b07fa) (w 0x41ac1bb88d2817b 0x168c2b38f190582 0xbc251831f1566 0x249445e8e51001e)) (q (w 0x32b4266852f1022 0x123c3ec418b8d96 0xc7c017837b0582 0x3d8440a8e51001e) (w 0x1bac1198ec686ef 0xddc55886130ba2 0x8ce13e83b50576 0x1baa1bbc7511029))) (q (q (w 0x109c31890a720ae 0x204251841107ca 0x431c7288d11001e 0x1a9c351852f076a) (w 0xe8e2ad8cad099a 0xe8c3ff8c8f14ad 0x62c13e823306ee 0xed486386cb0976)) (q (w 0x133435386a30a5e 0x62e7fe855b195a 0x20ac13e84c3105d 0x16bc7fe870d0316) (w 0x1b5440b8d4b017a 0x42c1fe8b7f000a 0x23d40a240bd9052 0x62e7fe8d4a8217))))) (q (q (q (q (w 0x1d437784fb0d2d 0x29da119c5a71bc2 0xb5411943a3968a 0x237a119ca6b0746) (w 0x37bc6f642d589fe 0xb5c4688a770982 0x22f4443910f14d6 0x409440f448f869e)) (q (w 0x2532261c82b105e 0x3494860895309fe 0x1c5c169882f069e 0x3ec5f7814089f7) (w 0xddc1e883a318c2 0x1b2e29884bb110e 0xb564a982d51299 0x1b2c11988830c7a))) (q (q (w 0x20ba119c005091e 0x2b9c3fc448f869e 0x214473e815902e2 0x213416a46cb917a) (w 0x3fdc73e42d5909e 0x8cc24786cb05aa 0x2f438b870d09f6 0x1772119cd4b0316)) (q (w 0x209a16ac68b09fe 0x352a119c7fb0466 0x1bb4261448f9e8e 0x20647ad8fea8987) (w 0x2e1c07480f1001e 0x206c26180971ca2 0x130e413855b0a62 0x38ac76082791561)))) (q (q (q (w 0x443c5208e1707b2 0xd441a5863d12a6 0x123c26187fa89f7 0x62c05e823316fe) (w 0x3cf474842339a96 0x109a261c105069e 0x2e3a365c49b094a 0x376475e46ef80ce)) (q (w 0x13ec415473987a2 0x411227dc4c303ca 0x16c41ec822b1726 0x254c8128e171482) (w 0x13ec415863d221e 0x8ae26181e5000a 0x209a1ecc15d11b9 0x8cc5bf848f0456))) (q (q (w 0x1e02115c0bd0316 0xb5c2f142338c0e 0xe7439a44fb9456 0x11dc7e08e1b0806) (w 0xf4403a85670b46 0x2d0453682a5186e 0x25323a8c31d069e 0x220c31e88db05aa)) (q (w 0x3d6c16090a30ea2 0xb561a78d25054a 0x38ac23b82790cf9 0x178c2b380370b46) (w 0x218431e90f91456 0x1d461e883510696 0x18f45158c590bc5 0x7941e887511056)))))) (q (q (q (q (q (w 0x1d4640f83470a62 0x12e453b80fb0285 0x100c02983971aaa 0x159c2d18477080e) (w 0x14c42ad83d100ea 0xb547ad8751103e 0x123c11985310ab6 0x8ac6a587170316)) (q (w 0x187c5584075817a 0x38ac3b382790eee 0x178c01b81c5838a 0x385c1e8845f1456) (w 0xb561a8834b0c7a 0x377a03ac0750ff5 0x67c6d3445f9fea 0x14c41bb8851159a))) (q (q (w 0x117e31e845e8c3f 0x33223a8c34f1056 0x211c491819f1b4e 0x1f9c16a845e8f57) (w 0x1c3430f87ab0ea2 0x79425d82330316 0x352c38b855b00ea 0x2fa03ac0bd0456)) (q (w 0x1fea05fccad0d4e 0x1bcc283407580ea 0x8ce0828e911456 0x219c05fc19f017d) (w 0x1c3445e42d5908a 0x187e15390a288bf 0x1eec203876b1bd1 0x17846f68579090a)))) (q (q (q (w 0x234453b86910982 0x19c202475187a2 0x3fec558439d873a 0x407a3d5c279063a) (w 0x1eee10782711f72 0xf660f285af07b1 0x8aa3f3c3510389 0x1d40c580bd07b2)) (q (w 0x1ee41ce872c87b3 0x130422c85791bda 0x29b465c8a2b0a0e 0xe766ec83d1020a) (w 0x28ac320863f0ea1 0x3fe41be475187a2 0x5748318fd3061e 0x117c40c875101f6))) (q (q (w 0x1c5c0f28005073a 0x67c40c439d9a96 0x206405f881e88bf 0x2fe6a5855b073a) (w 0x1eec7828bb90389 0x18f470b83d709fe 0x15d41a587e6838b 0x1774345906111b6)) (q (w 0x385c6ce81c50bc6 0x130c415863d2086 0x79436a83d9017e 0x8ac6a587170b5e) (w 0x20a403a818b017a 0x25a462882da80eb 0x2fe1a78a0c817b 0x352c03a8005003d))))) (q (q (w 0xc3c51185a2800b 0x109c16784b108d2 0x241de802b1822 0x1aac34e80f10a62) (w 0x184466484cb0d4e 0x4254280401f869e 0xdf40ac85a30ace 0x1bac21b830f069e)) (q (w 0x123c00f8c2f078a 0x3c46308c8900ea 0x332425c86a30a62 0x62c6a580050ab6) (w 0x322440d8b7f0c22 0xb3a00fcd4b000a 0xe2c6eb160a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,139102516576343),(3,220453289377796),(12,62871669684270893737582734),(15,76472970765299589923938391),(18,7674732831760427630725),(35,13825794191),(53,35736879570961),(58,139103657697367),(68,7969916788280344584325),(84,8412530502476195242009),(86,539804728798110070748749037703),(94,48851704963681386640508928029251452968),(95,70126220505415531740192793),(99,51683154124822),(107,124801348304932),(109,108312298430598),(131,1787976884513071108),(133,7969862718693181554784),(170,563012082607079492),(189,572025879736918076),(197,139102515814464),(226,42041906563379013144375681031152746644),(236,9076838540037728886919),(246,1139537711398584407),(265,4648867771589467684908),(278,8892402627796626940069),(281,4685936913317299150873),(293,30239925592079),(295,77075773310486788989911072),(302,1013428127551529110),(311,3578961118363446878225),(336,9372026958920956649616),(348,9335160511064274591891),(362,4645228938752690204771672048271412),(370,104465886920854),(374,1148540514956067020),(378,508963389318750249),(380,623994323614019179415977984160),(381,906210496653181138927253831743),(388,1108009767241474203),(389,192970331111500),(409,139101174472878),(412,8449599694788474642580),(413,138551150149807),(415,138551351550132),(417,9076870068535266418886),(418,990910679572709445),(428,1432213955031851062),(429,4648867771589669011500),(430,106115690905654),(431,4648863265240792809516),(433,140200686117036),(436,69825297276990),(443,9371617095063800545304),(449,869299743725363377),(465,3800421132488084480022),(473,126452360945775),(504,810731505945059460),(517,954878033323925636),(527,224306412503116),(529,8265100717856723771444),(535,76170591758970140204089492),(538,508962288398049292),(547,15905980557),(555,38387453479846891496267846),(558,968384434159108228),(559,125905424130100),(580,53331481591825),(583,139102516133975),(587,33853465129440271045066768),(592,123709689569425),(593,123709689569481),(596,1022438075987951764),(602,1080987069898621072),(603,139653010940118),(605,712789),(611,15052948535398095282194),(633,5132071145447509560596275303620756),(636,8560262142083443753095),(637,4058747614811174461495),(638,9335025395928359600324),(652,999917878962077846),(655,968391031027835033),(672,117112150016204),(682,139103322218702),(686,811093),(688,138553499295956),(690,33853944789819433645621292),(701,130306960736462),(707,1071984270166769830),(709,5132043911068876561469307408482328),(724,216060880781411),(728,69826370846779),(729,4501496501875354517541),(755,619042261483807790925434208406),(759,8412688192242479177875),(761,574473094970082794893888102536),(783,4362559541),(785,68726255132717),(787,37480832969660160073408558),(805,68725181653069),(826,68727060865060),(869,132505782591689),(872,9076816018191838306482),(875,33853944789827131569438764),(887,454903699236659205),(916,213856219611140),(917,6510329881),(918,216055242866692),(919,463924642386993193),(920,2843689418449625819368372681256963087831236777),(921,213858904293420),(922,222652312633348),(923,3318039),(924,2089330851720652032669765043535876),(925,959366236768223379),(926,21761550277852453192908804),(927,255041945181172799619350069264),(928,3350793),(929,33853944789827131569438781),(930,3318029),(931,626467786099367271071049130071),(932,33854018585804027250196524),(934,3252503),(937,3350807),(939,8389353532),(940,72544257071514820376068260),(942,3219749),(943,3252517),(945,3350821),(946,3186983),(948,3252519),(949,3285287),(951,3350823),(952,216057927548972),(953,213861052039244),(954,217707194990636),(955,216060075294796),(956,222105241501740),(957,224854020571180),(960,76473118411316922678583449),(961,1819489987478298665),(964,1040435979809554582),(966,2761029),(967,3252549),(968,3318085),(970,3187015),(972,3252551),(973,3318087),(975,222657145061452),(976,14757823148216879308818),(977,217709342736460),(978,224307217989731),(979,571992890025566240),(980,8892375605650314944687),(981,38387564200831633959829549),(982,9408947493957323702462),(983,3318097),(985,3187055),(986,3318111),(987,569517707998579924663146971289),(989,2576173062949718056368412178260015),(990,9335115475618426691620),(991,59380406329385),(993,8449626689443103023164),(994,486444289657053225),(996,2990417),(998,8892371098750474723463),(1000,9335065928324669931654),(1003,2213848004917117108228),(1004,2213848004917117394950),(1005,8892362091552025682056),(1008,756683907134595081),(1009,12885696545),(1013,7822068058931142991945),(1060,69822218338743175975985174),(1120,463922444504809545),(1121,1107989974220185750),(1122,69827377741886),(1123,8255086660),(1124,68726725189700),(1125,4026982453),(1126,9408879927867479834831),(1127,463909248217432086),(1128,463922444504735766),(1129,69825297104947),(1130,21103522817663573781386730943262277636),(1131,1071984270166614182),(1132,47832447057945),(1133,572024230469492798),(1135,572017629976780822),(1136,51682885394454),(1137,34088551882774),(1138,9408839395470833500310),(1139,8523849788),(1140,7969952822025367224453),(1141,7969952822025367494789),(1142,4362510386),(1143,60480052568134),(1144,16979460160),(1145,4649007398023202455628),(1147,7969862718693315772512),(1148,609136323133350497794323972231),(1149,977365238222078024),(1150,7969682573058013659200),(1151,64987179143083960426365063),(1152,55531042054180),(1153,8707894651363880632489),(1154,74357498236005668642955430),(1155,8523364151435908554902),(1156,69827377872990),(1157,3691421732),(1158,572017632124526614),(1159,1107986125593690175),(1160,8117540287063797637321),(1161,69827377872958),(1162,8449622213886123122823),(1163,572025878461554743),(1164,270245116848054277),(1165,135802303979668),(1166,3172948079714691497988),(1167,106115355779241),(1168,30240126607365),(1169,7379386762146062336052),(1171,3320765255823988736044),(1172,1148550412171165868),(1173,968374537145360519),(1174,117110606307475),(1175,990910129817165977),(1176,1148522370866495638),(1177,55530236583941),(1178,8560262140434176327816),(1179,105015844151461),(1180,571992890495336480),(1181,100617327526020),(1182,855784546259771542),(1183,140200551833772),(1184,8892375584755768656008),(1185,56631627382820),(1186,69825498669118),(1187,116010759012502),(1188,1148518522441482390),(1189,5704810547),(1190,572019281996005438),(1191,1040442026653720711),(1192,572019281996038214),(1194,8560158544446727987336),(1195,118207768879236),(1196,968374537145335958),(1197,100615582834820),(1198,9664471073),(1199,55529364168745),(1200,68727060865084),(1201,9076816019291618558130),(1202,70125667436419618410070041),(1203,7969898751338826875025),(1204,571992890495352870),(1205,8560320698775009566884),(1206,5570527285),(1207,201766424133708),(1208,33854018585810625662386222),(1209,572008834085085206),(1210,572008834085085222),(1211,38387195238940657437827113),(1212,900803498021822473),(1215,76171182117838041390874820),(1216,139100905971886),(1217,32989040255012),(1218,178676679950412),(1219,4612194984565687156772),(1220,572010484829143110),(1221,8560081976655388745861),(1222,9335097462319832735945),(1223,34088551882790),(1224,463926291520200745),(1225,59380406591556),(1226,9224412492627606724791),(1227,454892702644117542),(1228,100617327853740),(1229,8523849836),(1230,571992890495377446),(1231,9335160511064878760114),(1232,8412616123095850721344),(1233,8855464076159572877366),(1234,62128917127200),(1235,140204578291884),(1236,4685909891719534927897),(1237,563017031214399533),(1238,97311141625888),(1239,38388007008284184792236081),(1240,83015275585544),(1241,55531042127945),(1242,218254266122244),(1243,5704785973),(1244,5704687652),(1245,3579060193706555678737),(1246,328801260268757017),(1247,8389140533),(1248,38085258954455229361668140),(1249,10133700633),(1250,68727664648261),(1251,8892362091551219982469),(1252,103366375415972),(1253,69823804956922690162450582),(1254,1040433780048076967),(1255,477901680581208801499799199793),(1256,508960089106333704),(1257,4169401049959085973529),(1258,1026930671908069381),(1259,8254881845),(1260,508960089106333764),(1261,56628540219439),(1262,8389492821),(1263,563012083076866116),(1264,106115557138606),(1265,8389287996),(1266,68725181546556),(1267,454910296977907782),(1269,99517749108884),(1270,900799097895395409),(1271,70126220757660545743331415),(1272,14966071328),(1273,247715573369208839),(1274,9224227824150620070042),(1275,40134322102277),(1276,30240126844950),(1277,391851654179504150),(1278,8560320698775009263749),(1279,47833453846550),(1280,68727664943205),(1281,3726571094801937383449),(1282,9076770979996205498463),(1283,1024053),(1284,74355690090206354200764448),(1285,56631425687559),(1286,70126220505415531538866201),(1287,9224480046622218576019),(1288,8389042226),(1289,999917329071923353),(1290,8301940149613870915732),(1291,125352715100269),(1292,131956697178221),(1293,131947905556553),(1294,1044961022799282285),(1295,972895731307806868),(1296,68723839205401),(1297,88515048620092),(1298,35737685065760),(1299,328789163828887577),(1300,60480052420678),(1301,495452589698629654),(1302,954846694020915332),(1303,572024230469492830),(1304,139650863194285),(1305,106115691372716),(1306,117657945956485),(1307,77077544414117043620905126),(1308,74357239914028594649227462),(1309,1040455223679312073),(1310,972895730301067411),(1311,55528894382085),(1312,60480052568102),(1313,1139536062601142440),(1314,1107994922022486151),(1315,815232904804048997),(1316,1144046262788087982),(1317,38387490413869084560539692),(1318,8449568166842304110745),(1319,8781695141208258961583),(1320,8560329705973257527462),(1321,972869339471618183),(1322,67627347927110),(1324,8523849781),(1325,563017031214735420),(1326,9076870067985173766183),(1327,9076838540034976899143),(1328,3763527634444456624153),(1329,7969952817076222886035),(1330,972865490711134341),(1331,1080973868241920017),(1332,9076843046387409543207),(1335,1148524020133937318),(1336,9076811516241478590614),(1337,103366240837765),(1338,105014636109975),(1339,463918595878494230),(1340,9076843046387410083975),(1341,7969952822025031950489),(1342,572025879736934494),(1343,124807187701924),(1344,124806717800596),(1345,574473998380395573308752715798),(1346,130303671771268),(1347,8302021240249378193558),(1348,9408852906269715513494),(1349,7969961829224622252167),(1350,8892371100950437871782),(1351,594280436058770428981498159121),(1352,4612194980715517452305),(1353,1040432131183132807),(1354,869299744128032949),(1355,9372026932528314458153),(1356,495452589698654246),(1357,76775866208404963610247316),(1358,1135012671898640556),(1359,1031423832416747653),(1360,1108016912255041711),(1361,1107986125795221654),(1362,1040435979809628310),(1363,70126220906302428157116551),(1364,9408852906269715611798),(1365,117659959222405),(1367,6752183940748373975134),(1368,572019282331623472),(1370,8523849793),(1371,1148518522441531542),(1372,56631627399206),(1373,1139540462862303355),(1374,1148524020133961878),(1375,7859218307238809895077),(1376,9076798001594171441302),(1377,7969952816526467080339),(1378,532369531816794499237045960839),(1379,8855337954475728314409),(1380,116558434312327),(1381,8855337958878606925848),(1382,9335065929974743187604),(1383,7969952822021810364549),(1384,1135007166018068534),(1385,1135033556780195901),(1386,1135017062092513341),(1387,9298185943824139460677),(1388,963869838073323654),(1389,125355601207437),(1390,1148518522240204950),(1391,959350843269857414),(1392,117108257235078),(1393,72846082639502610793832584),(1394,14647138180724011745284),(1396,824242854582960260),(1397,5132014198391723335806587216666777),(1398,824258248953725061),(1399,66498890031610683836121220),(1400,508929300297359377),(1402,4612194980714644938793),(1403,508960089106292761),(1404,7047444454062500708488),(1405,103366241173637),(1406,68726725320740),(1407,3136320334185749331972),(1408,508960089106317320),(1409,62128917159968),(1411,68727060865109),(1412,9076766473646993752159),(1413,46733808074805),(1415,69825498669088),(1416,106115355779217),(1417,1787959290313760772),(1418,869291495843684413),(1419,4685981958111746252841),(1420,6107603012),(1421,1837530776884428881),(1422,65289669037080275546341511),(1423,69825095983130),(1424,34155475169369098644021280),(1425,9798975495),(1426,69827176046639),(1427,508967237811044429),(1428,9261373529272213880982),(1429,16980123760),(1430,495452590638030889),(1431,3173083187703512612868),(1432,539807146797449369332682391687),(1433,19042611016973841802141704),(1434,37480722248671019093557292),(1435,508942496047636512),(1436,7315562573),(1437,745557),(1438,30238717452307),(1439,1837530776884428832),(1440,47832917008403),(1441,34088551653395),(1443,105559626096665),(1444,13221855373),(1445,990910129817329812),(1446,35737148137504),(1447,122604070322238),(1448,9408812373322977894601),(1449,117110136283270),(1450,55531042119757),(1451,8485894127209840713753),(1452,8389099579),(1453,69822679752751),(1454,1024059),(1455,3800421132488487018521),(1456,328785314934104086),(1457,40134926139417),(1458,4685936903971114770473),(1459,9408965508355497582782),(1460,77078245444448236198174892),(1461,69825296998447),(1462,454917444138770437),(1463,33853243727977340482420752),(1464,22542136057873),(1467,167679415926828),(1468,33852284393686771224117264),(1469,1040453574143418569),(1470,981902929958609095),(1471,139104395894871),(1472,25390246441303524050518020),(1473,103366375415956),(1474,9076798001594171465878),(1476,118209782145156),(1477,22542136057861),(1478,1139540462862303419),(1480,247725470584791078),(1481,56631627227183),(1482,8389009453),(1483,68726255427661),(1484,8389140539),(1485,37783064221886989923090448),(1486,463901000940683272),(1487,68726255394893),(1488,68727664844877),(1489,59380540940324),(1490,454910296843141124),(1491,869290396601188404),(1492,463924644199129120),(1493,1139516820879220884),(1494,11953868506667541897220),(1495,105007051849766),(1496,59380540940356),(1497,1139516820879220900),(1498,787368252881775604444546121774),(1499,69825297080375),(1501,69277554966592),(1502,1071983720276877513),(1503,9408924972110828986569),(1504,990910129817288852),(1505,69823350923296),(1506,360328107062009881),(1507,572024229395554336),(1508,563009333827764284),(1509,108312969494662),(1510,247720521641435143),(1511,631425591586592153365460287678),(1512,454889953395154949),(1513,1040449725718405270),(1514,35737685041184),(1515,968378385771700374),(1516,463926292258414633),(1517,58337607564899076342235230),(1518,74357129229057801099329671),(1519,972895727079120967),(1520,972895723387936791),(1521,67103352950408152362049574),(1522,70126220906306276918108296),(1523,72846304000439192561197192),(1524,68916741670855888258367620),(1525,55529028624425),(1526,6510207008),(1528,1824027674583752780),(1529,1783495277937418316),(1530,70126220825214540153864254),(1531,563012082606932016),(1532,77078245480477032680317118),(1533,436900845800595473),(1534,138000857333908),(1535,9076798001593969074199),(1536,70126220933327874010955926),(1537,563012082606972996),(1538,486444291670548557),(1539,968391031363379333),(1540,8389492827),(1541,562985690770808864),(1542,8523395679932774949014),(1543,574473094970082794893887996036),(1544,609136625549358428175966994566),(1545,72846340893919642727358599),(1546,4868352776762445137906007257776264),(1547,8560262142083443769477),(1548,574473094970082798742581878982),(1549,7969952822025031950483),(1550,463901001410486308),(1551,65289669010057028514799751),(1552,67103352950434537419497510),(1553,8191327264457543311495),(1554,8523395679932774531204),(1555,1144046262788169902),(1556,436892599463739424),(1557,3800484178484821090336),(1558,563005485335814217),(1559,1067478469435760772),(1560,12027664488512367419431),(1561,277331515718200808123054522372),(1562,574455261469352824184439570457),(1563,463906499438460975),(1564,463901001544548359),(1565,2089231806845254059076751080964100),(1566,56631426162767),(1567,2555860939762476901350322098241609),(1568,9408978992213727289513),(1569,1148538315999994054),(1570,88255311515560969450618884),(1571,6778691589),(1572,631423777164660361275428536358),(1573,563017030878896181),(1574,1076486768202145926),(1575,1013431426489106636),(1577,6510329921),(1578,571992890830938144),(1579,100616454529047),(1581,1035950524204638342),(1582,905307647540011140),(1583,7969898762884168753285),(1584,9335065929974743072916),(1585,6778691657),(1586,454910296508121096),(1587,4990042282926429514369593045598345),(1588,74356907723996135383269511),(1589,74357129233564152391721113),(1590,508960090515644448),(1591,7969961822626344386713),(1592,62128916733969),(1593,99517815898244),(1594,1035950523265114246),(1595,4990042280206309504225034221305990),(1596,609136020532996765652469596294),(1597,508963389319012425),(1598,495452590638030895),(1599,463918595744276548),(1600,972865490711117959),(1601,37783101318056913930887174),(1602,7969880755084138324101),(1603,30226134187202777844858884),(1605,8412530547011919970436),(1606,10805321822),(1608,12684615805),(1609,8892375604550803300525),(1610,62128917299273),(1611,1085497268072390820),(1612,9076770979996407218326),(1613,557139516457718221803860828308),(1614,74357424264358147099312296),(1615,572019281391935567),(1616,1842020078028251140),(1617,232759931426677612220204130308),(1618,161084493905996),(1620,1031445275377049801),(1621,454917444139032612),(1622,8449622216635707965641),(1623,9408965508355497320620),(1624,1035925232349929606),(1625,7969961830873688367239),(1626,68723839180832),(1627,6376087637),(1628,391858252256043033),(1629,9224480049372071608498),(1630,990910679573217413),(1631,6510215193),(1632,887312492832915590),(1633,6509764630),(1634,53330676228118),(1635,117108257234996),(1636,8302025742199402438809),(1637,9076883578784056991945),(1638,9408884439714182586569),(1639,8302025743298712903840),(1640,8781695141208057897161),(1641,4362526773),(1642,8523368657784919343254),(1643,70126147096801536703266948),(1644,7933005268139210096788),(1645,1031427680908943508),(1646,8449581680390569533588),(1647,574468863618817452035002777672),(1648,8707908163812835532964),(1649,9335178527112722751676),(1650,9076770979996205965462),(1651,572010484829003801),(1652,972894631594926228),(1653,436884902143926289),(1654,8302007727800557535380),(1655,9076798002144061571207),(1656,1080994217999245484),(1657,8191327264457945718919),(1658,68723839262773),(1659,9335137996365948010660),(1660,9076770979996205637767),(1661,4686035998007800373303),(1662,9408852905719624155286),(1663,1139528917520589001),(1664,70126220505421030774726681),(1665,70126220906298579530875015),(1666,1130525566757953671),(1667,35738289143833),(1668,68723839320089),(1669,8449581680389965119635),(1670,572025879736934462),(1671,1031444175731146949),(1672,8449599694788474871961),(1673,968373436022988947),(1674,35738154827793),(1675,8302007728900203028615),(1676,1040457421158785193),(1677,571992890830938160),(1678,65289669010057028514816133),(1679,8781695141207319584934),(1680,563017031214440493),(1681,571992890495352854),(1682,571992890495377430),(1683,508967235931873297),(1684,1135039063399170237),(1685,9076798003793396162695),(1686,508967236401635369),(1687,562985691106394148),(1688,1040449724912705683),(1689,8892362086054467592393),(1690,53330676531260),(1691,67405584369311056089612424),(1692,534855084371945943980223701127),(1693,4990042282019735149658621567631494),(1694,62127776063527),(1695,9076798003793396162710),(1696,9076784491345178968159),(1697,76473450452711899523522708),(1698,105007722962976),(1699,1031441426146336915),(1700,7969898751338826875015),(1701,139103255044183),(1702,7932955736241568268438),(1703,13503584177088541343783),(1704,91816133935174),(1705,1148524020133838998),(1707,609136323133165828765366542398),(1708,959366238378950809),(1709,972885831676248197),(1710,7969961814377993674887),(1711,1144037465621381325),(1713,100617461989524),(1714,463893304023654407),(1715,7933005268139679883414),(1716,30829748465705265861550086),(1717,71335072983970160288530573),(1718,1031424932129874068),(1719,423386197419933718),(1720,99516071190662),(1721,1144046262788145329),(1722,626466878298031264889001279512),(1723,1040435979809603750),(1724,591805464962424588981524570308),(1725,1148550411634647238),(1726,589329584920792348176835461254),(1727,38386715538020300621275180),(1728,314463066513410176110477492228),(1729,34156213048131548558516238),(1730,83569393803297),(1731,901253294632539205489865859109),(1732,423386197889835033),(1733,68727664451629),(1734,69218862422772157221511304),(1735,8302034750497363517593),(1736,8449626711987856973988),(1737,8302007727800893153481),(1738,68723033915437),(1739,131957436235919),(1740,1040433780786299047),(1741,9076667382909313130665),(1742,4362280982),(1743,74659582035878196790231193),(1744,631424986976139899957829845014),(1745,65289927183388373549236359),(1746,9335065929424987136153),(1747,116010624778388),(1748,1031442526463664276),(1749,9335083936124767641736),(1750,62128917061649),(1751,490936345016475718),(1752,8560104498502420471974),(1753,70126147164364328548991125),(1754,572025879535558743),(1755,7859218305040390627481),(1756,1031430430090764457),(1757,1677860872),(1758,70126220505421030774784055),(1759,6235720156976914792583),(1760,8449599694789079015572),(1761,8560320698774741164228),(1763,69825498636320),(1764,131947905663049),(1765,7969754636150751002757),(1766,995412079304810661),(1767,67103352950408151892246566),(1768,1139534415213011092),(1769,65289115526652428863848584),(1770,463901001746030614),(1771,47833453633555),(1772,463918595274121235),(1773,33539064520742),(1775,495452590436966473),(1777,47832447000584),(1778,9408965501757622247602),(1779,9408979012556504359090),(1781,116560313360519),(1782,4649011904371877331020),(1783,508962288800735305),(1784,66498779337646440900370566),(1785,47832447107091),(1786,563017029335531597),(1787,7969961813278951940243),(1788,423386197419933721),(1789,8301994206003069091976),(1790,6510215185),(1791,6510157841),(1792,8818336396986193051784),(1793,1139534415213011140),(1794,307043285955912527111399260236),(1795,139652338819167),(1796,131956697178148),(1797,84023517582450822507331602),(1798,17046675516),(1799,999917878961823879),(1800,1080917243191697440),(1801,999917878961578119),(1803,69826371084375),(1804,314470926228392185669124931588),(1805,38386900045993434027507756),(1806,4027015221),(1807,1080990362929848399),(1808,30829305680793252013326340),(1809,1144037465621504206),(1810,5152341173534926836468239774138518),(1811,8781695141205171814550),(1812,21762140573662811898560516),(1813,17531416839961858464342022),(1814,508967237542551600),(1815,1819489987276906528),(1816,436896997912944708),(1817,495452587550883862),(1818,495452587550908438),(1819,999917878961954963),(1820,55528894382121),(1821,1000329907432803624791153582105),(1822,968389931113570457),(1823,572024230469533775),(1824,74357498236005668642668679),(1825,8560329705974398263431),(1827,1031424932129742981),(1828,8191327264456335212694),(1829,1139534415213011077),(1830,27203967239142594794635270),(1831,131947905491009),(1832,990909029500002437),(1833,1022421581635739802),(1834,119860794851527),(1835,9076870067985174806567),(1836,963883583378350217),(1837,1148550411634647206),(1838,7859218306690127929497),(1839,34155733477830425617817632),(1840,9076870068535266394247),(1841,391853303446970393),(1842,2069028632356399463574783756935207),(1844,9076766458802244731033),(1845,463904850171043881),(1846,463901001410486280),(1847,972865490711109768),(1848,314473646016419480950440149036),(1849,37783101318059662709833774),(1850,38387490341792246518718486),(1851,8301994206003068993669),(1852,8301994210403799998597),(1853,7969952794534355206277),(1855,97926681115946059326627910),(1856,3210048751038498021398),(1857,3800421132487614603289),(1858,51682885427219),(1859,968391028141875336),(1860,7969961814378463568008),(1861,28715308994614063085436932),(1862,896271856888840265),(1863,572008833883758630),(1864,391851654649405465),(1865,1085493418036633764),(1866,77077913330979720920457388),(1867,1107989974220185766),(1868,4685936913316963606569),(1869,55531914371117),(1870,70125630574459423940616337),(1871,31131795439656287464644612),(1872,222105711386670),(1873,436884902143983641),(1874,30225285519868054475153412),(1875,68723839320112),(1876,968378385771577497),(1877,135802303979684),(1878,1004372540053184550),(1879,328789163828871193),(1880,38085295888475773427105836),(1881,1035941177416278183),(1882,34156250045217882449068076),(1883,69827377856572),(1884,4686036006804967137335),(1885,162179173105668),(1887,131947905490976),(1888,34156176249234388490338350),(1889,7969714099905612619911),(1890,17531453733450004876681220),(1891,810742502202318997),(1892,172880058922299996417120099891054009958404),(1893,34088820334630),(1894,572024229798355023),(1895,30226244885681618611650564),(1896,25993897608793307228454916),(1899,53331481927712),(1900,69826370871355),(1902,40134926082070),(1904,360328106927792153),(1905,283753167957860360),(1906,143617668984422448746939432964),(1907,508942496182009897),(1908,860249655597301801),(1909,68726724976693),(1910,980486898678163469707078221865),(1911,27203708975711765798461486),(1912,508942496182009901),(1913,62129789599789),(1914,14905541230836763295776),(1916,30829748429675369062522886),(1917,68727664943181),(1918,52232104517700),(1919,1819524072808636460),(1920,572019281995808830),(1921,67627347927078),(1923,534852968530387177593373868164),(1925,56631426015279),(1926,7969952790685863182469),(1927,2398355985748178935849),(1928,5704851461),(1929,7969898772232433369169),(1930,508950742452011053),(1931,47831507476487),(1933,62128782958640),(1935,10201341985),(1936,37936372719621),(1937,123616465476733266517180420),(1939,572025878461669447),(1940,572025877991931983),(1942,131945757810729),(1943,16979329088),(1944,88859811120683203371794438),(1945,22541666271239),(1946,68726724984891),(1947,864791187637411865),(1948,12953026656),(1949,508942494772543496),(1951,4362510372),(1952,55529699713065),(1954,72846304040972138493558980),(1956,815235655193903236),(1957,9261373541367915528358),(1958,68726725025851),(1959,15101075580),(1961,33551455035462749084246022),(1962,1148524020133937302),(1963,74357498236005667501957255),(1964,9076667379610442629270),(1966,252556090025577527100190015492),(1967,62129655373895),(1969,490917101146767368),(1970,572019281391763503),(1971,314454301432251563378183651334),(1972,69825297096763),(1973,9408695262138332397718),(1974,571987392802971689),(1975,9335137994714801275044),(1976,30240126869509),(1977,68724644683836),(1978,441397847418920998),(1979,8389492787),(1980,17113776240),(1981,139104394936384),(1983,1144053406526062688),(1985,140204711870528),(1986,17114832960),(1988,3557138473),(1990,495452588557656105),(1991,16980385904),(1992,1139510768799842358),(1993,1139542662220480576),(1994,1085497268072390852),(1995,508966136890007593),(1996,906210194089666827543739220009),(1997,16912474220),(1998,106113677393944),(1999,869299194304921649),(2000,1819489987813892140),(2001,69827377356839),(2003,237713202851774116047855476780),(2004,68726724984883),(2005,8322285632),(2006,4685981958110337048617),(2007,14905478154053499658272),(2008,9371846778645937561682),(2009,7121294493398921978023),(2010,1085493419445690537),(2011,1085493417432424617),(2013,103366240927798),(2014,68726725025845),(2015,67623992074276),(2017,68723503702052),(2018,4612176966316739493941),(2019,5608458778882961834008),(2020,17114603644),(2021,562985691710447648),(2022,1148541612923519040),(2023,1148524020066385974),(2024,1148541612252430390),(2025,1031427681043259561),(2026,7969898772232432918537),(2027,37222765392544992020978127761417830536),(2028,1040432131384615062),(2029,508942495712141344),(2030,131406270963909),(2031,10847144917140509089798),(2033,1013416029232005144),(2034,67706967156864590407270454),(2035,8449514115399096279176),(2036,6494042136800291659911),(2038,1139511323186806948),(2040,572024230469156911),(2041,12214345781),(2046,16980385856),(2047,572019282331172911),(2048,2361467000100808409132),(2049,10773348929249242054660),(2050,628947897750361596845895303334),(2051,9372053975570247237780),(2052,954863736451145863),(2053,9335097462319832473769),(2054,74357830281905344559308966),(2055,572024780225306694),(2057,70126147164364328548991108),(2058,74659729681894429093699748),(2059,279805279438555332391464910852),(2060,62129655373872),(2061,4685864843627626668057),(2063,572019282331312175),(2064,40133852315655),(2065,508967236468842544),(2067,77077839584549018143350918),(2068,1112516666678870180),(2069,9076694401208206639236),(2070,1035927981732978822),(2071,70126183859670450447646854),(2072,4648867771589668995111),(2073,311980235037594166445973274646),(2074,8560226109437797523465),(2075,7969817686545534091396),(2076,9076622340864584392851),(2077,255033179546521786635035754500),(2078,69825632911422),(2079,2400521),(2083,27204041026120537021349913),(2084,436889300593090577),(2085,53329065615377),(2086,571992889958408224),(2088,131949919068263),(2089,270245117787709446),(2090,1080995317645164711),(2091,851279296895164548),(2092,8560320698774204096645),(2094,8560329707621518287023),(2095,2751668241),(2098,53330676514864),(2099,19647295310230786880356356),(2100,2515298598248603998723620597235756),(2102,70125372315538792245166215),(2103,14942245545809868374022),(2104,4685981953712290521136),(2105,4169401049959085973511),(2106,508949093990056004),(2107,1040457422299799716),(2108,9408884439714383716527),(2109,270245118056177705),(2110,328789163828887559),(2111,74357498236005668105797767),(2112,40134322102289),(2113,40136536694801),(2114,1139540463332327612),(2116,508967235126427693),(2118,29140413915141),(2119,4706034071859284243751928628248601),(2120,29319661201414748022816772),(2121,1040432131384614935),(2123,14315123807345938309124),(2124,74357830277398995616235721),(2125,124807321936022),(2127,69825095983126),(2128,47833118335001),(2130,3557064723),(2133,62127776047141),(2134,139104395182176),(2135,88859811120687052333850660),(2136,139103053717710),(2137,70126147164368727669645445),(2138,1736791),(2140,105015844151468),(2141,222105442885678),(2142,9076622334260735811609),(2143,62128917127233),(2144,1080963973643771957),(2145,8560329707623531487365),(2146,1040437629076996246),(2147,1139531116745236676),(2148,4648867771589669068846),(2149,53332152868889),(2151,125348016988201),(2152,116011228913830),(2153,8486403073003550941265),(2154,3800452665382795665449),(2155,139101174472756),(2156,846776247694762153),(2157,9224480046622621474994),(2158,864791188107345973),(2159,8412363878087015538769),(2160,572010484829044787),(2161,53331213230105),(2162,959370086871089305),(2164,40136536825881),(2165,14905541203348301398060),(2166,1035911484024823841),(2168,684626314707345432),(2172,4685981958111276752969),(2173,8449599694789079015577),(2174,1040435979809603719),(2175,74357461319995124302078087),(2176,4685981958111276490793),(2177,752170964343382110),(2179,14905478154053365456928),(2182,69825498636313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7143e890ff1301 0x7c1d78717038b 0x1a8c35586a70996 0x3c46648c610d3a) (w 0x142ad80750a62 0x1c440f401f9a96 0x57479683808457 0x27dc39a434b861e)) (q (w 0xf660ae8b36873b 0x1adc15781db1c75 0x236407f8831073a 0x20fc017815d1b3a) (w 0x71221bcb53106a 0x1aac35384cb075e 0x2b34630869d0d46 0x21920e2c52f0ab6))) (q (q (w 0x3a846c044b18e1a 0x4a403280ff0e6a 0x57478b904d025e 0x7c3fd848f102e) (w 0x35cc4a7401f8316 0x161c20b870d0932 0x3c1f581d50106 0x1c5c0e280eb01e6)) (q (w 0x288a0e2c6010a5e 0x3c1658c81061e 0x17bc63086ab077a 0x156c2988cc915d6) (w 0x2f61a780bc8933 0x146a584990ff5 0x62c247834f003e 0x130e07887fa8933)))) (q (q (q (w 0x206a24cc0050932 0x1aac1de800f18d2 0x2bac2f78c610d3a 0x1fec2ad85311992) (w 0x126400f80051a96 0x19321dec0050986 0x346c3b887d504f2 0x71c18787670ede)) (q (w 0xa8c155824d0596 0xb6c46f85750076 0xd3c4b98e9105be 0x1d42ea8105091e) (w 0x62c00f81e5000a 0x1adc74b448f877a 0xcd44e684b10933 0xd1c68344b1867a))) (q (q (w 0x12c618784b10987 0x12c43868b8310c9 0x1d4607f839c8963 0x5746ce8ef50206) (w 0x12623b7c85510c2 0xcd44e6876f0986 0x12c47dd830f067a 0x146a58075091e)) (q (w 0xef40c58b7f003e 0x36748498864891f 0x74c24c44b18e1a 0x36743a88ea08987) (w 0x1dbc017815d0ea3 0xd442618855001e 0xe743bc476f868e 0xc8c1388fd910aa))))) (q (q (q (q (w 0xdfc07d810301fe 0x5746ce8bc306fa 0x12c43b7882b0fa3 0x123c07580f32142) (w 0x352c03a8b7f077a 0x7140c5801f000a 0x352c03a8005003e 0x1bac2e482ce803f)) (q (w 0xef61e085d0838b 0x71400781d91301 0x133426583c11a1e 0x318434e86a30d56) (w 0x16ac29880f11992 0x42843fd41d98ab6 0x140ec87fa891f 0x12c603a801f1a96))) (q (q (w 0x1fea1dec1a90779 0x76438b88170696 0x7c6a5818b000a 0x3cb40fb434b80ea) (w 0x5fc40b87fb00e2 0x7641a5871705a2 0x7c6a5818b000a 0x43a421b41d980ea)) (q (w 0x140ec87170962 0x207c03a8d4b0316 0x343c0ea907e83b3 0x1a7426684cb001e) (w 0x430c2d58acd18c2 0xd2e29880f10bf6 0x29e446b8259040d 0xac400789cd0436)))) (q (q (q (w 0x30d221bc69f0566 0x2734247880102ba 0x17ec805830f066a 0x714247c19f0b56) (w 0xd2c2ad8d6d09e6 0x346421b8d4b0316 0x430c8058005033e 0x7c2d581d90bf6)) (q (w 0x1adc35641c580ea 0x10dc2e686e3091e 0x16ac2fd900b033e 0x1f7403d8206886f) (w 0xdf41bd816104d2 0x13fc83a8e1a891f 0x2f40e388d305be 0xc8c18987710ece))) (q (q (w 0xddc1a7901f091e 0xaec0f284bb0b16 0x1754850802f033e 0x75468c83970bf6) (w 0xd443a88c34817b 0x2184432815d0fa2 0x10dc7e980bd1002 0x139c007802f03aa)) (q (w 0x1c5c39881c501d6 0x184c68c900b2186 0x17ec2d5819f0b9a 0x352c0ec80050696) (w 0x2f60c58075003e 0x57418789ad0409 0x3f4c05f88548317 0x3ac00781d50316)))))) (q (q (q (q (q (w 0xb543988887038a 0x17341a580bd100a 0xaec0cf8d190e36 0x1c5c861900b000a) (w 0x352c2ad81d90bf6 0x2f603a801f0b56 0x3c25183eb081d 0x14bc64d90c701d6)) (q (w 0x140d48d4b0ab6 0x17e42e587470c66 0x16ac05e9077076a 0xa12002c075003e) (w 0x7ac204401f96ee 0x2f61cf8c0280eb 0x145a0c5c119120d 0x161a0e2c5810a52))) (q (q (w 0xb920eccc010e0e 0x23478642d59d66 0xdde0798a9e8697 0x10de26485230a2d) (w 0x39241a385670df5 0x1344633448f85ca 0x13ce07d812a8963 0x19541a144ff8a42)) (q (w 0x162e60b800e8687 0x7ba398c96d09b1 0x6cc77247478026 0x1dbe3098c4a8ea3) (w 0x224c45887db1109 0x10c431247d19152 0x113c34885008fcf 0x13c0ee47ff987a)))) (q (q (q (w 0x208a418c5ed0bd6 0xc7c585483d8976 0x21a4002886a907f 0x4b45ff8406908b) (w 0x19c1528ed09097 0x4a409782c10062 0x213e0028820909b 0x1f7a428c031025d)) (q (w 0x23d640e88dd82ce 0x213a483c04f05dd 0xf8428b49258976 0x118421d8426929f) (w 0x18f478186f692a7 0x15fc294894e92db 0x25ce0c489b8929f 0x25ee2d58d990be9))) (q (q (w 0x4bc3f089791069 0x20445658a8e8fc3 0x20d63fe88050fba 0x4aa4bcc3290325) (w 0x17d2115c0fb0456 0x25f635a85170d4e 0x109a4e6c31711a9 0x1ac40e249e9950e)) (q (w 0x27de34c8b28838b 0x288e193832f06b5 0x146428e85490b11 0x15c432186fa8a93) (w 0x29ae19688ca94af 0x29b665a8b990ee9 0x2e92058c4710161 0x311c094812f0062))))) (q (q (q (q (w 0x35ec0278e5a950f 0x2ab6195907a951f 0x164a559c6ab19d1 0x2a044fe4ae782c6) (w 0x184c36f4aeb8352 0xc400a8afe95e7 0x4a409784df09b2 0xadc08d80e4960b)) (q (w 0x1aac28b40e589a2 0x12ec42b4b0d8d3e 0x12ec4354b2990b2 0x18a25b9c845168b) (w 0x2c9a314c77b0f96 0x15bc87c4b27890e 0x1afe35f8e7296eb 0x1afa5bfcb5d0dba))) (q (q (w 0x36409046bf8d82 0x13042b988c0970f 0x1a3c3b785d2971f 0xc8416282c102fe) (w 0x12ec002888a8edf 0x366c86c8a32974b 0xbb25dccbd7055e 0x33e42c542ed8b0a)) (q (w 0xf9c35a8d310a5a 0x1e5c7ba87709787 0x7ba5f7c3db15fe 0x6160c28ba30446) (w 0x1f3c16e82ab0ee1 0x12ec5f7864f1416 0x30d63158c9697df 0x311e30a86771cfd)))) (q (q (q (w 0x237a185c30b0aed 0x31d428e48df869e 0x132435c81191426 0x59462a4c518a4e) (w 0x318631885d098b3 0x178a633c4bf1c15 0x1362634c1c307aa 0x315c5154c75897e)) (q (w 0x1362644c63d1a1a 0xcb457a4c8f93c6 0x2dde5bb828295eb 0x148264dc3530b61) (w 0x30c42ee4ca7823e 0x16045384c318bbe 0x352e1878c8e9a33 0x1af41a789af1a35))) (q (q (w 0x3556019812a935f 0xc2a6b0c2af1bcd 0x13c26c0c48508f6 0x1af45004d998a46) (w 0x366e3cc8c309403 0x18426e2c2af1bc9 0x37762fa85eb03a6 0x378624585690b21)) (q (w 0x33ba6f2c57f19dd 0x1a342824de78afa 0x38561578a9e9bd3 0x38ee39d84cd0611) (w 0x25fa722c6cd21b5 0x190c4844dc39b86 0xcbc36d4e679e36 0x13c273ec77b1ce6))))))) (q (q (q (q (q (q (w 0x12c5374e9781de 0x30aa75ec2af157a 0x1ce2615c5a71e16 0xd0a39cc06700b6) (w 0x9f47164ed187da 0x3b561da8cd69da7 0x337276dc62d0b95 0x9f40f74ed59daa)) (q (w 0x296e3478a5a9dbf 0x3d62772c2a51a5d 0x2a3445c49999332 0x150c2348d0e9def) (w 0x1ad42648c250a3a 0x3c260388b9c9e0b 0x159c785c0711095 0x1ad41f68a389e33))) (q (q (w 0x2ee635c8bb89473 0x1784477824d1d61 0x88c1c04eb18b4e 0x16c4f94f1d8452) (w 0x3c961a388e293e7 0xb12795c5ab14a1 0x133460d4f2d865a 0xfac03e84129837)) (q (w 0x3d0e30e86de9e7b 0x113c24a4f47865e 0x2d227a8c5970b26 0x40cc16d4235846a) (w 0x3d6e21583ac9693 0x34fa68ac3271a29 0xf9c7a24f618afa 0x3a5e1db8e969e8b)))) (q (q (q (w 0x3dd626680eb09dd 0x3df6110821f0589 0x3e0601380dd001d 0x1de2325c64b0b2d) (w 0x44c28e4f8797e2 0x108421285629f17 0x37e453485069f4b 0xeec6764a69820a)) (q (w 0x3ee600480f499db 0x32262f181b11911 0x32ca4c5c2971315 0x25bc7cc4cb387e6) (w 0x3e66155875092df 0x164a7ddc2770cfd 0x11fc2c84fc192ba 0x152e2a586ac88ff))) (q (q (w 0x3f8606c80dd0a36 0x151478280e10d59 0x13247f084ef09e2 0x3b42070c5ab0d6a) (w 0x18b47ca4ed18d6a 0x38600580e09e0b 0x3fae6218d2b07f1 0x3fbe033805b1369)) (q (w 0x3fd626485270a2d 0x14b4635c6b918d5 0x35ec54783f69fef 0x12fc3a882dc9ff3) (w 0x1ad47fa4ffb8d2a 0x40461a786f6a017 0x55280ec62f1f29 0x282c61c50258b4e))))) (q (q (q (q (w 0x145c1e485dc9873 0x17c2819c4b90d22 0xf9c2d585f904be 0x1996332866b0d6a) (w 0x1052820c27d1d45 0x23462e50439796 0xbf615582fca08b 0x3b426afc4211abd)) (q (w 0xbec37c4ed18bee 0x102401a83de85f7 0x11e42c8504f8806 0x29a830c57120b7) (w 0xfcc66a42398472 0x31560b58c5499ab 0x1ae415b811b05d5 0x20c1f28d8ca0c7))) (q (q (w 0x2b3e0778acea0d7 0x109a83ac6b50a35 0x8942df507b8ab2 0x3ee60068fb88b7f) (w 0x36e27680db0aa1 0x2f0283fcbf30b25 0x24a46574bc18782 0x98613080b29253)) (q (w 0x19aa843c34f12d9 0x2e245e9508b84c6 0x6946b15093876e 0x3a55bcab701ce) (w 0x425606c801b007e 0x1acc38486a505cd 0x34c41f39042a13b 0x11343ff50438a5a)))) (q (q (q (w 0xbfc11790b88fff 0x4ba851c2032143 0x18ec72b50a79242 0x395e13e8d2d03ea) (w 0x22ea224cd6b0891 0x11a45fc4d6b8fa2 0xfac7ab4bf987ee 0x134c4b143eb8d6e)) (q (w 0x173411d89c889a7 0x404c2fc85ab034a 0xbba4b1c5ab034a 0x1adc0eb8a4f04c6) (w 0xbfe17f8b82949f 0x37c17f80e31549 0x2e0c06c8aa481c7 0x38c3568303060e))) (q (q (w 0x38e15785ab0d6e 0x258a17fc32710d1 0x173411d82cf01d6 0x16ac0eb821b034a) (w 0x2e071800b055e 0x2c15780d905d5 0x8ec16749638d6e 0x86a11dc1a50b9a)) (q (w 0x258c11d90139542 0x1adc071800b0bda 0x208a005c2af0b56 0x192c49340e3a16a) (w 0x36cc1f5800e92c7 0x69411d85cf0052 0x42a600582af0b56 0x132c6878edb084d)))))) (q (q (q (q (q (w 0x13417783070d5a 0x86c15785e907ee 0x38c2d587a91926 0x3a183c6550d6e) (w 0x1ea60ed85e98352 0x1ea476dc9fd001d 0xc1c2f887a983b6 0x1adc07185ab0016)) (q (w 0x3c0d48eda860f 0x16ac3d485ec9db7 0x1ea635b80e30016 0x69411d84e70b9d) (w 0x2924382893f0d5a 0x29440268a4f05de 0xabc2d58edb03b6 0x1ea435b80e30016))) (q (q (w 0xfac82c800e8477 0x16ac3d4823b060e 0x2c76d423b8016 0xfcc7ab43078b56) (w 0x195431c43eb8d6e 0xb3c2e68427066a 0x3c0148bcb077e 0x17a42e744e78b56)) (q (w 0x42a410d86d109ce 0x1adc2f885eb03ae 0xfac183800b055e 0x18e2273c5ab0476) (w 0x1ab40eb900d0dc6 0x109c36884cf0436 0x17346d983bf059e 0x42a400781a90b9e)))) (q (q (q (w 0xc1c00582af0d6e 0xfb41f385ab07d6 0x20aa005c23b09ce 0x267a11dc00b0bee) (w 0xefc6304307899e 0xdfa273c1a9084e 0x418c00745e982ba 0x1adc18384e70cab)) (q (w 0x2c2f282af0b56 0x1262371c3ed07e6 0x1f8224cc00b0bca 0x1c823d4c83511ea) (w 0x2c2fb8635127e 0x17423f0c4990dc6 0x19541dfc1a9077e 0x2c2f285ab0fc2))) (q (q (w 0x28c11f47e187e6 0x40ac4f081a50c6a 0xd94519838320c6 0x1adc24c87e1055e) (w 0x1742051c00b0bca 0x2a7c57d80291a52 0x1adc831902b0352 0x17942fb82af0b56)) (q (w 0x28e37180a30016 0x1adc522812105d5 0x1304282423f855e 0x1e2c3c987731942) (w 0x5c7ad848508f6 0x9f44de8eaf178a 0x28cc06c89ea8707 0x21a411f8d7705d6))))) (q (q (q (q (w 0xabc35b88070706 0xbaa24cc8890792 0x21e424c8e4712b6 0xabc35b85af106e) (w 0x2c2f285fb0bf2 0x40e481544998146 0x21ea282c2af1c8e 0x20e4404886b21d2)) (q (w 0x3abc43d46358976 0x1b8e25d88391012 0x1266051883d0931 0x20e440489bd10f5) (w 0x224425d889c8fc3 0x2c2fb80a30932 0x24b454a8d768147 0x207a11fc2af047e))) (q (q (w 0x16bc3fd88170706 0x13541e485fb0bf2 0x179411d85050146 0x3bd21c1c6b70016) (w 0x934328822502ba 0x1ecc3b1867b032a 0x1e2c3c987910c26 0x5c23d8f5b0ba2)) (q (w 0x289c7578bc502fe 0x21ec3f0827d072e 0x16bc1c188391012 0x17e415d85ab0baa) (w 0x28c26a83c90bf6 0x2c2f286b70a0a 0x141411f881d0476 0x28c35b800b0bca)))) (q (q (q (w 0xef42a2857a847f 0x153c0a643839782 0x46c39d8e3b0933 0x1ab41c1800f0a0b) (w 0xfcc1f684c916a6 0x16ac35b80a3047e 0x141435640a3855e 0x1adc2d582af0992)) (q (w 0x1b842228d28847f 0x2f040d483bd059e 0x11bc381908a8707 0x76c29085f51a9a) (w 0xe0a282c6b7023a 0x8fc007438381e6 0x132435685050706 0x17dc15785ab0d6e))) (q (q (w 0x25ea11fc0a30016 0xcc44f083839542 0xabc35b8b8313d6 0xe0c10d45058146) (w 0x24b44f583030af7 0x283c07580a3055e 0x1baa181c5ab0d6e 0x1adc2bd45e58abe)) (q (w 0x20b22bdc0a3055e 0x1fec002827d1442 0x208c40b881d1056 0x8fc00585fb0bee) (w 0x210487488848ca3 0x20e479d889c8dc3 0x1cee0d28d908e07 0x24fc7b581150ca1)))))))) (q (q (q (q (q (q (q (w 0x1adc0ed85f50cd6 0x28c00585f7055e 0x1cec2bd82190842 0x15ee28285ab0776) (w 0x15ec0078e470ca1 0xb9a2bdc3030a0a 0x1adc10c866b127e 0x17d480981db055e)) (q (w 0x15ec079800f03b6 0x2c2fb82af0d6e 0x1cec21083030146 0x422a2bdc5ab0776) (w 0x6944e44651927e 0x109a39dca3313c2 0x21dc32e870521b6 0x18ec5b988751226))) (q (q (w 0x39148454705868e 0x288445f47e1884e 0x210c45e800504fa 0x244c37048359142) (w 0x72438146e1906a 0x3bb403887bb0ed2 0x1441c887b113a 0x3b6437b86c30dc2)) (q (w 0x112c32e88351226 0x98c39d87050fc2 0x17542d782d3068e 0x15ec2fb85fb055e) (w 0x76c2fa863b005e 0x8fc05185ab0d6e 0x76c173800b0bf2 0x8fe3fd82af0d6e)))) (q (q (q (w 0x8fc131c1151525 0x3cc70a423f855e 0x8fe181823f001e 0xabc87e8aa10e75) (w 0x16ac35b81db0bea 0x2a8c39d43038146 0xe0a2bdc6b7154a 0x2bec19889e1066e)) (q (w 0xc0c2bd80d9001e 0x28c15786b70a0a 0xe0e08e8a928607 0xc242a78cfd0da5) (w 0x28f407286ad0a6e 0x2884404430989a2 0xabc35b8309113e 0x208a184c27d0976))) (q (q (w 0xc2625d83090236 0xc240888ab71535 0x2c2fc85ab0d6e 0x8ec181823f0146) (w 0x98e131800e8613 0x1b8a282c2af1c8e 0x2a7c0bf800f023a 0x9f42fc82af059a)) (q (w 0x141400585fb0476 0x1f0c4f2454f8612 0x35340d88a271026 0xb3c187837b068e) (w 0x15ee13e82af0b56 0x23e42fa865105dd 0x7bc00780530362 0x5fc0d481a503ee))))) (q (q (q (q (w 0x17dc15785ab0d6e 0x18d2328c0a30016 0x14142a786510af6 0x17ec18185f90612) (w 0xc2611d827d0016 0xc2400585f9103d 0x27ac56e8a9a8613 0xc2440b454f855e)) (q (w 0x2082184c00b0bf6 0x20b2184c309047e 0x17d431d867b1906 0x395c01b81b108f6) (w 0x1adc038812b144e 0xc9c647457b84fa 0x207c2bd88130c6b 0x39c282457b9042))) (q (q (w 0x20dc31a88408ca3 0x28c2fc85ab0af6 0x2c2fd823b047e 0x207211dc3090ca2) (w 0x2a6a11dc23b0606 0xc262828ab70ca2 0xb222bdc1d71fd9 0x15ec2fa86611302)) (q (w 0x47400781a909ce 0xabc2d586b7060e 0x20222bdc23b0146 0x8ac328c8070976) (w 0x20dc25d88388457 0x14142bd822b8456 0x8fc00585fb0bf2 0x46c088822a8a0b)))) (q (q (q (w 0x2c2fd85f90a0a 0x1adc184422b847e 0x14da184c22b0606 0x134451e85210b32) (w 0x8fc115830901c6 0x1adc00585f90146 0x17d484582ee8a0b 0xc1c273800f03b6)) (q (w 0x28c11f822b01c6 0xabc11d800b0bee 0x15ee28286b70b56 0x3222ccc59d0dd5) (w 0x3dc00d87a90042 0x171431982cf053e 0x11cc23289810b32 0x1a8c28282af0cc2))) (q (q (w 0x15fc28c86b70a42 0x8ac18480e30af6 0x17dc11f83030476 0x2c2fd80a30bf2) (w 0x260457d800e81ef 0x3dc2fa81d703b6 0x16ac157823b0146 0xc0c39285050d6e)) (q (w 0xbba07bc00b0bee 0x3c0ed85f50e0e 0x38c183858509ce 0x8ec051823f0456) (w 0x141435b85ab055e 0x1c3429b41d781ee 0x38c07b81d70a32 0x8fc11d822b0612)))))) (q (q (q (q (q (w 0x2e00585f90146 0x227a051c95d1049 0x1f2c3f340f7940e 0x8ae508888483af) (w 0x13c211dc1651049 0x239a11fc4cb1f72 0xad449b429f8642 0xc1e299834a8607)) (q (w 0x249a184c3b52039 0xdf436f8245085a 0xd2e65a8b990702 0x11ce01a803313f5) (w 0x18ac7ca8dcd1869 0x1416347896889cf 0xb440d48c730595 0x18ac30185cc8a6f))) (q (q (w 0x2ae46a788ee8af7 0x16763588d188b33 0x171616d8fdf05b9 0x1b4e78d84850615) (w 0xc941bd82230db5 0x266c2168dae8db7 0x231412889088dc3 0x1c0e1a78ea68dc7)) (q (w 0x364a382c0f315d5 0x17dc1a147a98a5e 0x1eee2678de68687 0x3d123e1c4d11f15) (w 0x13246cc47e18a52 0x1cee1b2873a906b 0x4322477c1151b45 0x1adc6ee48f9863e)))) (q (q (q (w 0x1ce60388738926f 0x36c24bdc1651cbd 0x130c1b08a33123e 0x344007436183a6) (w 0x267e1d88f048987 0x1a242f682551061 0x269c12a85ec93d7 0x11d24fdc6af0d42)) (q (w 0x2c423449f893e 0x89c4c1484790aa 0x39f2507c32b1d6e 0x109a508c41f0d7a) (w 0x1f847688a3b0762 0x293e10a8a9c8fc3 0x21a2528ca3305cd 0x2e440f74a93968a))) (q (q (w 0x19c42288748952b 0x24242c88a4b04a2 0x45c0074a9d918a 0xbcc17882da954b) (w 0x16ac2fc890485e7 0x3b416849058d6a 0x1ac42c08cee956f 0x67c20589ea95d7)) (q (w 0x16ac35a85eb0352 0x102e2fb8f95192e 0x27ae25d8005111d 0xc2a5a2c6b910bd) (w 0x27ac44d4b73996e 0x2e462298f269707 0x2f06228844f1211 0x426c49e8fb50435))))) (q (q (q (q (w 0x20da49ec2e9056a 0x178a41bc841000a 0x1012630c24904a2 0x24e2639c4071eb6) (w 0x421a67ec1670502 0x2b240f04d198376 0x20d61e088349593 0x32b26a7c1bb119d)) (q (w 0x812656c4cb0aa6 0x67e0cf8db9123e 0x11ca606c52d1819 0xf9c74e44738062) (w 0x37046f88ec69b23 0x36662518c169b27 0x332626585531991 0x30865b283c91841))) (q (q (w 0x3c4567801d1b4d 0x3b4073902a81e3 0x12fc7264da3855e 0x36be26f84d9097a) (w 0x352608b852d1a91 0x3a4acc2af12b1 0x14b462f8d491bee 0x44c2688aa89b63)) (q (w 0x2cf439a4dcd8a56 0x37760ae8b8b1c5e 0x17c1428a5712f5 0x1ccc39a877d025e) (w 0x24e44a28b5b1d42 0xc4c191810101fa 0xd3c0b58c55198a 0x17e66281011bba)))) (q (q (q (w 0xa1661686911365 0x107c6bf87531c15 0x25ee34a84bd097e 0x2cfa605c2751815) (w 0x239a59fc5930ad2 0x15bc58f8593029e 0x1f4c2cc86d6829f 0xa0468a47d38f3e)) (q (w 0x259e0b789668503 0x165a58fc9571849 0x2e7c2044c5582d6 0x27fc16d439b8736) (w 0x335c00e896a93ff 0x1dec0eb4d158d4e 0x377623c859483af 0x19a633489a70e11))) (q (q (w 0x1f2c20f86251811 0x385678e8eb69bcf 0x1adc49b87070a41 0x7661f381d88e0f) (w 0x265271dc48b197d 0x165a4cac21b134e 0x91c2f1434b8696 0x113c6f64e458486)) (q (w 0x3184722837e9caf 0x164421686d89c8b 0x12bc04a8d8c9cbf 0x39f671e8ff69b1b) (w 0x178274ec77b1bcd 0x12e434882dd17fe 0xd343994ea78d2a 0x319e34a8c669d8f))))))) (q (q (q (q (q (q (w 0xbf6362835305f9 0x1a22782c61d1f75 0x15ac7394f278c5a 0x11f42b685909ce7) (w 0x2a1611e8a849e77 0x30827a2c021001d 0x78a610c34f0376 0x19c20441e38082)) (q (w 0x3d6e08090209eaf 0x2dda7c5c2ad0b89 0x88e33c867d0446 0x35fa5bbc1051ce9) (w 0xda437a832908a2 0x1a3425e842b1196 0x11462c884d909be 0x2be4066843d014d))) (q (q (w 0x2312053c215051e 0x254c20a40cd9c0e 0x2a5221ec6071206 0x17dc41849038366) (w 0x20c635786530b56 0x17724a9c9e11031 0x36e440c445388a6 0x6ec28286f6952b)) (q (w 0x144164505869e 0x39d607e8c3a9b73 0x1eee3dd8de5084d 0x324a6f2c9b51dd9) (w 0x1b5a776c5ab0bee 0x1bdc22c89271fe2 0x297c33e4fb5918a 0x33540074a5f8806)))) (q (q (q (w 0x3fde8078a2e9fdb 0x33523e2c6150f89 0xab47cc500f822e 0x404e1578d589f33) (w 0x322a80eccbd001d 0x1f9c26f4f499e92 0x4047b3890aa043 0x263c6ea835301fa)) (q (w 0x276c1294f678376 0xd5412586490382 0x421e8538b12a073 0x2242129cb5b04a5) (w 0x2d62854c0050976 0x12e426c50b78632 0x30ca861c5212173 0x1c22864c5b70862))) (q (q (w 0x16dc6194f4b9e96 0x242c4ee84df002e 0x34c41f38f069867 0x92481d4f078a5a) (w 0x40ee15288e305ba 0x433635885831a7d 0x165a86cc3e5081d 0x3f561f4812f1faa)) (q (w 0x5421581011d15 0x165c09784bf097a 0x136426f85930252 0x113c2cb4e8b82be) (w 0x2a1e5f68a86a1b7 0x33625f6ccc1143d 0x67a873c0e70226 0x262c0bc419f9f66))))) (q (q (q (q (w 0x13443db498b833a 0x299400782b71a62 0x4642968d491ace 0x13c02084108f6f) (w 0xfc02684109acf 0x305a7d9cd6705ca 0x11d260bc5fd07ce 0x3ada877c3e10afe)) (q (w 0x5fc79650f3865a 0x2062749ce9321eb 0x12ec44a4a7394e6 0xb9287cc8a121ef) (w 0x2df287ec041007e 0x14a408d8a3d1ec2 0x184c87950ff8d72 0x442638e882aa20b))) (q (q (w 0x3adc885c2270589 0x67c7e9510f8656 0x292c6cd8bf2833f 0x239c5d0832f0636) (w 0x1af444d88990b4e 0x366e2b8856b0ade 0x46c007898b0729 0x262e157892b17ae)) (q (w 0xcbc18d83471ce1 0x209c473898b1742 0x67c6cd8c911052 0x49414c860906c2) (w 0x18920cfc56b0d7a 0x412c21684950f92 0x16bc197899b0b2e 0x67c40b80a90dba)))) (q (q (q (w 0x57c395856f0ae2 0x206440f91091056 0x2a720cfc82d0d7a 0xc6c0a7899b1cbe) (w 0x53e35e88e7065e 0x33641b0cd3103c1 0xf1a24acd71001e 0x12546118d671abe)) (q (w 0x4641758aa30a5a 0x2ada312c2af0d72 0x126c2a441a38346 0x14b424a862507d2) (w 0x1ae408c82eb1546 0x1cec87281a3055e 0x2a8c461899913c2 0x1bb415786b90232))) (q (q (w 0x231458a88e6892b 0x5644ae829d0c4b 0x12543768e070b26 0x442440f88190ff6) (w 0xa744ae44959056 0x67c24a882c853b 0xd861b0800e833f 0x67e884819f1049)) (q (w 0x67c24ac713105d 0x67e41587191056 0x208a3e4c01b001d 0x2e9444b498b800a) (w 0x2a76087812a93c3 0x98a58ad0791329 0x98e15780ed01ce 0x3fb25d0c3250ef5)))))) (q (q (q (q (q (w 0x76c4a34d9b9712 0x20620edcd9b001e 0x18544c340a98152 0xacc07582ce930f) (w 0x31e2b480c69b37 0x20624efc61513bd 0xf4c2834c85990a 0x3f7420b41098212)) (q (w 0x30022c3c4150b0e 0x34944ce80fb0362 0xb6c7cc82de9803 0x2fb65f688189ce3) (w 0xdfa553ca79154d 0xc4c4934f9982ca 0x3fb608288229fbb 0x161e01f804b0b0d))) (q (q (w 0x322e5f486ab1915 0xc2a888c32710d5 0x2d0c4da51138d86 0x1fd653387f4a22b) (w 0x4012533c15f150d 0x17540d88ef90482 0x44661cc8d7ea22f 0x1dba84bc773212d)) (q (w 0x296c160511b872e 0x3b7e0dd8ede94b7 0x13ba763c3491d8d 0x1b26364855701b6) (w 0x131634b84c51369 0x39fa88ecd0f09d9 0xb2273fc6150c36 0x206288fc1a5066e)))) (q (q (q (w 0x1a8c2784afb95f6 0x448e033812aa243 0x137a68fc5fd1a3d 0x15c42c851258b6e) (w 0xd5450851279782 0x244c64d8efb0aea 0x385e35e8e171212 0x19f269cc3e11a71)) (q (w 0x266a5b5c64516d6 0x1af437086dd0e86 0x3bfa3a1c5710ad6 0x12ec41b4e159c2a) (w 0x15e63ab8578906f 0x44a63158d0f1f29 0x3fae21285831fd5 0x19f2159c2b31031))) (q (q (w 0xdfa895c645164a 0xf441195071a0e2 0x44b61138ab08467 0x3efa897c15d17a9) (w 0x3c741c08c4b043e 0x12142044c4b863a 0x45c5e94f1d938a 0x65e0cb88189f7f)) (q (w 0x2062164c2c91031 0x230c40c42cd859a 0xb2e16588189187 0x2062198c3311031) (w 0xb3c40c4337866e 0xb461688818859f 0x3e207ac2bb01e9 0x39c40c40f98576))))) (q (q (q (q (w 0x3ae075881881cf 0x2062076c0ed1031 0x67440c40f381e6 0xabe1578818833b) (w 0x2062158c2b11031 0x69440c4335866a 0x6a60d48818834b 0x6ba0d5c2bb0355)) (q (w 0xaec19f41af8576 0xb1e1638818867f 0x206219ec33d1031 0x272440c495592aa) (w 0x2af655e88189393 0x206253dca7b1031 0x260440c451f8a3e 0x2a6e54d88189303))) (q (q (w 0x2062551caa31031 0x29fc40c4a9f953e 0x2a06540881894ff 0x206219dc2bb0675) (w 0x2bbc40c4aed95da 0x2b6656c881895df 0x20625ebcbd71031 0x2ecc40c4bab9756)) (q (w 0x17be2f788189767 0x2062531ca631031 0x2d4c40c48eb91d6 0x3446688881896a7) (w 0x206266dccdb1031 0x344c40c4cc19982 0x36966d288189a27 0x20626b8cd711031)))) (q (q (q (w 0xaec66b4d599ab2 0x301e603881899af 0x20626b6cd6d1031 0x24bc40c4d639ac6) (w 0x37c66f88818925f 0x20626fbcdf71031 0xaec6f54ac39586 0x36de6db88189bd7)) (q (w 0x206262fcc5f1031 0x391c40c4eab9d56 0x25264a488189c8f 0x2062523ca471031) (w 0x3f9440c5007a00e 0x3a5674a88189fcb 0x20627f3cfe71031 0x3f4c40c4fd99fb2))) (q (q (w 0x246e48d88189fa7 0x206280ad0151031 0x290c40c4d759aea 0x416682c88189487) (w 0x2062872d0e51031 0x310440c4d9f9b3e 0x36ae6d588189883 0x206272ece5d1031)) (q (w 0x1c1440c43bd877a 0x2ee65dc88188e0b 0xfc20f6c2bb03d9 0x3dd440c43f18576) (w 0x37166e288189eeb 0x206282bc2bb20ad 0x24b440c4c1b9836 0x3af675e8818925b))))))))) (q (q (q (q (q (q (q (q (w 0x20626b0cd611031 0x153c40c473b8e76 0xefe1df88188a9f 0x206276dcedb1031) (w 0xaec2244c939926 0x8fe15d823e8893 0x20627dcc2bb1f71 0xddc40c45378a6e)) (q (w 0x2e005881886ef 0x2062664ccc91031 0x256440c440b8816 0x2ff65fe881892b3) (w 0x206268ac2bb1a29 0x2adc40c4da79b4e 0x368e6d18818956f 0x2062078c0f11031))) (q (q (w 0x98c40c5013a026 0x36c66d8881884c7 0x20626cdcd9b1031 0x3d2440c41a38346) (w 0xaee15d8ed49e93 0x206276ad0e71031 0x322c40c4eed9dda 0x206688f88189917)) (q (w 0x24e45ad8ea11a0d 0x28fa873c15d069e 0xb0a1d3c3a71296 0x4c4a5c4db0d2a) (w 0x9fc0fb511f802a 0x44ce6f58c80a263 0xc2a799c1011e65 0x1af437b88c508b2)))) (q (q (q (w 0x2f045c88406a26b 0x44e6589812aa26f 0x29760fa8a5d080d 0x3b1289dc06d1b75) (w 0xd4c15282dd1eda 0x44f60c38181131e 0x30241788b251ddd 0x244c75b8e3f0cf6)) (q (w 0x1ab271fc6bd1df6 0x1fc2777c6cf0562 0xc3c4c342818502 0x2f962948be48fe3) (w 0x44720a6c5470299 0x337288ec5230992 0x10c5a98edb0d4e 0x44fe60d840f0832))) (q (q (w 0x2e82560c6b11581 0x34747834ba1862a 0x29d43844d1d87ce 0x333432e860112fa) (w 0x145c35386a30a32 0x1cd24bec3e70d6a 0x317a53ac75120fa 0x14945a84f0782e6)) (q (w 0x415c2e84b518992 0x13b427a86a701de 0x34d45a68efea0af 0x1ea277fc1650f3e) (w 0x2a2c80e507d8992 0x43ca80ec5290992 0x41f487f4a17942e 0x1324488501da03a))))) (q (q (q (q (w 0x28ec41449118a52 0x14a451c8828a0fb 0x41f421351418992 0x1ea626487a92282) (w 0x20b260fcc1f1931 0x36c213507d94d6 0x1a6465e83f104ba 0x36e48884c90a52)) (q (w 0xb228a1cf75001d 0x1a1c0648239046a 0x1a7c28c8c13008a 0x14a43dd83e91c26) (w 0x5dc8a182358956 0x244425585a30e3a 0x13242768c070ace 0x409445f42398a52))) (q (q (w 0x209c812882c8d0f 0x451638d91439056 0x2074415863d11bd 0x146407d9145105e) (w 0x159c294800f07d2 0x8e40078aeb1036 0x301c2768f75072e 0x407465484c90a52)) (q (w 0x36408f42398f52 0x8e47dc80db14e2 0x147211cd01d0ace 0x1eec08f8f6116fa) (w 0x9744f451458a52 0x5da4f4c3e90a52 0x12ac2d1871d046a 0x13242768cbd1222)))) (q (q (q (w 0x29f441642358a52 0x20ac4138687228f 0xc0467886eb072e 0x20ba0a4c149042e) (w 0x5dc38d882b228e 0x199c10a8259015a 0x109c2518ccf21de 0x11411a81490aa2)) (q (w 0x3c4f48515007e 0x1ac465e84ed01ea 0x132429491450d32 0x1ea42ea901d1952) (w 0x34fa0a4c2391222 0x974213857d01b6 0x14a40068f7501b2 0x27a2006c1491222))) (q (q (w 0x3944074800f022e 0x14a4277800d1222 0xc6481d400d8992 0xb0c0c6818f1196) (w 0x36e413882d054a 0x36c0a4ca0710c5 0x5de473882c81b7 0x2c34165830f105e)) (q (w 0x2d442bf80fb01b6 0x36a429480d116fa 0x154c213825d01b2 0x342ad855921fe) (w 0x109c2948a391052 0x132400685590aa6 0x22b450088b481a3 0x1f2206dc8b71172)))))) (q (q (q (q (q (w 0x33740c6c4111c26 0x63211ac4c9076a 0x8d48a1418d89d6 0x36c26484f1072e) (w 0x15fc51c8235031a 0x109c2518b7d16a2 0x154c2ad84c90a52 0x36e068800d0ab2)) (q (w 0x206c4138b2d102d 0x34408f803f15c6 0xf8412e80db1a66 0x13244a786b90a52) (w 0x23a40074235a282 0x6361f084c9031a 0x18ec24f8045023d 0x15fc12e80d1046a))) (q (q (w 0x253c35c80db07c2 0x33cc0c642358992 0x34294857f046a 0x109c06d84ab01a2) (w 0x3600685530ab2 0x3466b78a830a0d 0x36e0dd8b771c65 0x41450686f301a1)) (q (w 0xb64349872e81a3 0x8d61c58708831b 0xcdc22383bf0149 0xb440168a8102de) (w 0x6a462f808d0772 0x292c6bf8912814b 0x239c4cd856b0452 0x9661a88faa8473)))) (q (q (q (w 0x380c6728f611a1d 0x2a212ec4c90a46 0x19945de43bf8016 0x127e58682cc888f) (w 0x30ca278c69f0599 0x247228ac9dd1672 0x1a5425f82dd1872 0x6360dd818c8aa3)) (q (w 0x172a333c1811ec5 0xec61d8862d0c06 0x20429681170279 0xa9c74f8d68827b) (w 0x15c4cb8e391216 0x15e0c481f700c2 0x136426f843112f5 0x1a1e02c81f680c3))) (q (q (w 0x1a66303845f0ba5 0xa3e147816f0729 0x263a3d4c6910aa1 0x19f43e4c24d04a2) (w 0x1ba431c48e984da 0x244615982ca8dd3 0xb7c01c82ad0219 0x1d340dd818d12d2)) (q (w 0x265e1a787750e92 0x27a618b83291d89 0xb2506caab0281 0xb60d385d1047a) (w 0x20da0d3ccaf1419 0x20e44198843053e 0x22dc3498950847b 0x5fc7e182bf1ad6))))) (q (q (q (q (w 0x144c486390ba2 0x18a215fc4d50b5e 0x2ac41a8842d0f56 0x239c6968ed90d26) (w 0x18f42ee827d1dce 0xafc44d889d10d6 0xc7c43542bf8b5e 0xc7c79688748f57)) (q (w 0x1431c85d102fe 0x8f441782bf0f56 0xf2430184b907fa 0x1a9c01681a70842) (w 0xf942348ae1001e 0x104420c85f908d6 0x351c8228a4d076a 0x69e29986a30992))) (q (q (w 0x208c73c80051f49 0x3c19c84c9034e 0x14cc20883e515c2 0x69e1da8d47208a) (w 0x6a41de86e9059d 0x3c19c802d034e 0x1aac21083e515c2 0x106430184110d4e)) (q (w 0xed46a390450a66 0x1346638140834f 0x17e426481a707f6 0x14cc1da84110832) (w 0x50211ecd47208a 0x13241fd804d09ca 0xed420884190bf2 0x351c0d390450a66)))) (q (q (q (w 0xb047d48862857f 0xcb443143399196 0xce4196882c877b 0x18c4355869d05d6) (w 0x8f415f84490c26 0x109c1fd8d67009a 0x106420885f9034e 0x1a9c29983b5149a)) (q (w 0x351c82284c90996 0x8f621c8562834f 0xb043ec869305e9 0x229c19682bf9f12) (w 0x20b219cc83b114a 0xed421e4449940e 0x411426586a70a66 0x395221ec1a71a8e))) (q (q (w 0x13963538415131a 0x42c421d90570bc9 0x174626586a3084e 0x19f4387863d105d) (w 0x58c13f8a2510d6 0x278441c889d0fda 0x127426480051706 0x139430185f90ba2)) (q (w 0x411429983b50892 0x132c0d384a308ee 0x8f221ec43d1a8e 0x10f46888823000a) (w 0x132c26481a70946 0x1c3c31e88a0834f 0xafc13f87ab0cfa 0x2e0c41c889d0fda))))))) (q (q (q (q (q (q (w 0x10e42598fa5000a 0x12446fe42bf88ee 0x281c45d87f7087b 0x139419c88a889cb) (w 0xafc20883e52162 0x128c59842bf805e 0x43ec1da8cad0ab2 0x3a5c6a3800f0102)) (q (w 0x2c7219cc533034e 0x42c4224449d893a 0x20429982bf093a 0x13962fc8d02857f) (w 0x104485885430479 0x45c1f48d390a32 0xafe15f80810a66 0x12cc0a180c30415))) (q (q (w 0x3e9421c804d009e 0x181c3c08a4d082a 0x2042728a7b057e 0x3a5c6a3800f0672) (w 0xed40d390fb0a66 0xafe62e84188187 0x1f4219cc95d0b2d 0x109c2ab8339140e)) (q (w 0x13541fe85af0102 0x12bc87d843908ee 0x3a5c30182bf0936 0x69c53d80c31a8e) (w 0x3a5c00783b50a66 0x30e6a38533034e 0x69e3fb8dbb1025 0x69a15fd0f10b2d)))) (q (q (q (w 0x155c02980c3140e 0x10e4257849b084e 0x180c1da8415081e 0x1adc4858148834f) (w 0x151466e8f811976 0x267c0bf85630996 0x147d283fb20ee 0x5262c681a709ee)) (q (w 0x34cc1da8cff09f9 0x10e60af8964881f 0xed4503840f1026 0x2022259c6030186) (w 0xed40a484b30872 0x27820a4c6030186 0x43d483b44398ab6 0x69c4548fa507f6))) (q (q (w 0x4ba259c1490872 0x25438e84e591ea 0x172c00e82370356 0x180c1da869b2052) (w 0x426211bc7db00a6 0x3cdc09744fd8b56 0x6ac0fd82eb1216 0x7ee029817f045a)) (q (w 0x1396029809509c9 0x26434185a10195 0x7ec2e98a8509ca 0x3c68580d901ba) (w 0x180c2558d790186 0xfec236871d076a 0x32b42ac823709fa 0x2660d384b30fb6))))) (q (q (q (q (w 0x23c00d8d1519b9 0x1dbc40140dd876a 0x37404c88130e3a 0xed421c84b30fb6) (w 0x2660a486030186 0x1a6c45591050b95 0x13241da8b8511ca 0x3a4c2b141a7801a)) (q (w 0x3741f881a70a86 0x103c4548da90c06 0x52404c800d0186 0x36a406c81a681bb) (w 0x9c34085d281b3 0x8f42a180d9001e 0x103c45480dd0832 0x52404c8da9001a))) (q (q (w 0xfea04cc603076a 0x158a06cc421133e 0x1a9c04183b10fb6 0x8fc66e8d430576) (w 0xed404c80091f72 0x3d204cc6030186 0x13d435384cd2166 0x30c1da809909da)) (q (w 0x126c83540998c06 0x13342138cd7001e 0x436206ec603076a 0x3a0a4c4270936) (w 0xed404c81a79836 0x52425284f883f7 0x416435388ea8293 0xed40a481fa846f)))) (q (q (q (w 0x5263018099046e 0x20ea0fdc2bf1015 0x7ec19c87ef20be 0x12bc65680c308ee) (w 0x180c11b800f09f2 0x5241da80991836 0x1a64342820a847f 0x13e4021804f047e)) (q (w 0x26460d8237001e 0x1fba11fc3b50c06 0x7ec097815b12ba 0x12bc23b8cad0186) (w 0x8fc20a805309f2 0x180c11b8149001e 0x2661da80991836 0x165c0af80c321e1))) (q (q (w 0x14bc41284af08ee 0x14bc41241498132 0x20c83641fb8132 0x11a4657902e846f) (w 0x8de32c82370826 0xbba11fc3210589 0xaee2098041007e 0x1ab215fc04d120d)) (q (w 0x6942e9440f8566 0x266c44f44398c5e 0x184c04c8525094b 0x184c4cd44b38c56) (w 0x24342ed88b689cb 0x4146808df91352 0x12cc2b784e51026 0x7ec30180c30c56)))))) (q (q (q (q (q (w 0x227c38c87aa8967 0x5fc485869889eb 0x180c1da84b30ba6 0x13f60a7881289f3) (w 0x6ec0f990350bc1 0x168641c889b0ab3 0x3d4a06dc10501b5 0x26a4063890d0372)) (q (w 0x22dc35e8d6f1cbe 0x205c082856f01b6 0x15bc27e800507fa 0x5fc27c85a1000a) (w 0x172c7ca85d30b4a 0x180c06183b50966 0x7ec0a480990a4a 0xed42ac88288967))) (q (q (w 0x13e640b81490c06 0xb742ec86d9116d 0x1a2c34981051972 0x1b6440944fd8d22) (w 0x16942e5861309fa 0x180c1da84f90d16 0x1dc227cc0050186 0x1c4c3e788031e9a)) (q (w 0x7d44ed821f0c9e 0xf241eb841300a6 0x204c0dd872f0bbe 0x19bc3fe8815101e) (w 0x4147bb82dc89fb 0x16860dd88288ab3 0x20b43098559102e 0x174c2d2861309fa)))) (q (q (q (w 0xed427c817f12d6 0x12cc0a486030186 0x3a5435644f9800a 0x109c69786bb0a86) (w 0x15647bb86d91006 0x364c0d8825b0e26 0x20c43578e5b0a82 0x184c6668a8f1af6)) (q (w 0xc24416817f105e 0x16ac83b899f1f2a 0x12cc30183b509f2 0x13e600280c305a6) (w 0x208a27ec69b0f59 0x13e604c852509f2 0x17460bf8ee508bd 0x176604c85251045))) (q (q (w 0x81a318cfed0ff5 0x331440e80530532 0x20b42ac81b10256 0x174c30986310ff6) (w 0x13e42ec80050c06 0x30c04c852503f6 0x1c4c40e4559876a 0x156441685d10c63)) (q (w 0x13e62ec800509f2 0x12ce27c84b3105d 0x27d206ec4cb01b9 0x151c3898929067e) (w 0xcfe49f86cd0a86 0x1dba265caf30ba5 0x144098603076a 0x30c04c85251012))))) (q (q (q (q (w 0x164c0ac862489f3 0xa6438988150ade 0x1440984f91006 0x26429280c31012) (w 0x36d441144f983f6 0x266c30986890c76 0x180c417882d0532 0x7ec0a480990a4a)) (q (w 0xb122a3c7190e26 0x3dbc002817f09ea 0x26429283b50daa 0x218c11f885289eb) (w 0x156607d8cc2847f 0x1c8c11f893f2136 0x180c2e585d302fe 0xed47db84b30a5e))) (q (q (w 0x151c0fd84f509f2 0x1b6441645d18132 0xa8c16145d98d76 0x5fc2ec85c10d5a) (w 0x13d42e8861309c2 0x339c43a46818132 0x1acc417899b113e 0x12cc292823f0d02)) (q (w 0x7ec27a84f90132 0x5fc2e886130a8e 0x159c47a8592847f 0x8dc32c8095195e) (w 0x8de350833f084e 0x8dc7038b470b25 0x3ef442942378a4a 0x41dc4b5823710c6)))) (q (q (q (w 0x1744309862d047e 0x3edc27c854709ea 0x52404c8603076a 0x20ba11bc4b303f6) (w 0x266c7de823f8c62 0x3dbc2e98613105a 0x1c8a27ac603076a 0x1a6c3548cb114a2)) (q (w 0x3e6a27cc5cb0d12 0xf8c23584f90c26 0x6ac00e84130012 0x8dc0a48603076a) (w 0x26429784f5105e 0x32ec17089ca87c7 0x3dc2d589ef0d6e 0xf8c21383fb0a8a))) (q (q (w 0x36427081fb105e 0x180c1da801d0826 0x2404c85250292 0xb8611b84f50356) (w 0x1c243528a3505d1 0xcfc213846b08d2 0x364170893f0d66 0x6ac004801d0826)) (q (w 0x5242928603076a 0x8dc27a80990186 0xb8637f8c9c81b3 0x1aa41708fa50cd9) (w 0x18bc11685cb0d36 0xed406c82150612 0x2640a4852f0c06 0x211206cc23709ea)))))))) (q (q (q (q (q (q (q (w 0x135406c8b2b1e7e 0x5fc04c85250cde 0x366259881b09ea 0x2164400910d10c9) (w 0x12cc0fd85250186 0x262c39142378132 0x19bc1fe8237033e 0x36404c852f0a4a)) (q (w 0x13842ec8dc4846f 0x8dc38580d90132 0x1b7c416433f8c26 0xcfc2e082d1061e) (w 0x36411b870b09d2 0x207219fc6130132 0x1f4a1f1c6df064e 0x2ea42168569211e))) (q (q (w 0x36142cb8593196a 0x169437687fb1052 0x20b433783e3103a 0x180c411833f0b96) (w 0x30c292800b076a 0x3641fe866f033e 0x52411b870b03f6 0x366259881b0132)) (q (w 0x13f211bc4b31035 0x8b219fcc5b0cb2 0x172c2e986a905c2 0x8547db83090c5e) (w 0x1acc0a48603076a 0xafc15d422d846e 0x99c02484128577 0x196c14681cb0106)))) (q (q (q (w 0xad44b5821b0356 0x180c1da82bb0d52 0x8b449f86b30292 0x24f40d54049846e) (w 0x8dc116893f0d66 0x2642928049170e 0xcfc1fd42678186 0x99c84d896a85c3)) (q (w 0x180c0618049170e 0x8b449f80990a4a 0xb842094049846e 0x24013801b12d6) (w 0x149430183b50092 0x8b449f81490132 0x16ac58a4049846e 0x8dc301822d0092))) (q (q (w 0xb0a024c09909c6 0x8b607b83c921c2 0x15bc1168d8d1f81 0x5fc04c852501ee) (w 0x7ec024882f0c56 0xed42e5862f0356 0x6ae301896b004e 0x26429287bd01ed)) (q (w 0x6ac2e080d902fe 0xd1c07d909a81ef 0x3dc2b786f911c2 0x6ac11b82c30d1e) (w 0x7ec024882f02fe 0x1247b784488093 0x26242524049876a 0x316c2358caf105e))))) (q (q (q (q (w 0x2400e84130792 0x184c315862f1996 0x1a8c25c854101ba 0x25ac2e583b10d3a) (w 0xed402484a91b82 0x52404c85250c06 0x12611b80d903f6 0x210443a806b0fed)) (q (w 0x11d431d89131026 0x20bc25b807d007a 0xf941a3893f0826 0x1504315800f0576) (w 0xec482c869d099a 0x12a46e08d6d0b96 0x3640a4852f0186 0x67c1da86030872))) (q (q (w 0x12415783fd0cde 0xf604c8525046e 0x3dbc2e582c72109 0x36430183b50c56) (w 0x20ba035c03d0092 0x3361a3893f019a 0x1acc2e584e5105d 0xaec5a940d98d36)) (q (w 0x10e40a480cd01b2 0x149415783b50c06 0x8dc02481fb007a 0xf6035882d0132) (w 0xb92024c07d0939 0x2e245eb406b8e76 0x301c075800e80fb 0x19c452a40999b52)))) (q (q (q (w 0x1402066c6df0dba 0x15b431f83d71452 0x3762b7890c81b3 0xdf207bc56f029d) (w 0x1f2437b41499c2a 0x6ae01d8e2a829f 0x9e433d822906f5 0x8b63ab892683f7)) (q (w 0x8de190911b1615 0x260a133c3511ec9 0x122c33c4279843e 0xb862958c6a8577) (w 0x17341cb817f1295 0xe7487343098b96 0x1e5c827433f82ba 0x44ac69e8f0286f7))) (q (q (w 0xf546d743b18c7a 0x3b621f1c5710e86 0xf9636b856508b2 0x1dc434587971861) (w 0x3c0a209c5b10dee 0x244a21ccb250486 0xe64652449d8c92 0x137c00b8193097a)) (q (w 0x263a252c9b909b2 0x238a0dfc355037e 0x319a254c98f006e 0x1ddc3a58e8b1afe) (w 0x2d6c75044b3897a 0x10ac58244b786fe 0x3f144f244e189be 0x30c2271c3211f7a)))))) (q (q (q (q (q (w 0x1ddc1bd44e98c9e 0x13d677e905a86f7 0x319227cc2290b7d 0x3114000801307be) (w 0x107c3bb87630f2e 0xf7e3488cab097a 0x1026204844d18c9 0x2082226c9251045)) (q (w 0x435c1654501998e 0xb422a2c2b30a83 0x18ec23a4547833a 0x64057821a88eb) (w 0x29d43bc40198842 0x27cc5a1833e815f 0x5430b8b80867f 0x53a2ddc5bd0b76))) (q (q (w 0x2e2456e414f86aa 0x31044e48afb032e 0x428c17345bf855e 0x3b641a88e1a8b83) (w 0x18f46868a7d1df6 0x115a2e8c6bd1a42 0x115e5e086470aea 0x205a2ecc32114b5)) (q (w 0x144c7b5462d9fa6 0x196646390108c5f 0x196e07e81010e51 0x27e409580330b89) (w 0x400c3ad87650cb6 0xd5450790ea8067 0x196e77587788b8b 0x19b62f690270be1)))) (q (q (q (w 0xca340c3e70389 0x2c4c83f4033854a 0x4bc0948ed700ce 0x43c00180768d07) (w 0x2e8459287a68d0b 0x2c3c3cf841f0292 0x52635e816d0912 0x326223fc57108fd)) (q (w 0x23ac007895707d2 0x36dc0618d9f14c6 0x42a244c4c90a4e 0x149c6638be9159e) (w 0x42e41184890992 0x3c198814d1a25 0x331c28f892f1982 0x246c86b85628913))) (q (q (w 0x10c7098c990a86 0x45c640814102e6 0x147c21f8527198e 0xf040854563925e) (w 0x208c28f85630912 0x83610688168217 0x1a66539830f1c19 0x14ac0a2882d0e2a)) (q (w 0x3b441281730e36 0x37dc007469d9046 0x1a74412852b02e6 0x1cec03e469d9046) (w 0x1ba66fa8e9c8d5b 0x36ac1e38d391fad 0x1bfe04083e90012 0x10ee220843b0821))))) (q (q (q (q (w 0x7dc355817f0591 0x1fc09b881719aa 0x205a391c11700a6 0x1d0e029807f173a) (w 0x20823b2c45f102d 0x36ba3b7c30f191e 0x1f94432827f1cce 0x20a23c0c85510c2)) (q (w 0x205c02987231cda 0x189454b472380fe 0x20843c0872304d2 0x160440b876f0e3a) (w 0x384c03c807f0ace 0x20b4640814311de 0x5cc38d852b1a92 0x1a740178117104a))) (q (q (w 0x1fe2085c8230216 0x164c2c886250182 0x1fe234ec26900f2 0x1894060800f010a) (w 0x30613485930b22 0x302391c0f10911 0x3a060cdf70d3a 0x3042b38e130d32)) (q (w 0x37fc3fc40c19bee 0xc3c4738699910e 0xb2a34eca73010a 0x3c44a82b31a96) (w 0x1df43d9864c8edf 0x19bc0f982870376 0xd1c38f817f0dee 0x4184187839505a2)))) (q (q (q (w 0x16341b98b9511ce 0x2d6c35e82690daa 0x26c05a876f103e 0x149c34e813700a6) (w 0xb2a143c8170182 0x246c290864d8d56 0x239c312830f0ace 0xa1c03c80430d32)) (q (w 0x9a40608137026a 0x1f7c6ff881e8183 0x304143c16f026b 0x21fc6a585368183) (w 0x12240738879148e 0x20ac03c8085001e 0x2c2234cc713158e 0x16441e4811309a2))) (q (q (w 0x1a7624589d1001e 0x1a3c36e830f0591 0x7cc16c817f0546 0x1e060298243048a) (w 0x1e4042869d1735 0x1ac40298373016a 0x37fc5bc40b5972a 0x1e9e5ca837316ba)) (q (w 0x2d43d389ed0671 0x205c06086990f02 0x13444f8851a816b 0x36c40ac8133001e) (w 0x204296808d0d62 0x2d7411c40c1816a 0x564414864b0b26 0x3c6fb8d3108fe))))))) (q (q (q (q (q (w 0x14b43ef882f1042 0x20404987230182 0x208c05a808d0a5a 0x34c441440938216) (w 0x2d60468081001e 0x39c060c2b30599 0x8b211cc17f0267 0x1b04113844f085a)) (q (w 0x1b7436f85930b2e 0x29cc042830f12ba 0x8b411c800e845b 0x14c0fb81f50366) (w 0x4dc6d3422d902e 0x159c35a8e130a42 0x45c2cb859321a6 0x1e44ae804300f2))) (q (q (w 0x5fc73680b5045a 0x24c029881703ee 0x3a049c10b1046 0xc3c16540b59a62) (w 0x39c159886511ce 0x1f9209bc00f0e26 0x8e6042822d9bfe 0x239c43286b10d39)) (q (w 0x2f442e8537061e 0x4dc42b80e710c2 0x215411c8489001e 0x18844b8413780a6) (w 0x1bdc4cd8b25104e 0x1af4312856b0ae2 0x2e9c0bf81f10ede 0x7c4073800e83e3)))) (q (q (q (w 0x5bc14a871f0cde 0x175453990e50136 0x7841a3873b066e 0x28cc1b283670362) (w 0xabc08c895917ae 0x1b5440b858d026e 0x8b442a413780a6 0x45c03c804112b2)) (q (w 0xd941b04137826e 0x206c08c895917ae 0x24c09b808d0102 0x303a049c10b1046) (w 0x331c6d182630c1a 0x50439d866f01da 0x1ae408c8bd7033e 0x4de411852d07fa))) (q (q (w 0x68a0f8c9f10a31 0x2f2c20841a3866e 0x45c089852d093e 0x233c1e4859708ee) (w 0x56407d88290376 0x14b440b80ed18be 0x291c86f8596845b 0x8b440d42399056)) (q (w 0x42c4118093026e 0x14b462f815913e2 0x208c4ab88230216 0x30448218a80845b) (w 0x8e2131c3e70d6a 0x5640b782630bfa 0x3c07680a518be 0x14b40898117045a))))) (q (q (q (w 0x208c0858093026e 0x4de22e81f0814b 0x5044ae80ed01ce 0x208c29680a512ce) (w 0x1b5a052c0930216 0x207c64a8c6308f2 0x10b411484d9097a 0x323c2b3859113ba)) (q (w 0x8b65918dae83e3 0x42c05281f10a01 0x1ae46d190c283e3 0x9b46c14239822e) (w 0x116c22c87e706b2 0x16443e387870ef2 0x1ca400387350db2 0x1a3425f906108f2))) (q (q (w 0x13646318daf0742 0x323c197831b09be 0x21540858373005e 0x8e64118d710472) (w 0x2202131d12712f5 0x14841e483f30e5e 0x3fea19cc8870d62 0x1c3a7810d05e6)) (q (w 0xbc08b83390742 0x1a4425c84df024a 0x3c11484d9097e 0x10c4411812504c6) (w 0x1a3436e822909be 0x8e408589dd09b2 0x7c441080e701da 0x1e0528817198e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16980287575),(3,58336869591547289082183732),(5,127008962437172),(6,123709488275657),(12,62871780409773532097282193),(15,33852062992223840661471248),(18,7674732831760427630725),(22,69219341984059481622904965),(25,30831297996714905113403396),(30,132506520821961),(35,13825794191),(36,7969925795479465107591),(43,30527332516339273708150801),(47,572010483352526873),(48,314469716380293918000402497560),(53,8449478081103512387636),(58,2951807851953010319399),(62,968378385771298868),(68,7969916788280344584325),(73,58336869591540692012417076),(76,8449577176790337634356),(81,15033565217),(82,60755643635536426342989876),(83,477902587829124466117000102020),(84,8412152194057900466201),(86,539804728798110070748749037703),(87,1480759518735630159382039777918980),(88,122607224619151),(90,8523364146484884848772),(94,563012082606973001),(95,70126220505415531740192793),(96,90169886793780),(97,125908377215129),(99,53332421566486),(102,4612194981815565991996),(104,70126220505428727356121113),(107,124801348304932),(108,508963389251969103),(109,4685936913316292403225),(110,572017632325853206),(112,69823915677937673894011027),(113,1753300),(114,968374535534575763),(115,84122639949876),(117,117107988783156),(118,84122639835188),(120,7969952790684990742580),(121,117107988668468),(122,684629066775560245),(123,69827377766487),(124,954845044417790005),(131,1787976884513071108),(132,423386198628032519),(133,869278847165186100),(153,90170222338100),(154,13422952545),(155,534855084150355302923115438112),(158,7933005263191407755399),(164,4686035998007196393489),(166,14832582811),(167,572024226576769071),(170,563012082607079492),(187,16912474172),(189,572025879736918076),(194,463926289976598566),(197,8523364151435908800665),(198,463909248687333417),(203,95119098552372),(206,92919806599220),(207,869295340913229876),(209,869289846107054132),(210,125905692565556),(211,7969952814324289404980),(212,125905155432500),(213,21460573363691889757585447),(215,1026915284114505781),(223,571987392802971655),(226,9408852905719624179910),(235,33853944789815585354924076),(236,631419546256445735178121560214),(237,69823436044559212631703684),(241,1035927981531652233),(246,1139537709519003701),(253,508967235394977837),(262,1044931881580167208),(265,4648867771589467684908),(273,279807697290302658488111005712),(277,1135017062092415026),(278,657598119068418121),(281,4685936913317500477465),(282,77078245480485829779923105),(283,8560320643241081315381),(285,15032918049),(286,1135030266232520913),(287,16174268480),(293,30239925592079),(295,77075773310486788989911072),(297,38387453335714109019439118),(300,572025328839942191),(302,76473634920157584555679894),(304,113262516625542),(307,572019281391788079),(311,3578961118363446878225),(316,270246217769164845),(320,8412363884684957745217),(322,563005484463398985),(323,900826039151960161),(327,7121298999746925633681),(334,1085473624947433505),(335,69827377504309),(336,9372026958920956649616),(343,12282388532),(344,12550823988),(345,12013690932),(348,9335160511064274591891),(349,508967238280945737),(351,9076694405056833142919),(355,103914923008052),(356,103366039732276),(357,103366039601204),(358,97867541938228),(359,846774597487591476),(360,103365100077108),(362,69520835587228885514117270),(368,8302034750498168823961),(370,104465886920854),(374,140202699579596),(377,33539064520726),(378,508963389318750249),(380,623994323614019179415977984160),(381,110621398517234025747955790),(382,571990141984759834),(383,954868682508107837),(385,860288146155643045),(387,959377231817392261),(388,8707908163813706997813),(389,3542202753600629358668),(408,106115557187636),(409,139101174472878),(410,139100906020916),(411,106115557072948),(413,138551150108725),(414,139100905906228),(415,38386088290167302222250009),(417,9076883578784258318534),(418,990910679572709445),(421,37782510936674313141977120),(429,4648867771589669011500),(430,106115690905654),(431,4648863265240792809516),(433,140200686117036),(436,69825297276990),(443,1031441424602669108),(445,252566972018359216770139103300),(449,1040449723704950919),(461,563005483926495240),(462,14942191480071398768646),(465,3800421132488084480022),(467,55531041890309),(472,572019281995890735),(473,126452360945775),(478,1135007165749575733),(479,69822218027972258880102425),(492,508942496047636505),(495,138851988951687378464763212895256414945320),(497,2576175538527306917812122180821065),(498,21103766332862303684425424588553699372),(501,8560329705974398378119),(504,684630166488514613),(516,3726625152293264719880),(517,4888650045273899197649841059971124),(519,9224480046622016954420),(521,2576138397605417973879515526840364),(527,224306412503116),(529,8265100717856723771444),(535,76170591758970140204089492),(538,508962288398049292),(539,9076811516241478590662),(540,572017632728195119),(541,8744729581171271843976),(542,7584096273),(547,76775645023141755612676297),(548,2064437),(550,2072790),(552,4685909895568832258101),(553,495452590437032015),(555,4686036001306335371334),(558,968384434159108228),(559,125905424130100),(569,47832446869511),(570,8191291231262276173935),(580,64987621986540568125145140),(583,65289927183391671882604654),(586,16174817406),(587,33853465129440271045066768),(588,16845848731),(590,572025879065509935),(592,123709689569425),(593,123709689569481),(594,30226281788179166657871912),(596,34088551882759),(600,4990042282926429514364092131991689),(601,2576106206026424949663344349339692),(602,1080987069898621072),(603,122106193546840333605068832),(605,712789),(609,8993669139),(610,119990389043708725337047044),(611,15052948535398095282194),(613,8560320682279046193212),(617,9076816019291618295955),(624,382850503782170649),(625,563005484463300661),(626,15905841277),(627,76473450461726246140805320),(628,60818793184685435253243097935101100078),(632,135800693096500),(633,10133643272),(634,53331616145476),(636,55529901105197),(637,4058747614811174461495),(638,1148548762098712766),(639,74357129229057803178680328),(640,84122639433780),(642,4685968447310448222249),(650,37783064316475227085643820),(652,999917878962077846),(655,968391031027605556),(667,1031427678694064180),(672,1139516820543406132),(674,1139516818530132020),(675,846769648611401780),(676,628947897159993720095716720790),(677,9076816020391130185906),(679,9076662876008936013876),(680,2089330851418863430236513182613508),(682,139103322218702),(684,10134233113),(686,811093),(688,138553499295956),(689,7933059324528877953076),(690,33853944789819433645621292),(700,105785658358789363949223996),(701,9335137994716479037604),(707,574474001738252496559116836999),(709,70125667467947571359662214),(716,110621361578704934185582662),(718,1148541614467752086),(720,126447528517671),(724,216060880781411),(728,69826370846779),(729,4501496501875354517541),(733,2292162378722356362563332591394822),(735,9408979006507378352180),(736,609123627825693951110115786888),(738,14905541237433698803765),(744,4686036006804967317569),(748,563012082606809141),(754,9335178530960543686844),(755,619042261483807790925434208406),(756,35738289045529),(759,8412688192242478899252),(761,574473094970082794893888102536),(783,4362559541),(785,68726255132717),(786,7121235933955758202974),(787,37480832969660160073408558),(788,37480722248663321169739820),(790,1031427681042202664),(791,631414407583770546413858341030),(792,17114734656),(794,8389304385),(805,563003285440143392),(806,116011094409268),(808,117661972496408),(810,968374536339767428),(812,4685968437415044980791),(813,14905532220887924064300),(818,76775645059170552631640265),(819,490921499461754888),(820,5172623587974540044265836049186988),(822,5172623585556725316543522345894022),(826,68727060865060),(832,9408879932815282159817),(833,4685909884021946712089),(834,46196027622608640038666204618059489286),(835,216195324518277127),(854,8449577165794013380660),(863,4612240023311276949550),(868,76472749431401102286930054),(869,132505782591689),(872,9076816018191838306482),(873,279803466603453438483109584944),(875,33853944789827131569438764),(877,563017027993190445),(880,572025877320769606),(881,69827377741871),(884,20771662165439751099645084773223088172),(887,454903699236659205),(895,2821349196508402117473284512836108617128140852),(897,572025876515315760),(898,1044961021926613044),(899,2843671722270981878763692598669399748884488342),(916,213856219611140),(917,6510329881),(918,216055242866692),(919,463924642386993193),(920,5704745013),(921,213858904293420),(922,222652312633348),(923,3318039),(924,31133455808768451700531209),(925,1031430430359216180),(926,21761550277852453192908804),(927,255041945181172799619350069264),(928,3350793),(929,5645320753928020090916),(930,3318029),(931,216195324652363781),(932,33854018585804027250196524),(934,3252503),(936,17531453724441157293981700),(937,3350807),(939,8389353532),(940,72544257071514820376068260),(942,3219749),(943,3252517),(945,3350821),(946,125905154768936),(948,3252519),(949,3285287),(952,216057927548972),(953,213861052039244),(954,217707194990636),(955,216060075294796),(956,222105241501740),(957,224854020571180),(961,1819489987478298665),(964,1040435979809554582),(966,2761029),(967,3252549),(968,3318085),(970,3187015),(972,3252551),(973,3318087),(975,222657145061452),(976,14757823148216879308818),(977,217709342736460),(978,224307217989731),(980,255041643134230372695291396100),(983,3318097),(986,3318111),(987,968384433085481113),(989,74357239914028594649202823),(991,59380406329385),(993,9076770979995400216723),(994,4612194980715181809705),(996,61026586763311),(998,8892371098750474723463),(1003,2213848004917117108228),(1004,2213848004917117394950),(1008,8892371100951109099721),(1009,12885696545),(1011,13429734148748914237484),(1013,7822068058931142991945),(1016,851249056633888804),(1018,8855337954478413062225),(1023,56630687965263),(1036,1031430429486719028),(1050,8449622213886928388229),(1054,1753173),(1055,46733808115765),(1059,8523427196324475748404),(1060,69822218338743175975985174),(1061,4990022472863264430258459691393032),(1062,3173168776439746789401),(1063,16979255380),(1064,17593863954439),(1120,463922444504809545),(1121,1107989974219931700),(1122,69827377741886),(1124,68726725189700),(1125,4026982453),(1126,9408879927867479834831),(1128,463922444504735766),(1129,69825297104947),(1130,21103522817663573781386730943262277636),(1131,1071984270166614182),(1132,47832447057945),(1133,572024230469492798),(1134,79169199546393),(1135,572017630178107414),(1137,34088551882774),(1138,9408839395470833500310),(1139,8523849788),(1140,4169324478868675223593),(1142,4362510386),(1143,7969961814378463568007),(1144,16979460160),(1145,4649007398023202455628),(1147,7969862718693315772512),(1148,567488191759032366),(1149,977365238222078024),(1150,7969682573058013659200),(1151,64987179143083960426365063),(1152,55531042054180),(1153,247725470450524196),(1154,1040457422434017446),(1156,69827377872990),(1157,3691421732),(1159,1107986125593690175),(1160,103364026327092),(1161,69827377872958),(1162,8449622213886123122823),(1163,572025878461554743),(1164,270245116848054277),(1165,135802303709236),(1166,3172948079714691497988),(1167,106115355779241),(1168,30240126607365),(1169,7379386762146062336052),(1170,2072663),(1171,3320765255823988736044),(1173,968374537145360519),(1174,117110606028852),(1175,990910129816936500),(1176,1148522370866495638),(1177,55530236583941),(1178,8560262140434176327816),(1179,594283158466672309414565298359),(1180,571992890495336480),(1181,100617327526020),(1183,140200551833772),(1184,8892375584755768656008),(1185,56631627382820),(1186,69825498669118),(1187,116010759012502),(1188,1148518521434718260),(1190,572019281996005438),(1191,9076811512392852299977),(1193,106115557081140),(1194,8560158540048412770356),(1195,118207768879236),(1196,968374536339898420),(1197,100615582834820),(1198,9664471073),(1199,55529364168745),(1200,68727060865084),(1201,2535541388028047405901083754987552),(1203,7969898769480768733329),(1204,571992890495352870),(1206,572019281995743270),(1207,2555863417153749640113457493278761),(1209,55531041890345),(1210,572008834085085222),(1211,38387195238940657437827113),(1212,88255274455431388676268036),(1214,77077544396112542662516937),(1215,76171182117838041390874820),(1216,139100905914420),(1217,32989040255012),(1218,178676679950412),(1219,563012082606768164),(1221,16980295893),(1223,34088551882790),(1224,463926291520200745),(1225,59380406591556),(1226,77077544414123640489361580),(1227,1416249785051858071799064795492179242675150872),(1228,9076667379610174193814),(1229,8523849836),(1230,571992890495377446),(1232,8412616123095850721344),(1233,8855464076159572877366),(1234,62128917127200),(1235,140204578291884),(1236,4685909891719534927897),(1237,563017031214399533),(1238,97311141625888),(1239,4686036006802416959543),(1240,83015275585544),(1241,55531042127945),(1242,218254266122244),(1243,5704785973),(1244,5704687652),(1245,3579060193706555678737),(1246,328801260268757017),(1247,8389140533),(1248,38085258954455229361668140),(1249,10133700633),(1250,68727664648261),(1251,8892362091551219982469),(1252,103366375276596),(1254,172880058983147226134990868334546285281284),(1255,477901680581208801499799199793),(1256,508960089106333704),(1257,4169401049959085973529),(1258,1026930671908069381),(1259,8254881845),(1260,508960089106333764),(1261,56628540219439),(1262,8389492821),(1263,68727060865092),(1264,139103255052384),(1265,8389287996),(1266,68725181546556),(1267,454910296977907782),(1268,18438148129687273660932100),(1269,139103656788055),(1270,900799097895395409),(1271,70126220757660545743331415),(1272,14966071328),(1273,328793011515498503),(1275,1130522268155822230),(1276,30240126844950),(1277,77078282337941882249027756),(1278,8560320698775009263749),(1279,391851654649405462),(1280,69827377897573),(1281,3726571094801937383449),(1282,9076770979996205498463),(1283,1024053),(1284,74355690090206354200764448),(1285,56631425687559),(1288,314474553079719074496963362862),(1289,999917329071923353),(1290,8301940149613870915732),(1291,1026890542418370613),(1292,131956697178221),(1293,131947905556553),(1294,1044961022799282285),(1295,972895731307806868),(1296,68723839205401),(1297,567522276753776686),(1298,35737685065760),(1299,328789163828887577),(1301,495452589698629654),(1302,954846694020915332),(1303,572024230469492830),(1304,139650863194285),(1305,106115691372716),(1307,77077544414117043620905126),(1308,8523409190731657134287),(1309,1040455223679312073),(1310,972895730301067411),(1311,55528894382085),(1312,60480052568102),(1313,1139536062601035828),(1314,1107994922022486151),(1315,666601471911698484),(1316,1144046262788087982),(1317,38387490413869084560539692),(1319,138551351550127),(1320,9076667379610442629286),(1321,972869339471618183),(1322,67627347927110),(1323,572019281593229374),(1324,8523849781),(1326,4990062091780815136696132941717512),(1327,4990044759106894406187790411268144),(1328,3763527634444456624153),(1329,7969952817075350298676),(1330,972865490711134341),(1331,55531847458841),(1332,609136625549358370994986082329),(1333,8389058613),(1334,1783494176277905440),(1335,1148524020133937318),(1336,9076811516241478590614),(1337,103363288014900),(1339,463918595878494230),(1340,9076843046387410083975),(1341,7969952822025031721012),(1342,572025879736934494),(1343,124807187562548),(1344,124805576818740),(1347,454916894382882841),(1348,9408852906269715513494),(1349,7969961829224622252167),(1350,8892371100950437871782),(1351,1148550411634647175),(1352,4612194980715517452305),(1353,117661972824128),(1354,1031430430090666036),(1356,495452589698654246),(1357,76775866208404961529856052),(1358,84023517546405530666336262),(1359,1031422181135917108),(1360,1108016912255041711),(1361,1107986125392363572),(1362,968358042658816132),(1363,609136625549358438073316745351),(1364,9408852906269715611798),(1366,562979093835259945),(1367,6752183940748373975134),(1368,572019282331623472),(1369,972894631259168916),(1370,8523849793),(1371,846766900167876660),(1372,56631627399206),(1373,1139540462862303355),(1374,1148524020133707828),(1375,7859218307238809895077),(1376,9408839394920943370390),(1377,7969952816525661593652),(1378,532369531816794499237045960839),(1380,69521056831047135743115413),(1381,8855337958878606925848),(1382,9335065929974743187604),(1384,1135007166018068534),(1385,1135033556780195901),(1386,1135017062092513341),(1387,9298185943824139460677),(1388,963868736682508340),(1389,125355601207437),(1390,1148518522240204950),(1391,959350843269857414),(1392,117108257235078),(1394,14647138180724011745284),(1395,6510329873),(1396,824242854582960260),(1397,9408852906269715611783),(1398,824251650474549300),(1399,66498890031595289398247476),(1400,508929300297359377),(1402,563012082606710825),(1403,508960089106292761),(1404,7047444454062500708488),(1405,103366039478324),(1406,68726725320740),(1407,3136320334185749331972),(1408,508960089106317320),(1409,62128917159968),(1410,382848854380511257),(1411,68727060865109),(1414,999917878962077875),(1415,69825498669088),(1416,106115355779217),(1417,1787959290313760772),(1419,4685981958111746252841),(1420,6107603012),(1421,1837530776884428881),(1423,8523395679932774555780),(1424,34155475169369098644021280),(1426,69827176046639),(1427,508967237811183693),(1428,117661972742198),(1429,16980123760),(1430,495452590638030889),(1431,3173083187703512612868),(1433,19042611016973841802141704),(1434,37480722248671019093557292),(1435,508942496047636512),(1437,745557),(1438,30238717452307),(1439,1837530776884404256),(1440,47832917008403),(1441,34088551653395),(1442,1112515566226948150),(1443,105559626096665),(1444,38083524775852071021019158),(1445,990910129817329812),(1446,35737148137504),(1447,122604070322238),(1448,1148536116775346377),(1449,117107988676660),(1450,55531042119757),(1451,8485894127209840713753),(1452,8389099579),(1453,69822679752751),(1454,1024059),(1455,3800421132488487018521),(1456,328785314934104086),(1457,40134926139417),(1458,4685936903971114770473),(1459,9408965508355497582782),(1460,77078245444448236198174892),(1461,572019281391910959),(1462,454917444138770437),(1463,33853243727977340482420752),(1464,22542136057873),(1465,3542202751401538994252),(1466,4685981958111478079561),(1467,4685972942113311342617),(1468,33852284393686771224117264),(1469,1040453574143418569),(1470,981902929958609095),(1471,4612194985113899466798),(1472,25390246441303524050518020),(1473,139103657705574),(1474,9076798001594171465878),(1476,118209782145156),(1477,22542136057861),(1478,1139540462862303419),(1479,572013783632502857),(1480,69827377619015),(1481,56631627227183),(1482,8389009453),(1483,68726255427661),(1484,8389140539),(1487,68726255394893),(1488,1842040971433844782),(1489,59380540940324),(1490,139103254085719),(1493,1139516820878950452),(1494,11953868506667541897220),(1495,105007051849766),(1496,59380540940356),(1497,1139516820879081524),(1498,787368252881775604444546121774),(1499,69825297080375),(1500,7932969247039846268980),(1501,69277554966592),(1502,1071983720276877513),(1503,9408924972110828986569),(1505,574474001627545014367587459225),(1506,360328107062009881),(1507,572024229395554336),(1508,563009333827764284),(1510,247720521641435143),(1511,631425591586592153365460287678),(1512,454889953395154949),(1513,1040449725718405270),(1514,35737685041184),(1515,968378385771446324),(1516,463926292258414633),(1517,58337607564899076342235230),(1518,74357129229057801099329671),(1519,972895727079120967),(1520,972895723387936791),(1521,67103352950408152362049574),(1522,70126220946838673564442760),(1523,72846304000439192561197192),(1524,68916741670855888258367620),(1525,55529028624425),(1526,65289927318511755197464628),(1527,772461571086615318675224158595885870416136884858881622020),(1528,1824027674583752780),(1529,1783495277937418316),(1530,70126220825214540153864254),(1531,563012082606932016),(1532,631424986976031819071848169606),(1533,436900845800595473),(1534,137999716352052),(1535,9076798001593969074199),(1536,4706091023448653364388929567383605),(1537,563012082606972996),(1538,486444291670548557),(1539,968391031362986036),(1540,8389492827),(1541,562985690569449504),(1542,8523395679382079217814),(1543,574473094970082794893887996036),(1545,72846340893919642727358599),(1546,4868352776762445137906007257776264),(1547,72846304000439192561197189),(1548,574473094970082798742581878982),(1549,972894630654926900),(1550,463901001410486308),(1551,4990007617582904262690735348285575),(1552,549710667369639997507639894057),(1553,8191327264457543311495),(1554,8523395679932774531204),(1555,1144046262788169902),(1556,436892599463739424),(1557,463926291318824992),(1558,563005485335814217),(1559,1067478469435760772),(1562,1139543212379906212),(1563,463906499438460975),(1564,463924641380319239),(1565,2089231806845254059076751080964100),(1566,56631426162767),(1567,2555860939762476901350322098241609),(1569,1148538315999994054),(1571,6571810230749138735093132105924657),(1572,631423777164660361275428536358),(1573,562985691106353184),(1574,1076486768202145926),(1575,1013431426489106636),(1576,69521167687169556727668870),(1577,6510329921),(1578,53331683188761),(1579,100616454529047),(1580,572010483352567863),(1584,56629546967087),(1585,6778691657),(1588,495452588758982663),(1589,8191327264458147291289),(1590,508960090515644448),(1591,7969961822626344386713),(1592,62128916733969),(1593,97926681115942210632744964),(1594,696339),(1595,4990042280206309504225034221305990),(1596,609136020532996765652469596294),(1597,508963389319012425),(1598,495452590638030895),(1599,463918595744276548),(1600,972865490711117959),(1601,37783101318056913930887174),(1602,7969880755082259111988),(1603,30226134187202777844858884),(1604,453124442385416930754709610566),(1605,564565947767606383024087793716),(1606,10805321822),(1607,8389304380),(1608,12684615805),(1609,8892375604550803234868),(1610,62128917299273),(1611,1085497268072390820),(1612,9076770979996407218326),(1613,69826370822199),(1615,572019281391935567),(1616,1842020078028251140),(1617,232759931426677612220204130308),(1619,4990022472863264961743147158880390),(1620,1031445275377049801),(1622,1031448024424554697),(1625,8523368657785120546951),(1626,68723839180832),(1627,6376087637),(1630,990910679573217413),(1631,6510215193),(1633,6509764630),(1634,53330676228118),(1635,117108257234996),(1636,1013430326977044532),(1640,8781695141208057897161),(1641,4362526773),(1644,7933005268139210096788),(1645,1031427680103465012),(1647,574468863618817452035002777672),(1648,8707908163812835532964),(1649,9335178527112722751676),(1650,9076770979996205965462),(1652,972894631594926228),(1653,436884902143926289),(1654,8449622214436684669076),(1655,9076798002144061571207),(1657,8191327264457945718919),(1658,68723839262773),(1659,9335137996365948010660),(1660,9076770979996205637767),(1661,4686035998007800373303),(1662,4685981937217938071569),(1663,1139528917520589001),(1666,1130525566757953671),(1667,35738289143833),(1668,68723839320089),(1670,572025879736934462),(1671,1031444175731146949),(1673,968358592548855860),(1675,8302007728900203028615),(1676,4685981958109330333737),(1677,571992890830938160),(1678,69823436044572959950012569),(1679,8892402627247341117606),(1681,571992890495352854),(1682,571992890495377430),(1683,508967235931873297),(1684,1135039063399170237),(1685,9076798003793396162695),(1686,508967236401635369),(1688,1040449724912705683),(1690,53330676531260),(1691,67405584369311056089612424),(1692,65289927291497307480203399),(1693,4990042282019735149658621567631494),(1694,62127776063527),(1696,9076784491345178968159),(1698,105007722962976),(1700,968384431541919879),(1701,12684599381),(1702,7932955736241568268438),(1703,463909248217456662),(1704,91816133935174),(1705,1148524020133838998),(1706,21442154643463),(1707,609136323133165828765366542398),(1708,959364588171894836),(1709,972885831676248197),(1710,7969961814377993674887),(1711,139653010940109),(1712,9408979012556504358964),(1713,100616321007668),(1714,463893304023654407),(1719,423386197419933718),(1720,84122639843380),(1721,1144046262788145329),(1722,626466878298031200566765748248),(1723,1040435979809603750),(1725,1148550411634647238),(1726,589329584920792348176835461254),(1727,38386715538020300621275180),(1728,34155696606866874814832713),(1730,83569393803297),(1731,901253294632539205489865859109),(1732,423386197889835033),(1733,68727664451629),(1735,8302034750497363517593),(1736,70126220901798828529885329),(1738,68723033915437),(1739,131957436235919),(1740,70125999554385140944257157),(1741,959370085729984564),(1742,4362280982),(1744,631424986976139899957829845014),(1745,9076694401206528942132),(1746,9335065929424986906676),(1747,116009483796532),(1750,62128917061649),(1751,46734479269894),(1752,968384431541919796),(1753,70126147164364328548991125),(1756,14295203927),(1757,1677860872),(1758,70126220505421030774784055),(1759,6235720156976914792583),(1760,8449599694789079015572),(1761,76171182117838041390915780),(1763,69825498636320),(1764,131947905663049),(1765,7969754636150751002757),(1766,1148541614467260563),(1767,67103352950408151892246566),(1768,1139534415213011092),(1769,65289115526652428863848584),(1770,463901001746030614),(1771,47833453633555),(1772,463918595274121235),(1773,33539064520742),(1774,436900846203641888),(1775,495452590436966473),(1776,508960090314432585),(1777,47832447000584),(1778,21103786568223535939442643953273323524),(1779,123315045791168742289932332),(1780,67625804152854),(1781,116558232870965),(1782,4649011904371877331020),(1783,508962288800735305),(1784,66498779337646440899985460),(1785,47832447107091),(1786,563017029335531597),(1789,8301994206003069091976),(1790,6510215185),(1792,8818336396986193051784),(1793,1139534415213011140),(1794,307043285955912527111399260236),(1795,139652338819167),(1796,131956697178148),(1797,84023517582450822507331602),(1798,17046675516),(1799,999917878961823879),(1800,1080917243191697440),(1803,4686036006805437079607),(1804,314470926228392185669124931588),(1805,38386900045993434027507756),(1806,4027015221),(1807,1080990362929848399),(1808,30829305680793252013326340),(1809,1144037465621504206),(1810,5152341173534926836468239774138518),(1811,8781695141205171814550),(1812,21762140573662811898560516),(1813,17531416839961858464342022),(1814,508967237542551600),(1815,1819489987276906528),(1816,436896997912944708),(1818,495452587550908438),(1819,999917878961954963),(1820,55528894382121),(1821,62128917127193),(1822,968389931113570457),(1823,572025879736991852),(1824,74357498236005668642668679),(1825,8560329705974398263431),(1826,463909248888594464),(1827,1031424930250530868),(1828,8191327264456335212694),(1829,1139534415213011077),(1830,27203967239142594794635270),(1831,131947905491009),(1832,990909029500002437),(1833,1022421581635739802),(1835,4649011904371877355596),(1836,963883583378350217),(1837,1148550411634647206),(1838,7859218306690127700020),(1839,563017030140936269),(1840,9076870068535266394247),(1841,391853303446970393),(1842,2069028632356399463574783756935207),(1843,572025879736737840),(1844,9076766458802244731033),(1845,463904850171043881),(1846,463901001410486280),(1847,972865490711109768),(1848,2287643987311497232388),(1849,2576175538829759720132764454305838),(1850,2089231806845254059076751081005060),(1851,8301994206003068993669),(1853,7969952794534355206277),(1854,8191322753160596349081),(1855,802222928558244474498941788230),(1856,3210048751038498021398),(1857,3800421132487614603289),(1858,51682885427219),(1859,968391028141875336),(1860,7969961814378463568008),(1861,53332018651161),(1862,896271856888840265),(1863,572008833883758630),(1864,391851654649405465),(1867,7969952822025367265413),(1868,4685936913316963606569),(1869,55531914371117),(1871,31131795439656287464644612),(1872,222105711386670),(1873,436884902143983641),(1874,30225285519868054475153412),(1875,74357129228998971589320742),(1876,968378385771577497),(1877,135802303840308),(1878,1004372540053184550),(1879,328789163828871193),(1880,311994743623349224523654709292),(1881,1035941177416278183),(1882,34156250045217882449068076),(1883,69827377856572),(1884,4686036006804967137335),(1885,162179173105668),(1886,1148524020133584948),(1887,131947905490976),(1888,34156176249234388490338350),(1889,7969714099905612619911),(1890,17531453733450004876681220),(1891,1751935993403334700),(1892,172880058922299996417120099891054009958404),(1893,34088820334630),(1894,572024229798355023),(1895,30226244885681618611650564),(1896,1085494519158989007),(1897,4169459609948582846505),(1898,7933005268139210072116),(1899,53331481927712),(1900,69826370871355),(1901,70126147164364874680680500),(1902,40134926082070),(1903,4169428067157797052452),(1904,360328106927792153),(1905,283753167957860360),(1906,562985691240636452),(1907,508942496182009897),(1908,860249655597301801),(1910,1085494519158644788),(1911,9408947487359112798260),(1912,508942496182009901),(1913,62129789599789),(1914,14905541230836763295776),(1915,628946386187182129598182703206),(1916,30829748429675369062522886),(1917,68727664943181),(1918,52232104517700),(1919,314466089750377500406322790441),(1920,572019281995808830),(1921,67627347927078),(1922,563012081197359145),(1923,68010047252092371845816372),(1924,3800358072196287201305),(1925,4990022472863264430258460295430169),(1926,7969952790685863182469),(1927,2398355985748178935849),(1928,5704851461),(1929,7969898772232433369169),(1930,508950742452011053),(1931,47831507476487),(1932,4990005140187314409279372042436633),(1933,62128782958640),(1934,4612235519709502054408),(1935,10201341985),(1936,37936372719621),(1937,123616465476733266517180420),(1938,105007051874326),(1939,72846562326921515114274992),(1940,572025877991931983),(1941,8560329707622524969126),(1942,8389042212),(1943,16979329088),(1944,88859811120683203371794438),(1945,30239321432071),(1946,68726724984891),(1948,12953026656),(1949,62128917241935),(1950,70126220870269782511984775),(1952,55529699713065),(1953,68727060529197),(1954,81923415318662),(1955,8389533741),(1956,68915339515612962590064692),(1957,631423777755140872551546732710),(1959,15101075580),(1960,101553901355192311743774736),(1962,1148524020133937302),(1963,360328106927661061),(1964,9076667379610442629270),(1965,40135865606151),(1966,252556090025577527100190015492),(1967,62129655373895),(1968,9076811514592278274198),(1971,4685936895723972141081),(1972,69825297096763),(1973,9408695262138332397718),(1974,571987392802971689),(1975,9335137994714801275044),(1976,30240126869509),(1977,68724644683836),(1979,8389492787),(1980,17113776240),(1981,139104394936384),(1982,3557171245),(1983,1144053406526062688),(1984,98417364869254),(1985,140204711870528),(1986,17114832960),(1987,38386973868998525884678188),(1988,3557138473),(1989,88859811125186252303917062),(1990,495452588557656105),(1991,16980385904),(1992,1139510768799842358),(1993,1139542662220480576),(1994,1085497268072390852),(1995,508966136890007593),(1996,53330676531248),(1998,106113677393944),(1999,869299194304921649),(2000,1819489987813892140),(2001,69827377356839),(2002,138553499295951),(2003,237713202851774116047855476780),(2004,68726724984883),(2006,4685981958110337048617),(2007,14905478154053499658272),(2008,9371846778645937561682),(2009,65289669010055928600780935),(2010,21104030036376312445122396702735024172),(2012,83572884037685),(2013,508966136889843753),(2014,68726725025845),(2015,8523364153085175996551),(2016,9664471134),(2019,5608458778882961834008),(2020,17114603644),(2021,562985691710447648),(2022,1148541612923519040),(2023,1148524020066385974),(2024,1148541612252430390),(2025,1031427681043161140),(2026,534855084150562462456311185433),(2028,1040432130579152948),(2029,508942495712141344),(2030,27203708975713965023019052),(2031,10847144917140509089798),(2032,609134811717862121814629720211),(2033,1013416029232005144),(2034,67706967008232606685118516),(2035,8449514115398290702388),(2036,6494042136800291659911),(2037,77078097834465200302645448),(2039,1787969185918369801),(2040,572024230469156911),(2041,12214345781),(2042,9076798001594171441305),(2043,572019281996005446),(2044,77077913371533560258347208),(2046,16980385856),(2047,572019282331172911),(2048,2361467000100808409132),(2050,628947897750361596845895303334),(2051,9372053975568166846516),(2052,954863736451145863),(2053,8523395679382884892825),(2054,74357830281905344559308966),(2055,8523368657784918974599),(2056,572024230267854903),(2057,959367336950964276),(2058,74659729681894429093560372),(2059,279805279438555332391464910852),(2060,62129655373872),(2061,4685864843627626668057),(2063,572019282331312175),(2064,13429734148748914368556),(2065,508967236468842544),(2066,563012082741321796),(2068,1112516666678870180),(2069,9076694401208206639236),(2070,1035927981732978822),(2072,4648867771589668995111),(2073,74357129233564145680179283),(2075,7969817686545534091396),(2076,572013781216280623),(2077,255033179546553311831286497284),(2078,69825632911422),(2079,2400521),(2080,4169401045560502591513),(2083,27204041026120537021349913),(2084,436889300593090577),(2085,53329065615377),(2086,571992889958408224),(2087,98531217821736868141146180),(2088,131949919068263),(2089,270245117787709446),(2090,1080995317645164711),(2092,8560320698774203703348),(2094,8560329707621518287023),(2096,69825498570825),(2097,118209782268051),(2098,53330676514864),(2099,19647295310230786880356356),(2100,2515298598248603998723620597235756),(2103,14942245545809868374022),(2104,38387564164811084083363872),(2105,4169401049959085973511),(2106,8523395679932775022742),(2107,1040457422299799716),(2108,9408884439714383716527),(2109,1013431426824708302),(2110,16911884341),(2112,40134322102289),(2113,40136536694801),(2115,14646962521644095184919),(2116,508967235126427693),(2117,1144046262788145343),(2118,29140413915141),(2120,29319661201414748022816772),(2121,8523364153085176357047),(2122,10134659209),(2123,30226466282644251840389124),(2125,124807321936022),(2126,9408911456361728368806),(2127,69825095983126),(2128,12819341489),(2130,3557064723),(2131,247727118711201797),(2132,139104327958615),(2133,62127776047141),(2134,139104395182176),(2135,88859811120687052333850660),(2136,139103053717710),(2138,1736791),(2139,8389091381),(2140,1728597),(2141,222105442885678),(2142,9076622334260735811609),(2143,62128917127233),(2144,1080963973643771957),(2146,1040437629076996246),(2147,1139531116745236676),(2148,33853944663714794848952324),(2149,53332152868889),(2150,1148538315999994006),(2151,125348016988201),(2152,116011228913830),(2154,3800452665382795665449),(2155,139101174472756),(2157,53332689936416),(2158,864791188107345973),(2161,53331213230105),(2162,959370086669557812),(2164,40136536825881),(2166,1035911484024823841),(2168,684626314707345432),(2169,69827377856565),(2171,139652204838999),(2172,139652339761278),(2174,104465886683271),(2176,4685981958111276490793),(2177,752170964343382110),(2179,14905478154053365456928),(2180,15101075568),(2181,59927410679853),(2183,69827377405997),(2184,963875881762865213),(2185,38387933104204405648506956),(2186,14646994047940528488452),(2187,345767763420896643920313983711795510304774),(2188,2576088874563385199977861585756204),(2190,69219305198682468769243342),(2191,46732801024005),(2192,1130522268021588116),(2193,40133852315653),(2194,59930162405413),(2196,76473450461726245939486926),(2197,572024230469304367),(2198,4685981958108189401125),(2199,35737685041177),(2200,508929300297293832),(2201,7969948290934727827509),(2202,38388006891177951707627582),(2203,572025877454987272),(2204,1787959290313637892),(2205,4899151889),(2206,38385424153325907137044505),(2207,574473397201542205999301558324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149c2b18c850911 0x1fac2cb41f18a3e 0x208211cc15902de 0x184c3ac41f183e2) (w 0xc3c4f286df072e 0x1c4c41381a905a2 0x1b5438f426398c6 0x3bda1acc58d0673)) (q (w 0xb7447381b10376 0x2a7c16882a3061e 0x98c1ac88270352 0x207c40b8c63001e) (w 0x3ec08981170a1e 0x98e0f8813b028a 0x98a1acc9ed0fe9 0x318c4134263850e))) (q (q (w 0x1cec1b0c81f050f 0x98c40d811917ae 0x24c052800703e2 0x1fa2003c10b1046) (w 0x159c2c840939bfa 0x45c09d80430a42 0x1aac15981a9001e 0x435c2a082d11236)) (q (w 0x41843fc40a586b2 0x24c2cb8daf02c6 0x39c007802f06b2 0x165a049c10b01da) (w 0xd6404980a502b2 0x42c003882d06c2 0x1c41687191046 0x29650d881e8127)))) (q (q (q (w 0x12cc16c839900e9 0xaec33f8fbb0de6 0x297a03ac6950ae2 0x6e435a85ab1c9a) (w 0x18f416c88290362 0x1d44e78e2d0de6 0x15ac34a868d097e 0x20ac40d84d90ae2)) (q (w 0x2942c8882f103e 0x5bc38c90d7102e 0x42c003882d0126 0x39c2a240759046) (w 0x7c60d48ab6814b 0x1d4131c73b17ad 0x208c0f8800f022e 0x1c41680a521ae))) (q (q (w 0x2b6c5628f4880eb 0x7c615789c915f6 0x1e41b880ab014d 0x86a053c16f0012) (w 0x68c55b802315f2 0x7c4053800f14e6 0x1d45218b11072a 0x5bc05290d71046)) (q (w 0x8e003882d0126 0x331c293856317d9 0x20b441190d71042 0x12443ef4075800e) (w 0x1c64049c82b0b2e 0x8c6d8815902de 0x1c416810b00ea 0x1c416870f1046))))) (q (q (q (q (w 0xe3c7008708800f 0xd8c5fe850d12a6 0x6740458dcb0a8e 0x44c08b800f0346) (w 0x198c1fc40238d62 0x1ac438485210cbe 0x2ae2b38fc080eb 0xe14055849900e9)) (q (w 0x344c268833112a6 0xe5203acdb1001e 0xb440cb81fd06c6 0x1fc045809100ea) (w 0x16b2011c0230276 0xac43588eef0bce 0x365c02840758d9e 0x1d435385091c86))) (q (q (w 0x1d636786b10e12 0x1d2055c5830295 0xac416481f903fe 0xac4367830d0156) (w 0x1d61ca891f152a 0x182c29086ab1031 0x255410181d5009e 0xd8c3808389032e)) (q (w 0xe3c7f440ab8d62 0x2ac03a8953058e 0x3c08b807f0286 0x36c401180ed01ce) (w 0x1d61ac85968047 0x4c409b40ab82b2 0x14b476a815901da 0x3c1c88546826f)))) (q (q (q (w 0x3b5409b8cd9022e 0x8e011816f0156 0x674055c45d181d 0x25c30489411fce) (w 0x8a09bced50a5a 0x208c003810b0e26 0x22cc7d888948047 0x18140d1c8e713c6)) (q (w 0x6742a38941061e 0x7c62c6842301da 0x177c5ae832f1495 0x22cc45684bd0732) (w 0x318c26c84df0aba 0x19247c3862483f3 0x2d741978a410c42 0x223444782391336))) (q (q (w 0x2bfa0fcc1f9112a 0x2e5c766802f13aa 0x3c26c84df0d7a 0x248c443887f1102) (w 0xc3c16880e703f2 0x17fc30281b10346 0x7c414c89410406 0x108c0118823026e)) (q (w 0x7c6085858d000e 0x117c40f82871041 0x1634211813703e2 0x7c608580071046) (w 0x7c40fcc7191059 0x108c09b813483e3 0x209a09ac0910b1a 0x4de40f88211202)))))) (q (q (q (q (q (w 0x1c08581351045 0x45c6df413583e2 0x29486b8547001e 0x151c5528cd883e3) (w 0x1bfc6af851883fb 0x3b4098800f08ba 0x14b46d881fd02de 0x7f605290d70846)) (q (w 0x7f40ac816f00e9 0x257403a41ff8b1a 0xb240bf813680eb 0xe540538a950562) (w 0x108c86b8075052e 0x294076800f0b1a 0x3b400781171772 0x2940fe81ff03e2))) (q (q (w 0x163438f40758b1a 0x1c011813500ea 0x2442003c10b1046 0x464551402381ce) (w 0x29622e851c80eb 0x3b0a053cc4d0e11 0x193428e410b82de 0x4d608b81410086)) (q (w 0xb2a09bc2891fd1 0x291c44841f18d4a 0x1a0fec4bb111a 0x8e687281ffa16a) (w 0xb1e0bf81a51c11 0x1bc43e8abf1cb9 0x79425d91311116 0x7f2186c00702fe)))) (q (q (q (w 0x1c54389842319b6 0x3f0444541fd800e 0xd96061881e86b3 0x291c4ae882718da) (w 0x1fba1acc4bb06b2 0x86c1478359061a 0x1c5438982c706c6 0xb4411c82b1000e)) (q (w 0x159c41581fd102e 0x246c16383630e12 0x20b438982d103e2 0x44c43f941f18e1e) (w 0xb72186c0530e86 0xc3402880fb0b42 0x13dc06183f51036 0x5fc00481ad102e))) (q (q (w 0x14dc523882680a3 0x12ec415882100a2 0x198c387882d03fa 0xa3c32f825f04ca) (w 0xa8c00382d10436 0x1c4c11c82af0562 0xb1c416405183e2 0xb4402881f18e1e)) (q (w 0x7c41b140518e26 0x146168871300a2 0xce44168925000d 0x14c40ff41f180a2) (w 0x4fc56c82ca83fb 0x5cc00384f71902 0x7c60f881fd03e2 0x32346e3829d17b5))))) (q (q (q (q (w 0x209470386bd000e 0x1c27b805103e2 0x7c40fc8051105e 0x7fa028c1f10e3a) (w 0x3204783800f14c6 0x7c629a8173142a 0x26a0fec5312169 0x37ec29880f11902)) (q (w 0x239c44a40f182e6 0xc3c00380f10976 0x1c5402890d7105a 0x6421340f183e2) (w 0x322c5778ced0b3e 0x14c4664808500f2 0x3c425d88211bf6 0xcc419b8007071e))) (q (q (w 0x660f8817300a2 0x13dc0918ac32169 0x5cc640813f000e 0x1c0fe81f10032) (w 0x3c625d80068033 0x48e36f8f3b16fd 0x20aa00cc0191049 0x435c416830f0246)) (q (w 0x254c12080070032 0xc3c70680510e26 0x6602890d7105a 0x1acc07d8aa11b41) (w 0x1b7441786bb157a 0xc3c15788e713c6 0x20b400383371466 0x64028895321ae)))) (q (q (q (w 0x18f41e88c88800f 0x14603f88168033 0x1e00380f10a01 0x984059833b0729) (w 0x1fe06280cf08ce 0x2ce42e80c310a9 0x206a062c32d0dbd 0x3c08b8cf91ba6)) (q (w 0x28bc31340f19d0e 0x3e24218868f00ae 0x205c4c887bf1c72 0x85412081af026e) (w 0x1ae440d4057800e 0x29ac45440f181e2 0x4de1c886ea8247 0x20ba0f8c209102d))) (q (q (w 0x82440b8f8d20a2 0x30bc2e185c90c56 0x20a4003907d026e 0x341470785190792) (w 0x45c0a1900f11ca 0x23da0fec4ed01e2 0x5642b38593022e 0x41f20ffc1170286)) (q (w 0x7fc67981fd2162 0x20aa0fec0f1000e 0x2c438c88ff2206 0x20a43ef882700ae) (w 0x30c08588cb062e 0x117428c8567000e 0x20bc36a81171d0e 0x3a1c22e8c990d62))))))) (q (q (q (q (q (q (w 0x7f4003907d022e 0x3c02bc0f1201e 0x3a02058c52d1d0e 0x17ac2f683c90362) (w 0xbc42d840f1820a 0x7f649a84268217 0x132467f86c916f9 0x11643a441ff87d2)) (q (w 0x8e612c8ff08413 0x1f5a130c42d0c51 0xc41be912f048a 0xc7c09781290702) (w 0x26040e585c084cb 0xabc5768afb0036 0x5843ef428f833a 0xb1e0ae87fa853b))) (q (q (w 0x38a165cd851049 0x1f7a186c5310a56 0x4440078161010a 0x56409f8c81028a) (w 0x50c03c829c810b 0x2146638d712012 0x1e611d8159061a 0x2163ee816b0fdd)) (q (w 0x5b60b3816d1015 0x205a03cc079058d 0xdfc414827d1fb2 0x230c0d8834712da) (w 0x1ae403c89c312b2 0x8ee416870d105e 0x205c1478b891fb1 0xa7635c84f7077e)))) (q (q (q (w 0x230c0d8834712d9 0xa3c4178b8912b2 0x230a186c6b90b7e 0x3a8c57d83471712) (w 0x205c59b827d061e 0xabc14e8829061a 0x8ec41286b900f2 0x8ee416844d105a)) (q (w 0x2a8c54d8be71591 0x4bc07d805312b2 0x12ac294800d0252 0xdcc3868b63103e) (w 0x208c35c812500f2 0x8ec4158817124a 0x31d4410430d905a 0x164032803d165e))) (q (q (w 0x2d8c0978129103e 0x205c054807905a6 0x20ac1868825124a 0x207a02cc82d0476) (w 0x2dc43ef423b807a 0x16b415c821a861b 0x26044e48fd3032e 0x46c2688aa31fb2)) (q (w 0x164495828f001e 0x20b449288230d72 0x392c43e4059855e 0x33bc28b800f03fe) (w 0x14594428f8992 0x282c09542b990b2 0xe643d18daf1fde 0x137c65b8c7b097e))))) (q (q (q (q (w 0x36ba198c55d09b2 0x182440b43398952 0xd6600387fa8677 0x34e2042c16d0109) (w 0x1ac47f5416d8a5a 0xe162c2897c86e3 0x29421c4c5331d2d 0x14b468e438f855e)) (q (w 0xefe3248c7c8723 0x10e206fc0df1fc1 0x1abc33643f5848e 0x76e5c481da8847) (w 0x311a1ebc3d708ad 0xa4440b44398c36 0xa4e14988168523 0x205a0ccc199102d))) (q (q (w 0xa2440b4197832e 0xa5e14b88168513 0x205a14cc299102d 0x17ec40b444d8c0a) (w 0x116e303881688af 0x205a22fc5ff102d 0xa6c40b44678c02 0xa3614688168537)) (q (w 0x205a145c28b102d 0x25440b40918122 0x25e04b8816812b 0x205a045c08b102d) (w 0x1ec40b4087810e 0x20e041881680f7 0x205a0cec19d102d 0x73440b41cb8396)))) (q (q (q (w 0x73e0e78816839b 0x205a0eac1d5102d 0x66c40b41d383a6 0x6860d088168337) (w 0x205a047c08f102d 0x74440b42018402 0x816102881683a3 0x205a101c203102d)) (q (w 0x81c40b420b8416 0x77e0f281de840f 0x7820eec1e503b9 0x7940d641e183ca) (w 0x11fe0f28610835b 0x26a244c1e50c1d 0xaac4cb409b83ca 0x126639d88c283cb))) (q (q (w 0x127e19586671d6d 0x82a280c7650b9d 0x74c2f845098532 0x14b404b84148a1f) (w 0x14de0e8800e8a6b 0x43922a0c25b03b9 0x11342804545855e 0xe7c19389e48a8f)) (q (w 0x143e35b850e8ac7 0x7a2cfc1d305c9 0x1d5c1a5401f964a 0x23ca1a5c597089e) (w 0x1f522d0cc091336 0x30fc2cc84c11e46 0xbea2cccdd907a2 0x3f7c0c18eaf04ee)))))) (q (q (q (q (q (w 0x2b9434683d11afe 0x4246b785071b12 0x1f3c3d187690a06 0x426082909f0eee) (w 0xb0a0c1c9251059 0x81a17dc12b0026 0x81e14d81d308be 0x1952281c01d0ca9)) (q (w 0x12ac5f245078116 0x216042812e8957 0x23c49f819903e1 0x35dc0cc8a328b63) (w 0x1ae473445bf83e2 0xc7c48c82648b83 0x1cd22e1c15d04cb 0x103428d45c998ea))) (q (q (w 0x44ac493440d8a42 0xa4c146821a8bcf 0x72c12b82e48bf7 0x25c19d841684af) (w 0x18060e98a6e8bff 0x28cc1fb804d0f11 0x386c08446058a1e 0x186c30e831b0c8a)) (q (w 0x207c473899b1c2e 0x42640d882d1056 0x422303c715105d 0x20ac4168e170c86) (w 0x1c6c38e86071036 0x41f400341099046 0x206c084871b0ff6 0x1826074813e8213)))) (q (q (q (w 0x1822306c08b1ced 0x1440346098222 0x7b45c1460f9026 0x1aa46ab461189ee) (w 0x3ec17282eb068e 0x189635b81d31092 0x182481b8051001d 0xa7c40e46098c1a)) (q (w 0x20b419681768c1b 0x812313c92502ef 0x33e463c464d8342 0x46435c82e51c7a) (w 0x198e0cc82028cab 0xb92333c05100ad 0xb52336c1d1023a 0x1ae42648c9919ca))) (q (q (w 0x1a6618e8ef085ab 0x162a34ec0910285 0x16ac3328465154e 0xf9c35a8bbd0bf2) (w 0x3a7c01b8f5c88cb 0x38e4499812b0552 0x162e50180710312 0x19967578bd11701)) (q (w 0xe601a80390255 0x2df20d3cc07034d 0x32642d682b70a96 0x2e24849840d001e) (w 0x2a2c35c83b7075e 0xc844af440d8992 0x24c41b681e08a97 0x3c69882b720c6))))) (q (q (q (q (w 0x50404680970102 0x310c0fe436d8232 0x2ae445141fd870a 0x1b3e0e985c08d93) (w 0x78237fc17f0fe1 0x161428c471f9846 0x1c8e8668b7d084e 0x2f3a16ac11905a9)) (q (w 0x2ebc5b34743868e 0x3e34397863b0d26 0x9a4101472f8376 0x2440be474f82fe) (w 0x3c323acc141027e 0x110c064476f8116 0xa6c1058419008e 0x32625384210676))) (q (q (w 0x3b409886ab0149 0x29601182d10592 0x4c608a81d11aa5 0x27f220ccc771931) (w 0x68622b85ab0342 0x8d41c990550405 0x14440a08143004e 0x1ac428983e108ba)) (q (w 0x216a013c4d10d46 0x3d5409b82358246 0x1aac35180070286 0x216c7c18122826f) (w 0x21b400381238232 0x4dc7c185608727 0x133c213843b0726 0x1c8a013c86d004e)))) (q (q (q (w 0x1c01384210246 0x116c364402790da 0x3e044cc8291041a 0x3d540d881cb0792) (w 0xdb40988d530a3a 0xcb4465885b0232 0x48e00386b11152 0xf6203ec36700f9)) (q (w 0xf0450f4137864e 0x69e20681a6865b 0x2f8a1c9c61521e5 0x2abc24785670362) (w 0x357402b43d98c7a 0x199a02bc4c90012 0x16fa206c0090992 0xa240d7821b056a))) (q (q (w 0x74c10581f10522 0x74c4a341af88ce 0x17ea0c5c1190316 0x10ee2e0820b056a) (w 0x110e4a68bdf1e01 0x147a247cd3108c9 0x93477c44a78782 0x6ec7568c20899f)) (q (w 0x144e0768a9e8a23 0x3aca2b0ce7b206d 0x674168446988d2 0x2640d345bf81da) (w 0x11720d3c4c91516 0x132420c466789a2 0xfc0218c988833 0x1c8e0e985068d93)))))))) (q (q (q (q (q (q (q (w 0x17bc15987650599 0xba412d81e08bdf 0x96e15b811b20c6 0x7c23c0cba51151) (w 0x82a3c3c20d205a 0xc0e17282eb0606 0xad417281cb0435 0x358a3c4cadd127e)) (q (w 0x117c10547a78eca 0xadc7aa47ab83a6 0xa4404586628f5b 0x1aac15b8995001e) (w 0x180409881d30d52 0x1ece00b890a8cc7 0x28dc2f6846717f1 0x86432f86a50d52))) (q (q (w 0x180409881d3042a 0x8661b386af0cc6 0x3a331c1110f59 0x14404582010266) (w 0x1e0c7d08eca8403 0x115c79546a584ea 0xc0c0f847ad83a6 0xb9c85082048607)) (q (w 0xd461a8849c8f7b 0xcdc4a981cb071d 0x12761b3866c871f 0x20c19d81d10a11) (w 0x86c0cb820c8cdb 0x38da020c1cd0082 0x3c234ca3d08d2 0x14404581390a0e)))) (q (q (q (w 0x25c1c480b08273 0x73c80640b18992 0x1c6c43447d188be 0x18ac005840a8fa7) (w 0x11343b285d28faf 0x16045758d3a8fb7 0x245400747dd8d62 0x1ffc2cc47eb938e)) (q (w 0x1ce461686ef080e 0x313a2ccc5a707a2 0x1bbe5a984ef19d2 0x2aca020c0410409) (w 0x182239cc2b701ea 0x328a304c53102e6 0x230434a84c1211a 0x215485f88608fe3))) (q (q (w 0x17323fac85b10a6 0x3a0cdc6330336 0x20fa319c0510116 0xadc31947fd873e) (w 0x20c60cb89c8902f 0x20ce08880e70a9d 0x153c4a480ed0a6d 0xdf229bc6b31066)) (q (w 0x1ec1014837921e 0x1cd47d7483983a2 0x20fe0b582649077 0x4760e8811d12b1) (w 0x14da19ec33d1061 0x88478a45378232 0x82c3b2860a9063 0x393c40f48418406))))) (q (q (q (q (w 0x20ea421c825103a 0x3a2c401483b9686 0x164c193834a908b 0x210c385882d1093) (w 0x2f5473a484382ca 0x5ac03c8800911b 0x2094421881c915b 0x23060ac8d449087)) (q (w 0x46435581431262 0x14ac2c0886305c2 0xb863868dcd0c66 0x210e31a8fc91085) (w 0x231e40d862d104d 0x210e41088431039 0x38aa467cad1191d 0x1c3c416424d849a))) (q (q (w 0x1a475c84311c3 0x23ae42188eb140e 0x325247ace8b1049 0x209440f882b0662) (w 0x1c4c47588290ff6 0x1c2c41643319086 0x210c38a833091d7 0x18ec5b343319042)) (q (w 0xa2471689a71087 0x23de1ca82690522 0x241e3d989211601 0x14523e1c7c3001d) (w 0x207228ac2a51b2a 0x26dc40e490d99a6 0x246684381289223 0x204a48fccf51059)))) (q (q (q (w 0x24444104921940e 0x13a63ea84e89223 0xb9c57d81cb1301 0xcf456e893f1712) (w 0x206c491c6b1055e 0x233a494c82d1222 0x35c41b648cf8daa 0xdb629688cf023a)) (q (w 0x165c2c9844f09c1 0x200442d88cf82d6 0x24c603c88489257 0x24a41b6892b104a) (w 0x3a1b6c9110662 0x45c0898787033a 0xdb61b6881c9253 0x113c495ccb711e5))) (q (q (w 0x12ec62989338b2e 0x20946d881591606 0x24f648883310dda 0x24f44a0ce8b0ff5) (w 0x26b249ec82506da 0x2941068159061e 0x1d9404b852d1b62 0x296457881108b6)) (q (w 0x27742278cb70dad 0x192c2c98597196a 0x14b4494814302b2 0xcec3fd82d3012e) (w 0x29646786b1014a 0x16fc28c866711c9 0x199e04b852d1252 0x29b43bd879909d1)))))) (q (q (q (q (q (w 0x199c40785a71856 0x159c227834b061e 0xff42c98597196a 0xcec3768b990976) (w 0x50a1a5c2d31056 0xb2c04b852d1252 0x20ac19d834b02b2 0x2a1a1a5c0a505a6)) (q (w 0x3de4052834b02d6 0x2444198893d104a 0x29641e881d06da 0xd2e2e9839709bd) (w 0xd2a1b6c6351059 0x1c341b6434b8c26 0x271475a40a5814a 0x12f48198b5d1e8e))) (q (q (w 0xdb626c84df0d1a 0x20aa052c0a51039 0x3a2c43144e98e22 0xe5c26546679152) (w 0x1e6619384cb93ca 0x2082467c28d0419 0x169450e40a5814a 0xb8c850820291cb)) (q (w 0x7c4027878685c7 0xa5c7a2807e809f 0x257489981451cde 0x3ad4819407f82b2) (w 0xc5c19484bd0ace 0x2c0c46584d90b26 0x14b4358870f00fe 0x1fe0528331012e)))) (q (q (q (w 0x1fc013870f0245 0x14b441583731036 0x20a419880a5012e 0x29438a84bb1046) (w 0x1c5440d88251282 0x27744164027814a 0x137c1cb85d30c26 0x116c38789b902fe)) (q (w 0x229203fc331014a 0x159c38785930246 0x38f43db8e7d02b2 0xd9c19880970a5a) (w 0x299c4584123814a 0x20943fd870f140e 0x9c052807f0246 0x9e41e80a50e2a))) (q (q (w 0x1fe14b80950419 0x1f92091d0f11f8d 0x48e0918c711d16 0x48c454834b13b9) (w 0x116c3b2870f00fe 0x9c00383311056 0x268c4ee407f814a 0x9c1ac86671d16)) (q (w 0x1fc3878825014a 0x2c1c463407f814a 0xb4c1c78923105a 0x294013882b00fe) (w 0x9e05287150d62 0x1fe359838f0c59 0x9e41080271079 0x206a091c15f1605))))) (q (q (q (q (w 0x1c4c013433191ea 0x2c644794027814a 0x209c636839f1dfa 0x206a052cb03103e) (w 0x1c8c18145d3921a 0x16ac1f581d30232 0x3a34383466788ae 0xb944a386a910de)) (q (w 0x122c08c85c10cce 0x219c439886d1006 0x174c0e986af136e 0x74c85e4707804e) (w 0x23d601386af118f 0x24fc4ca86ab0c5d 0x3cac83c85ab0336 0x42f20cdc1d308ae))) (q (q (w 0x23d440e462f8d5e 0x1aae41e85d30e0e 0x1c1e41385d91059 0x115c66982371fa1) (w 0x21742ec8fd091eb 0x9c86088f519a6 0x20b247ac81d0d56 0x9c0cd8457046e)) (q (w 0x1ff4406423791ea 0xb8650382d305c2 0x243629581191c91 0x160448682e11009) (w 0x74c11b862f03a6 0x207435588f5004e 0x29e40268302846f 0x16ac22b8f2b0846)))) (q (q (q (w 0x9c026c1d30d5e 0xb843fe889885c3 0x23d411b8a9310f6 0xee405a42378976) (w 0x7541f384670a6a 0x14b40fe42e1920a 0x7f61f38467012e 0x25404244238ff6)) (q (w 0x24643ba408580a6 0x263c1a683750c5f 0x5fc04281f10362 0x206c465890b044a) (w 0x7f421184670c3e 0x1abc0ec82ee810b 0x1aa416587fb1386 0x119c04281d30a1e))) (q (q (w 0x8dc40e81fd07ce 0x3a042c83d004e 0x2a246cc84d10b0e 0x14a451d83e70d02) (w 0x9c11b84671046 0x23aa042c0850976 0x21640e8085137e 0x7665e18c430d95)) (q (w 0x194c68f845f0a5a 0x8de5df86a707ce 0xdac31985fb0f55 0x235c7138d770222) (w 0xbbe329845f03a6 0x27721b5c8e10109 0x812211c4571432 0x197c4ca82910332))))))) (q (q (q (q (q (q (w 0x1aa4007842311ae 0x180424e906321a2 0x9c40d836703a6 0x405a211c36b010a) (w 0x23da24ec9070916 0x56464a85671a96 0x12722c3c48b0b2e 0x1aae4c784a918ea)) (q (w 0x175435583470b0d 0x108c4158085004e 0xdae412881f06d6 0xdac0fe89410845) (w 0x1c4c41e8825004e 0x2160428715010a 0x17346d986e505a1 0x20b21b5c5ab0eca))) (q (q (w 0x108e042881b1246 0x1b3a2c3cc6310b9 0x34a416846ab855e 0x17342e78db30882) (w 0x1b2e2d584570eca 0x24c443380bd10dd 0x1eae31a886c8d9f 0x1eac367863510e5)) (q (w 0x214013881b0016 0xe5c46446cf8846 0x1eae2e685cf0c26 0x164a464c5ab0eca) (w 0x165c23e84870b42 0x20040b588c91346 0x1686430885310b6 0x4746bb85b1001d)))) (q (q (q (w 0x168415781d320c6 0x108c367846703fa 0x108e27b8085004e 0x36cc10d82b10599) (w 0x16ac77687650fa2 0x21542c385a188be 0x108c35782370d56 0x161a2d8c027010a)) (q (w 0x27222c3c8551192 0x474007819d0f7a 0x1aae15781d320c6 0x159c5e783471a11) (w 0x5ac5df86a10b26 0x214c42d88010b0e 0x1c2c41685b10d56 0x9c357842308be))) (q (q (w 0x115c1b54423810a 0x21fc85f88ae86d7 0x135c61483de8b0f 0x220c1cf81651dae) (w 0x64481f80728b63 0xf3c22a86191a4e 0x11ec00989e71ebe 0xf7a039c39f0812)) (q (w 0x240403989b31bde 0x229c43e88a3073e 0x594052407390da 0x175437685870b62) (w 0x2140fe836b09ee 0x3bf41ef40a5804e 0x122c4d985911bde 0x21cc433886f1342))))) (q (q (q (q (w 0xdac27b85d5014a 0x1cc013808503fa 0x4940fe882d06d6 0x13dc04280270baa) (w 0x29685f881e80e7 0x23e041808f001d 0x2c0c62990db1641 0x1cc4a0842286d7)) (q (w 0x115c4644073904a 0x185456a86de879f 0x102636a858718c6 0x26cc1cf84f507bd) (w 0x102444188af050a 0x9c480c428589ee 0x6443ad87730e66 0x5c60486df1d36))) (q (q (w 0x19d460186150b6a 0xf7e5cc880d172e 0x5ac62a847d09c1 0xa140fe882b07be) (w 0x21401385d5079e 0x2f41e7886e850b 0x219c0fe8844817b 0x9c1428873017a)) (q (w 0x20940398423010a 0x2f61e7836080e7 0xa3475189a70e85 0x184c34482690526) (w 0x159c22788f31812 0x31542c9864b08ee 0x117c32986ed02d6 0x2f411b87fa83fb)))) (q (q (q (w 0x23ac38584f703fa 0x9c0398085103a 0x216a039c83d104a 0x2f62d5800b01e2) (w 0xd620fec2af0c01 0x1cc0fe881b1d16 0x9e4128027010a 0x18d440e40739f92)) (q (w 0x9c38a8073010b 0x3aa410c40279042 0x34a2039c36703a6 0xf5483941fd8882) (w 0x11244db8f84846f 0x1a8c1e4872e850b 0xa4e358851b0a32 0x1c247b5825f03c1))) (q (q (w 0x3ec14941e1857e 0x23a447c898e84bf 0xafe18b848b0ea2 0x31b21b0c83106b5) (w 0x46412743cf8596 0x1cf2127c2af00f2 0x3ec01a82dd055a 0xd60dd82930e5e)) (q (w 0xd41efc56718a5 0x20a476f8e6d0026 0x14b41fe827d0d8e 0x93c40d8125014a) (w 0x20b40138dad04fa 0x2c7a01ac825050a 0x310c213808907be 0x207c1f3852d070a)))))) (q (q (q (q (q (w 0xd46d687df217e 0xd1c4214035904a 0x2260dd82df1c6a 0xa1400380351039) (w 0x29680c8492806b 0x165c23e892b0b25 0xb2c27b86ed1606 0x20b44128f85006a)) (q (w 0x192c4998592806b 0xd40b284f70dda 0x93e003881c806b 0x1fea01ac035050a) (w 0x165c243847d160a 0x206a01ac0351e3e 0xd441243df80f2 0xc942e48fa0806b))) (q (q (w 0x2f3413e8b3706fe 0x1a8c0e244099716 0x16046a780890792 0x7162c0829301f6) (w 0x1c38680851059 0x21c2149c285006a 0x29fc6d9436d86da 0x1fec31a80588847)) (q (w 0xd41428715103a 0xb3222ac81b0526 0xfc007801b003a 0x109c2d1843f0822) (w 0x2c3454484d10946 0xf9c3408a3b070a 0xa4c3fd401d8a52 0x6ec75384d8870b)))) (q (q (q (w 0x115441485810d62 0x1b4221fc027006a 0x43a443a44558562 0xd43fd870d010a) (w 0x219a042c0270526 0x1c3404288850c6a 0x21601a8715006a 0x1604142843f003a)) (q (w 0x1a8c0f0401d806a 0x16043588aa91512 0x218c1578d9d01f6 0x9f41bf83470e1a) (w 0xe1429481591f9a 0xa1401a801d010a 0x18d41b641e1804e 0x14a42c086b103c2))) (q (q (w 0x14620f0c035010a 0x784142c3e71386 0x14a400e81590b02 0x78601a8385010a) (w 0x1c344388409116d 0x14a40e2801d02b2 0x9c01a8385010a 0x16041c2828503c2)) (q (w 0x214294801d02b2 0xc341c24085806a 0x740ac808502ea 0x764158027006a) (w 0x20f201ac25f0111 0x84a00ec821003a 0x21616f82dd0556 0x7d2044c3251e85))))) (q (q (q (q (w 0x3c6c2bc41758e8e 0x7860328de2838b 0xf741ba80711665 0x3a146eb8f1b038a) (w 0x9f40dd81b90ea2 0x3e843da879b0692 0x11cc39a41b98112 0x3e840dc8df303ea)) (q (w 0x39c413e81e10112 0x226082808903c2 0x720dccb9f0925 0x97e4df81c591d6) (w 0x302400984012191 0x23cc0f781f51632 0x164c1af844f0492 0x1e42cb8cb50c96))) (q (q (w 0x19bc3768b991036 0x97c27b8027003a 0x4e412883d038a 0x97e42980071001) (w 0x230a142c7130039 0xa1440e42938232 0x75a009c013061b 0x138c7de89e5155a)) (q (w 0x1b7a0ebc321054a 0x2fba1b6c9e50fce 0x169c55c818516da 0x6160dd8b2d17b2) (w 0xe160e2832720c9 0xc448e80710a29 0x27e40fa8c751ee2 0x42dc63a8aad0ea2)))) (q (q (q (w 0x27721eecf71054a 0x6543b187cb2042 0x656647903103de 0x84a200cf2109bd) (w 0x1a3c36085b71206 0x102636e89e50dbe 0x40c40f7912513b9 0x10041ee81950812)) (q (w 0x6541978c8e832b 0x7433786ed09ee 0x7141c28013004e 0x743888825107a) (w 0x656388801c8027 0x20740098f991049 0x31d43a84013850a 0x21c2142c98f216e))) (q (q (w 0x15021c2c01d0e26 0x2ab21eece5b151e 0x8a436c4401854a 0x2f3c1c244098dba) (w 0xe1636a801d0e26 0x4a21fca6b10e9 0x1592009c01d0e22 0x2032239cf771bea)) (q (w 0x11e46f344e1800e 0xde432585971ea2 0x1dec3d787c706da 0xdb65cc87790e66) (w 0x1e0c3d783df1ea1 0x2e642718b970ac6 0x9d4135827b06da 0x9c0e2882506f3))))))))) (q (q (q (q (q (q (q (q (w 0xc34009801d0cde 0x9140eb8212861b 0x2e547b890b7050a 0x158c0c2882883af) (w 0x9ec135836d172e 0x743378013172a 0x11ca142c6ed004e 0xf7e34786950556)) (q (w 0xb64109835b16b1 0x2e540dd89db07be 0x2db42a889b286b7 0x2e5c2d380a9030a) (w 0x6ec4ed835b0b5e 0x1bb40eb82851052 0x9c009801d0cde 0xc340e288250976))) (q (q (w 0x9ec135836c830b 0x11dc7934285972a 0x159c2c18591084e 0x7141bc8630861b) (w 0x7433780270026 0x158c0b28f5086b7 0x2e643bc8b970f5e 0x2e5413d826b050a)) (q (w 0xe1435d86d884d7 0xf74205830d0c26 0x175413485f71da2 0x208c16981850ca6) (w 0xd6c37681d704d6 0x19bc0138013038a 0x21ba186c4bb003a 0x9145bc436d89c2)))) (q (q (q (w 0x79c34a8ddb05b2 0x24044d989e52092 0x1a9c0ec41e7873e 0x347c5df83e70a5a) (w 0x194c40188670bfa 0x2a41b681e70e26 0x2e541358823061a 0x9c376835b03ae)) (q (w 0x614009801d0cde 0x4e41281c50976 0x3642013d1390ee9 0x6540094185895e) (w 0x4d45f640139042 0x149c4978cc70dce 0x3fd467780a6826b 0x29e29384c90d62))) (q (q (w 0x1104465830f0bc9 0x3c920cac55f09da 0xbb428d80a701f6 0x149c26486b1032a) (w 0x4d40e2c6c70026 0x4c35887270fea 0xbb40ff8ff483af 0x1c9c29386b119fe)) (q (w 0x20020ebc01303ae 0x76642d8853107e 0xa9461b888d1989 0x5ac18890a702d6) (w 0xb2c4d241e79196 0x2c4c7c5426b9022 0x3e843ba87350ed2 0xd34384863b1de6))))) (q (q (q (q (w 0x2b02186c3470692 0xd6e1e483ff1362 0x9ac1b6caf71055 0x2074412881f03ae) (w 0x1ec043800e83af 0x21e4ed8ea080f7 0x33fc17681ff0a2d 0x9ae29284c90d62)) (q (w 0x117400780830821 0x301c2768c1b047a 0x109c1d785250992 0xde6135872685db) (w 0x1fea0ebc01303ae 0xf7e00983859426 0x201216ac52705a9 0x75a1e7c811079e))) (q (q (w 0x23040a1447387be 0x46416a85370d92 0x1ac40098c510a4e 0x11cc2b383cf08f3) (w 0x75c23c880b03ae 0x75c41f8922879f 0x20744128727079e 0x1474743845c83af)) (q (w 0x132408c8097060e 0xde40eb43078a4a 0x12c29041d78026 0x20d442e43799d66) (w 0x25846e68ae1001e 0x132457588611002 0x4c19088cb0a46 0x4c1c2870d105a)))) (q (q (q (w 0xf04812886e879f 0xd1c5b39121072e 0x2b84007885311c6 0x21d44018c511b9a) (w 0x2bac1e7887310e2 0x11ac386859d01f6 0x10dc29184c90fba 0x100a1e7c6b10026)) (q (w 0x217c42a8ad1019a 0xc3c066447390c2 0x3c6e68d9b1022 0x2d4c50f87650782) (w 0x336264852315d6 0x2ec44a182271d61 0x37344024227a04a 0xf04066800f0806))) (q (q (w 0xe5c3768227104e 0x2bac5a98b99143e 0x20a400984c90a46 0x148c26487dd0896) (w 0x21ba066c82d0026 0x277c6e6800f094e 0xe5c06688731006 0xf3c4168b53143e)) (q (w 0x2bac21b83c90e1a 0x132435881d70a46 0x10341fc40cd8026 0x204c113c5271fea) (w 0x1fea1e7c6b10e1e 0x3e941a24479838a 0x10341e48ae113b2 0x221440985271fea)))))) (q (q (q (q (q (w 0x3f3c23c88a91176 0x33400986b1079e 0x4c11387fa868b 0x10ba113c0cd0d62) (w 0x1324293840d15c2 0x89c3fd84250026 0x1c5406683450daa 0x89e0098385019a)) (q (w 0xa4414483630cd1 0x3acc0218840868b 0xfc420404387f2 0xd8e021852106f2) (w 0xa5c71684b508e9 0x11401f884104d2 0x1ac41f785210096 0xd6201fc0130992))) (q (q (w 0x1f2022c0cd044e 0x336157838f15f6 0x11407d8d9d1039 0x89e0eb80130b3a) (w 0x49c4d2437991c2 0x3ec29083c9080e 0x122c00984c90d62 0xf3e50388e0824f)) (q (w 0x261c41343f9844e 0xb34187817f0eca 0x11d607582b3125a 0xd140218363194d) (w 0x10e00984c90d62 0x2ff4235833716d1 0x3cc0ce852105a2 0x10c01f800f023e)))) (q (q (q (w 0x49426486b108ea 0x89c1fc8715008a 0x1c5441283790026 0x1ac4066403f844e) (w 0x10c01f882a8087 0xfe40f822707f2 0x4c01f826b1059 0x30c4d180c48087)) (q (w 0x330c53580131002 0x1ac45c280fb0086 0x9ac11a803f0026 0x10e01f8013001a) (w 0x281c022ccc31025 0x284c41280fb04d6 0x1ac45c28043001a 0x103a021c013007e))) (q (q (w 0x26422e86cd0b5a 0x145c0218c0705da 0x14945a8826b19de 0x1324358803f001a) (w 0x42c465e403f8026 0x13242938b1f119a 0x27cc186883a8087 0x336483848b02d6)) (q (w 0x207208fc1692101 0x1754358881b019a 0x4c5bd881f0d8e 0x10c3fd803f1056) (w 0x336412803f0026 0x1272113c1651091 0x8d65a1898f0952 0x3d2a066c0cd0e4d))))) (q (q (q (q (w 0x238c4fc83470362 0x19741f6852101f6 0xbb600984c90d62 0x174a066c3cf0199) (w 0xe14066c0cd0e2a 0xfcc49d430d8026 0x1ac45c485211ed6 0x1ac485e433783a6)) (q (w 0xfc066830d03a6 0x14c101430d903a 0x20321b1c269068b 0x4b4408881312c2) (w 0x5e405182f9061e 0x664101805300f6 0x197c07d89950522 0x427417286a90342))) (q (q (w 0x1c3c300833720c6 0x74c264830d06ce 0x4c0668a13007e 0x204c2ec880c825b) (w 0x231c00981a11022 0x2e2438a881d0e1a 0x334509812d0b3a 0x3363588013007e)) (q (w 0xfc096c0430ff5 0x3341ac87270026 0x2dec71d881e82f3 0x5e44128013007e) (w 0x28e437741799056 0xbe6264852315d6 0x5e20eac1d51c81 0x4c01f80cd05f2)))) (q (q (q (w 0x6c427e8d7c807f 0x3ec16d89f9068e 0x1ac4293900f0a36 0xa940098b7b0992) (w 0x2c4c4fc40cd85da 0xb6e269842e82f3 0x20b4176c2271039 0x209401f870b0e26)) (q (w 0xc3659e839c85f3 0x114454433793e6 0xfc38882f8808b 0x21847748852807f) (w 0x1b1c0e280a721ba 0x29e01f8013105a 0x1c3c7e78dd5116d 0xfc28d80fb014e))) (q (q (w 0x4c26486b10a4e 0x3c077842e814f 0x33bc1b8851b0226 0x4c35884c90a4e) (w 0x3c1c480a70daa 0x149c28d8cef0226 0x29e00984c90d62 0x1ac46ea8bff0e5d)) (q (w 0x22047698870838b 0x1c2431d81c5116a 0x132435886c703b2 0xbe6053803f0026) (w 0x22d44389041101d 0x76417c81c5068e 0x4c26487270d8e 0x7120ecc03f014e))))))) (q (q (q (q (q (q (w 0x22a442d88a50d8e 0x37545ff89d2838b 0x218c45b88bb110a 0x7140ec870f1026) (w 0x29c00984c90d62 0x1b5439341c5807e 0xf2427f41d9838a 0x200417cc9d300e2)) (q (w 0xdc6264886110aa 0x122c47483610fb1 0x203c4028e6b046e 0x207a11bc4011022) (w 0x49e01f8dd5024e 0x1ac409382f91101 0x49e01f80130992 0x3f44ed90b71875))) (q (q (w 0x6ec6ea807103ea 0x423409388b51106 0xdc41528401046e 0xfc35880130dda) (w 0x7140ec882506e6 0x281c0224127814e 0x49c1358b8501f6 0x29e00986b1014e)) (q (w 0x49e4308af510b9 0x21fc71681eb13a1 0x33431d882b15ea 0x10c416812713f2) (w 0x146c07d8ff50792 0xcb423f86b10992 0xfc2938b1f01de 0x33600980a716f6)))) (q (q (q (w 0x228c4538af51151 0x2c7c077832d019a 0xfc00985270086 0x1ac417c87fb014e) (w 0x207c01f80130992 0x20ac053801316f6 0xb2c1bf4043904a 0x34b431d8b67068e)) (q (w 0x200c363848b04fa 0x4c5098813100a 0x2d1c78540a7807e 0x29c40f80cd8916) (w 0x4c02184c90d62 0x2d8a053c8e1007e 0x1c3c439812782d6 0x284c45d88831022))) (q (q (w 0x10c053803f0026 0x2e1407d8044814f 0x10c50986b104d6 0xb2c5b140458026) (w 0x22a4405870f10da 0xfc02280a710fa 0x281c00980431426 0x1163c58c728087)) (q (w 0xfa021c8eb0085 0x281c02140a7824e 0x218401a88b48087 0x147c1e4839713b2) (w 0x1ac400985271fea 0x20b436387fb007e 0x2d8c01f40358086 0x20b201ac03502be))))) (q (q (q (q (w 0x21ca093c013025a 0xd409380a705f2 0xfc00984c90d62 0x2d8a01ac81f11d6) (w 0x33443980a780f2 0x284c26486b10ff6 0x336475803f0026 0xbd41788b4d06bd)) (q (w 0x220459b827d1d46 0xa7403c88830b4a 0x219c402870b1ac2 0xb4c50980cd110a) (w 0x4c26486ed006a 0xd64708043007e 0x20b2066c3771711 0xd4292851703fe))) (q (q (w 0xd600984c90d62 0x3f44de8b8b1d9d 0x2d8476b8bcd06b6 0x132426a86b11e16) (w 0x13dc05485af0026 0xbb401a4127807e 0x49a096c04306b2 0x10c096881b02be)) (q (w 0x16b416d4127903e 0x2645a98df10566 0x301c677851708ba 0x1324358852516f6) (w 0xbb41bb807c838b 0xfc27b812d0152 0x1b540e28127055e 0x20940218013006a)))) (q (q (q (w 0x10e29281a6806b 0x257a03ecfc90069 0x3bc196885d077a 0x2bac4008dcd001e) (w 0x49e36a85230992 0x3b1c0c381e90089 0x207426a854b1dca 0x100435884370792)) (q (w 0x1f409388e313f2 0xd4009859d01f6 0x3b7401a8715007e 0xd42ce80fb007e) (w 0x1c4423940458026 0x3a03ec82d04be 0x1fcc6e68171004a 0x1bc03e8d4f101e))) (q (q (w 0x167407d800d080a 0xe5c4de846108da 0x28e46e883c9143e 0x13bc2a98ce9084e) (w 0x10dc575804516a6 0x4c26485230d62 0x3440f803f006a 0x3b741ef8013006a)) (q (w 0x4c2ce80fb007e 0xd4006881f006a 0x149c3fd40258026 0x1b1c0ca40358026) (w 0x132440d882d0026 0x16142c184270026 0x2b7c0a2403f804a 0xd401f40459d0e)))))) (q (q (q (q (q (w 0x20941658e10806b 0x159c40e8125007f 0xd447580250b02 0x167c16a403591c2) (w 0x1bf449b406f8232 0x142c2868d4d0d52 0x353203ec7010e16 0x1f465e8b890e72)) (q (w 0x1bc0eb81d30336 0x1c2c2af870f0e02 0x109c2c080130992 0xff401285850b06) (w 0xfa01ac035105a 0x9438585810ace 0x1c3c2af892f103a 0x942c28583084e))) (q (q (w 0xd601a882d0026 0x942c082271049 0x11201fc035103a 0x149c0ac895d0122) (w 0xd65038034808b 0x13242938cc719d1 0xd403ec7fb00df 0x942c28583084e)) (q (w 0x57c63640358026 0x942b380351056 0x1604412803f0e26 0x159c6e44035804a) (w 0x1f450388eb004a 0x16142c184270026 0x209401a90e3004a 0xd640f80250b02)))) (q (q (q (w 0x2d4c22e823d183d 0xebc6748c1b09da 0xfe2928c0719fe 0x109c01a8cff0891) (w 0x4c01285850b06 0x1f401f803480fb 0x160400984c90d62 0x942c28583084e)) (q (w 0xd65f88c6c804b 0xfe4cd8d8b0dad 0x225203ec025105d 0x17d2093c877136e) (w 0x251c354852108de 0x1ad408c81d30b82 0x418c319412d87da 0x65622f81d30876))) (q (q (w 0x16e209dc1190275 0x25e4398419ba07a 0xfa0d3cc631372 0x15ac2b886bd18c6) (w 0x36bc00081a6807f 0x15c476b879f0ec2 0x20842c9807d0ad6 0x3e7c33e41a7903e)) (q (w 0xd543e486fa838b 0x2ec1cc8b0083af 0x3bcc33e82231afe 0x413a05dc35306aa) (w 0x17141f183990f36 0xfe830803f18c6 0x7161a386f30389 0x1d2c26f87b30e59))))) (q (q (q (q (w 0x31d415284a91c16 0x7ae7b48e1c83b3 0x12720ffc6991df1 0xc4417e88db01a6) (w 0x267401b834f0d8a 0x8d211bc2a51a46 0x8f664d83530c7a 0x3aa41ca81cb0665)) (q (w 0x21dc3fc835d052e 0x5940b188bf102a 0x944328a0702be 0x199c1d9425f82b2) (w 0x20ac1cc88271c0a 0x281c38c84df18c6 0x1ae43fd8177103a 0x163c40d856b0ae2))) (q (q (w 0x207c0d3825f02ca 0xda415b890e84d7 0x33c01084d901f2 0x1ae408c80910276) (w 0x248438c88108043 0x25743f182970042 0x122c2c8847702b2 0x97c135881b0b22)) (q (w 0xa5c01040cf834e 0x201443381630fd2 0x206c2c88477019e 0x59412f815904d6) (w 0x860d3815f034e 0xe52067c165034d 0x1fe41878347052e 0x49c0b188cb03b2)))) (q (q (q (w 0x3e60ac802509ee 0x137c25e83292231 0x418426c88cb0672 0x2cac416412790ce) (w 0x97e1cc84b28277 0x13dc05d803f0275 0x1bcc2b585710b1e 0x3e409381d9103e)) (q (w 0x13dc0d38021019e 0x69c01080f908a2 0x8641081a702be 0x179a01fc48b1f59) (w 0x1a3425e83170732 0x136439884df20c2 0x84417848b1f12 0x2ee40f882b004a))) (q (q (w 0x3b3432383cd14a9 0x1740de81f2819f 0x49e59281f481f3 0x19bc50389b71775) (w 0x249c0da81268277 0x1a341cc831700ba 0x136426f87311b5e 0x400202ec56b1f12)) (q (w 0xda418b86f504a2 0x3e2426c87310d1a 0x4ec4db906100ba 0x219a02ec0210176) (w 0x281c4db88850e32 0x419a02ec0bb00ba 0x3db41a78f0f0952 0x232c15f88bc8177)))))))) (q (q (q (q (q (q (w 0x49e7b8813b1f12 0x3e2426c825f09bd 0x13dc63a812720c2 0x49e010805d004a) (w 0x10ac38c86791105 0x15c43798bf100c2 0x42ec26f886703b2 0x334c74588cb08a2)) (q (w 0x221c1158f6d1f12 0x13dc02e82a5024e 0x1fea02ec021004a 0x91c3a440618232) (w 0x109c2d680de824f 0x10646728cff1952 0x13241f88fb901ea 0x3d622b85cc81bf))) (q (q (w 0x16ac2fb862b0611 0x69e12a81de8277 0x19f20dac1710d39 0x6ec45c422b84e6) (w 0x32f484980de848f 0x13242928b4b09da 0x5c1d642518d72 0x15f42bf911c84ab)) (q (w 0x3c6b9864c84bf 0xfac83185ed07da 0x1ae42d581d30a1e 0x9ce1d08f5684d7) (w 0x94a135c45704d5 0x92e1aa824b1a7a 0x94e18c832b0ee9 0xd3c69281011075)))) (q (q (q (w 0x3a60748632853b 0xe42077c0ef0659 0x30342a48d5b08c6 0x1ad4296811903b6) (w 0x80a0edcd3107ce 0xa841f981411f02 0xf842ff42a18c66 0x345a15fc52d0936)) (q (w 0x126c60c42db8a56 0xbc62fe84210686 0xbd60db83f503e9 0xbe62bf907b04bd) (w 0xbf6007811719c9 0xf6a184c31f18b1 0x78c10643298202 0x198430241e3840a))) (q (q (w 0x74c80285ed042a 0xcce2d584570d6e 0x3b7465081871e59 0x231437190008673) (w 0x23c0d743438ae6 0x3d62d580f4835f 0x115c2f6435b8c26 0x26121aec5ab03a6)) (q (w 0x19fc33e8e7f0c7e 0xbac40b830286e3 0xbae35b845f03a6 0x18ca083c1071ce1) (w 0xa4431c41118222 0x219a1bcc20d0b9a 0xe16439887116ea 0xe2659a826d1ffd))))) (q (q (q (q (w 0x2c0c08180ff2121 0x5c4048856081ff 0x431c02484268207 0x2ce05988008093) (w 0x5c6443803d1165 0x3ada1cec3551d49 0x8f41ce435b86b6 0xe764158235120e)) (q (w 0xe721d6c15f0d05 0x20bc15282c3044a 0x3be40bc439d904a 0xc640a7825302f3) (w 0x91471642538d7a 0x122c11a83610f92 0x1dd211ac3ad117a 0x185c185417982f2))) (q (q (w 0x2d6c29e8f1b1ffe 0xc5c0bc823903ae 0x8941298319844a 0x29847ad82c3147e) (w 0x229c4558253854a 0xd211ac39d046a 0x10d45f840359dae 0x54601a8151192a)) (q (w 0x92e15287c90495 0x1fea0a8c1512175 0x5e211ac8cb046a 0x87c122834913e6) (w 0x429c1c0898306fa 0xd262548ef8843f 0xd3c4ce893916b6 0x3f6c0bc436182d6)))) (q (q (q (w 0xc441b088bd13e6 0x5ac853821f063a 0x34f429e86d282f3 0x3be411c8b5b03ae) (w 0x12a434c82c10622 0xd3c80d899d053e 0xa940bc88a71156 0x92c25481fe82f3)) (q (w 0x122c1a78237133a 0x5e4408880b102a 0x44ec1114179846a 0x40e4245823d0c7a) (w 0x38b20ffc82b054a 0x20ba10fc7c913b6 0x13120f3c1e703fe 0x249c51f85a70d86))) (q (q (w 0x11ec242867b0c52 0x31a489d82230506 0x40e4399877d0eea 0x29ac31e8c9b054a) (w 0x886110908883ff 0x232c1108cd303fd 0x79c45388ab0c7a 0x5440c941e782f2)) (q (w 0x1d7c48382a50586 0x122c77988cb0eea 0x205431e821f1936 0x5e40f388111016) (w 0x101c01c810e82a3 0x234c7f7856f0256 0x1d3424582c10552 0x22da0bcc7752002)))))) (q (q (q (q (q (w 0x18442b788630c4a 0x5e670e817883cf 0x87e32185710de9 0x122c0bc89d72255) (w 0x8de35b835c846b 0x122c11a90ab0589 0x1de40af8034846b 0x19c00b8b00806b)) (q (w 0x16c01c8406847b 0x20c418b80348073 0xd86322848b046a 0x10c43ad8795209d) (w 0xdea1c0cb350326 0x8f41c08b270b6e 0x15ac2b8868f0586 0x79c01a8b6b2256))) (q (q (w 0x42c15d848b1062 0x244c895900083cf 0xd8408581e70d7a 0x79e24582351062) (w 0xb0c0bf8345025d 0x5440f3882a846b 0x8f6135833283cf 0xaee5fd85671095)) (q (w 0x79e417836d03cd 0x18f477983b102f1 0x42c01a41798916 0x18f41d88ef302f2) (w 0x20bc1b6882b0916 0x1fec412815103ce 0x122c78c8c6c806b 0x17602e882082a3)))) (q (q (q (w 0x273201ad0e30069 0x242c07e8101211a 0x3e241528beb1196 0x79e63a8b2e82f3) (w 0x4ac0bc803904e6 0xd4412403980e2 0x9b47718ff0806b 0xd601a87fa82f3)) (q (w 0x74139c0251315 0x208a01ac035105a 0x281c01a4333804a 0xd165c188b6806b) (w 0xd861e5847b1789 0x2e4c21c86230cb5 0x1e7c1b890970f1e 0x5620380150f46))) (q (q (w 0x32621b6c6b51689 0x20ba1b8c5231386 0xa7640e90a7053a 0x20a459783f30985) (w 0x4bc094805b00ce 0xdb41b8882d1c96 0x207214ecf4f053a 0xd416383719e9e)) (q (w 0x232a14ec035053a 0x21dc019c03304a6 0x22fa129c58d0e36 0x163485382530066) (w 0x94e38d80348067 0x1fdc34a82970469 0x8f456b908109b6 0x22dc431889303a6))))) (q (q (q (q (w 0xff4019881d04a6 0xce132829d006a 0xcc0ae83710069 0x75c3618d808067) (w 0x208a11ac2390496 0x3ff401a40338066 0x94e38d886a847b 0x26f407d83c91931)) (q (w 0x148c70183970256 0x2ea14ec6b500e2 0x8f205dcd2501fa 0x249a019c03321d2) (w 0x2dcc0f58b3b0712 0x137c1cc803908f6 0xcc41640399f12 0x42dc0134033940e))) (q (q (w 0x20b2013c2a5211a 0x444c4a641eb9ba2 0x96411c847b090a 0xffc2f1423d8762) (w 0x99418682231c56 0x420431e83172176 0x884097805b109a 0x18f42c6823d109a)) (q (w 0x3df489682c484cb 0xd2163c63d0442 0x37a132c03304ca 0x156c72588530d72) (w 0x13244168acd0e36 0x1f4c44940df8a46 0x387475282c486f7 0x129423d82228703)))) (q (w 0xe841cf83810216 0x7fc06f837b09be 0x18f42ea913b02ba 0x177a0ffc58d047a) (w 0x7fa0d5c5dd0356 0xcc01a8823058e 0x94c44f41ff84ca 0x4a7)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,16980287575),(3,12953264180),(5,127008962437172),(6,123709488275657),(9,2089172),(10,1393950399653648281124696345708320880870334517),(12,55313042283376089710125129),(14,17114726612),(15,314473646348316744244521140240),(16,7933054824773782511656),(17,103364361871412),(18,2089175),(19,309501634506926831464012259336),(22,69219341984059481622904965),(25,5152326296489731839145566294941721),(26,1080987066072375349),(28,172884047721931307873313037123674110763033),(30,132506520821961),(31,38387564200849227488174121),(32,70124560519167615516966952),(33,968391031363395636),(34,64987621806386135186079777),(35,13825794191),(36,626462949731893429312716677255),(38,77077544427636639535652904),(39,70126183936238790938525736),(40,84121834545192),(43,65289927318514506325500039),(44,824226905892225049),(46,968390481539768373),(47,572010483352526873),(48,118209782145048),(53,8449478081103512387636),(55,968391031631585332),(57,9408879915220948164648),(58,9076766458802043297844),(60,100609676443681),(61,80274080735272),(62,1761406),(63,9408870908021692596264),(65,110510113611816),(66,38083524748825525051768854),(67,14905433118057158860849),(68,2555893129225628389310410262913049),(69,84121834528808),(71,110510717607976),(72,84122371432488),(73,131951059804192),(74,110510650499112),(75,110511187370024),(76,8449577176790337634356),(77,7379346223155702169641),(81,15033565217),(82,6815169433920379027678899676250128),(83,6751837129488111837209),(84,8412152194057900466201),(85,4706083593995028985776418560475268),(86,539804728798110070748749037703),(87,1480759518735630159382039777918980),(88,7933059328929608966184),(89,7859132685512864088088),(90,8523364146484884848772),(93,38385793097221177853812740),(94,40878588658345834333469803795362250777),(95,70126220505415531740192793),(96,90169886793780),(97,125908377215129),(98,8389492789),(99,53332421566486),(100,72845750548569684563787816),(102,69218936232256553249595444),(103,572013784035090505),(104,70126220505428727356121113),(107,124801348304932),(108,508963389251969103),(109,4685936913316292403225),(110,572017632325853206),(111,4665511346845184420508608187777077),(112,69823915677937673894011027),(113,1753300),(114,968374535534575763),(115,84122639949876),(116,959350843269783592),(117,117107988783156),(118,84122639835188),(119,8449581681490282094725),(120,609138438975003871652071530521),(121,117107988668468),(122,1062976521021718568),(123,69827377766487),(124,463910896545333255),(127,34155733464294335283650564),(129,68010047306130069816221736),(131,119989097609474187471429636),(132,1013427577325887670),(133,69826370838587),(136,824242854582886440),(142,968374534258720808),(143,53331213099025),(145,62128917159961),(147,33854018585804027250221100),(150,8523364149785433153576),(152,9408708772935536533544),(153,90170222338100),(154,9335160505017161687092),(155,563012080190693401),(156,569517405213601089508321861672),(157,9335137995816191041589),(158,7933005263191407755399),(164,4686035998007196393489),(166,14832582811),(167,572024226576769071),(168,4990005140187978568627219251593241),(170,563012082607079492),(182,7933032307332046069895),(184,9372031474061093404744),(186,26391030841349),(187,16912474165),(188,4686022496002326732808),(189,572025879736918076),(193,1015895),(194,72846340961481333920702609),(197,8523364146486898270248),(198,463909248687333417),(202,8892371093251708624936),(203,95118829191208),(204,95118829854760),(205,4685959439013628117054),(206,90718635196456),(207,869295340913229876),(208,1040457422299242536),(209,9371972926721148035132),(210,125905692565556),(211,1035927981732978729),(212,125905155432500),(213,272377942098461814094416937000),(214,1026915284114505769),(215,571997214338024133840788168744),(218,8302007694811517296680),(220,831933489058313194882934046736),(223,571987392802971655),(226,477901680581208796550788677695),(229,100617059360808),(230,96218475716648),(231,127005338427432),(232,100616522227752),(233,127005875298344),(234,74357498236005668642414632),(235,572008833413980207),(236,3173222820734921252888),(237,76775312950215533928046745),(238,819750800901324841),(239,1035927981531652137),(240,391843406902665221),(241,70126183859674299409661992),(242,1416249785051858071799064684793700401908359192),(243,3173222816334726873092),(245,1013428127953748092),(246,1139537709519003701),(248,1044926384022028328),(252,16174817404),(253,508967235394977837),(254,1135039063399112893),(255,345766764714787760360877865956157946134553),(256,1049422835011190824),(257,792724804889280552),(258,1044931881714614312),(259,72846303851792363083071528),(260,33854018585813373099032620),(261,1044931881714384936),(262,1044931881580167208),(265,4648867771589467684908),(268,77077544360071099111907368),(271,572024230469443663),(272,62129789444141),(273,279807697290302658488111005712),(275,8389402689),(277,508967236401487889),(278,657598119068418121),(281,4685936913317500477465),(282,2576173062949201484474606135189551),(283,1071983720276615208),(284,4686031508153813434415),(285,132506520821832),(286,314474250848322727531101364271),(287,16174268480),(291,9371981886631671308327),(293,4685981945464275509295),(294,33549831559837081724575750),(295,10268180532),(296,626464158731540552632503566389),(297,1013427572224737344),(298,11953940565911115702309),(299,824256050333138984),(300,572025328839942191),(301,74357424376948135702872105),(302,76473634920157584555679894),(303,8449622218285445210325),(304,37480722248666069948809260),(305,8449577165794013528116),(307,572019281391788079),(309,76775645023141755612487720),(311,3578961118363446878225),(313,17114833109),(316,270246217769164845),(320,8412363884684957745217),(322,309518863434079988981044748329),(323,15301517385),(324,106114751782952),(325,97318524297256),(326,132503030849576),(327,5132058763326553974796694338666568),(328,106114751766568),(329,9076766462650870865972),(331,106114751537192),(332,132504104607784),(333,132503030603816),(334,626467483646488388125866663961),(335,69827377504309),(336,1557195079943776963564925630339763399852693563626738548776),(343,12282388532),(344,12550823988),(345,12013690932),(348,139102583701558),(349,40878122108415084103726418137956098056),(351,8892299031260832145448),(355,572019281995669549),(356,103366039732276),(357,123155503390753),(358,97867541938228),(359,846774597487591476),(360,103365100077108),(362,69521167687169557197676697),(365,1013428127551135879),(368,8523427204579470811176),(369,57733181580107307199561768),(370,104465886920854),(373,8892371075657509290024),(374,12885925985),(375,9408924972107942797352),(376,609139345632407532793595764934),(377,33539064520726),(378,572013780679335944),(380,8449622218285310992597),(381,238718269719232517),(382,609131789255712106652380577924),(383,954868682508107837),(385,74357498019799896817729576),(387,74356870965628623182307368),(388,572010483352526901),(389,3542202753600629358668),(390,14942191492716252307462),(396,778600532898815193555166843375588462545539960122514653188),(404,807162900397206027469699883031),(406,8449581681490282053765),(408,123157516820505),(409,2089046),(410,139100906020916),(411,1823997984950714393),(412,123617277133467563814363161),(413,132506789158952),(414,1139511322648936488),(415,38386088290167302222250009),(417,314474552268048816757071593516),(418,126458199507046),(420,2068959301668795535373010177687591),(421,1044961018638082133),(424,572025879065534511),(428,12952436760),(429,69823915430190760080146472),(430,9076870067985376010280),(431,4648863265240792809516),(432,4169356017261548478489),(433,747687701385641993),(434,125908376821832),(436,69825297276990),(437,4169401059304599380000),(438,135804115271734),(440,15100510272),(443,1031441424602669108),(444,41875550220003123967808216567165026344),(445,1013426472713093184),(449,1040449723704950919),(450,594280739471172763566899650624),(455,9076667382909312073768),(456,8523364150336397279385),(457,572025879736918069),(461,563005483926495240),(465,3800421132488084480022),(467,55531041890309),(470,572010483889397785),(472,572019281995890735),(479,572013784303329327),(491,572025879065714767),(492,65289927183382874245963879),(494,77077913371533558714646569),(498,21103766332862303684425424588553699372),(501,8560329705974398378119),(506,69825900978223),(516,8389607469),(517,4888650045273899197649841059971124),(518,65289927318514504312086568),(521,2576138397605417973879515526840364),(524,609136020532996767301737037958),(527,224306412503116),(529,574473397053909695616869638196),(542,7584096273),(543,1135012663509049397),(545,65289927034751441219412030),(547,76775645023141755612676297),(548,2064437),(550,132506789388328),(553,495452590437032015),(554,9076816018191838306356),(555,128108608659496),(557,128108474212392),(558,968384434159108228),(559,132506789404712),(562,628946084029577262529404018834),(563,128108608430120),(564,69521204589664903401627795),(580,1080992019110232105),(583,628946084029577262529404018841),(586,16174817406),(587,33853465129440271045066768),(588,9076829514694921470004),(591,4686035973815725793288),(592,123709689569425),(593,123709689569481),(595,8449577176787116400692),(596,34088551882759),(597,72846340961486832418758792),(600,4990042282926429514364092131991689),(603,122106193546840333605068832),(605,712789),(611,15052948535398095282194),(613,8560320664684242575420),(615,33551454891329966674599942),(626,15905841277),(627,76473450461726246140805320),(628,17114603632),(632,135800693096500),(633,10133643272),(636,55529901105197),(637,4058747614811174461495),(640,8560320698773867495464),(641,7932924201697455186054),(642,4685968447310448222249),(643,64986515060298955814387752),(644,8892375584755567099944),(647,8560329705973257527336),(648,534855081420025466296696496169),(649,1031422181471461428),(652,999917878962077846),(655,968391031027605556),(666,70125630542932577147363368),(674,959370087005102132),(675,8892362092100639424552),(676,628947897159993720095716720790),(679,9076662876008936013876),(682,139103322218702),(684,10134233113),(686,811093),(688,7969952807179208827016),(690,33853944789819433645621292),(701,9335137994716479037604),(709,30528070413127668145135641),(716,2555893128923655251886275522117657),(720,609139345632466079588280598568),(724,216060880781411),(729,4501496501875354517541),(733,2292162378722356362563332591394822),(735,846760851511083048),(736,968374537145335961),(737,4362510361),(740,222656808927236),(744,4686036006804967317569),(745,12886392885),(748,563012082606809141),(756,35738289045529),(759,65289853472966674903105576),(761,574473094970082794893888102536),(765,132503634845736),(771,15101075582),(772,8301994206005082398760),(774,105561640116277),(775,684615318920396824),(776,1139494275454263349),(783,4362559541),(786,8523219990610918957096),(787,8523538485),(788,37480722248663321169739820),(790,1031427681042202664),(791,17531453764976303055044633),(793,84122438541352),(794,8389304385),(805,563003285440143392),(808,117661972496408),(810,69521204589664903871520921),(812,4685968437415044980791),(817,1148524020133732499),(818,16783207357379011348564428296804253702),(819,74357461333504272507281448),(822,8892235973168259457064),(834,46196027622608640038666204618059489286),(835,216195324518277127),(844,508942496181952557),(850,14905261975772955222054),(854,8449577165794013380660),(863,4612240023311276949550),(869,623994323872435739229776412712),(875,33853944789827131569438764),(877,563017027993190445),(880,572025877320769606),(884,20771662165439751099645084773223088172),(895,851271047671849061),(897,572025876515315760),(898,1044961021926613044),(899,1135032458006765621),(911,4665503919507254170815735641989161),(913,69823399006939383589814312),(916,213856219611140),(917,6510329881),(918,216055242866692),(920,5704745013),(923,3318039),(925,1031430430359216180),(927,255041945181172799619350069264),(928,3350793),(930,3318029),(932,33854018585804027250196524),(935,747672308222853157),(937,3350807),(939,8389353532),(940,67707815756634327472046120),(942,3219749),(943,3252517),(945,3350821),(946,125905154768936),(949,3285287),(951,7969952790685863157800),(952,216057927548972),(953,213861052039244),(954,217707194990636),(955,216060075294796),(956,222105241501740),(957,224854020571180),(960,123153624596567),(963,70126183859667699789512744),(964,1148518521837371432),(966,2761029),(968,3318085),(972,8560320664684242575425),(973,3318087),(975,222657145061452),(976,14757823148216879308818),(977,217709342736460),(978,224307217989731),(979,1031424929914322984),(980,255041643134230372695291396100),(981,8560320698771720609877),(982,1040457421293019176),(983,3318097),(985,37936842579973),(986,3318111),(987,968384433085481113),(989,74357239914028594649202823),(990,609136623999638260204197675048),(991,59380406329385),(993,74356907868122318575288452),(994,4612194980715181809705),(996,61026586763311),(998,8892371098750474723463),(1000,9076883578784056729640),(1003,626470506440724837014913581108),(1004,2213848004917117394950),(1005,8892393618947298459688),(1008,8892371100951109099721),(1009,12885696545),(1011,13429734148748914237484),(1013,72846230253995293899169938),(1016,2089320948200522316165638569402393),(1022,454910296508080181),(1023,56630687965263),(1036,1031430429486719028),(1049,9076662876009137332276),(1051,74355690216353873346920480),(1052,6752301054681798467624),(1054,1753173),(1059,8523427196324475748404),(1063,16979255380),(1064,17593863954439),(1110,5608247083309310836769),(1122,69827377741886),(1123,74357461126256217551077401),(1125,4026982453),(1127,8892375574859828232232),(1128,463922444504735766),(1130,21103522817663573781386730943262277636),(1132,47832447057945),(1133,572024230469492798),(1134,79169199546393),(1135,572017630178107414),(1138,1044961018638082147),(1139,8523849788),(1142,4362510386),(1143,7969961814378463568007),(1144,16979460160),(1149,977365238222078024),(1150,7969682573058013659200),(1151,64987179143083960426365063),(1154,1040457422434017446),(1155,4169401049958079438853),(1156,69827377872990),(1157,3691421732),(1161,69827377872958),(1162,8449622213886123122823),(1163,572025878461554743),(1164,1787959292192882713),(1165,135802303709236),(1167,138542827626549),(1170,2072663),(1171,3320765255823988736044),(1174,117110606028852),(1175,990910129816936500),(1178,8560262140434176327816),(1179,594283158466672309414565298359),(1184,83569393967159),(1186,69825498669118),(1191,9076811512392852299977),(1193,106115557081140),(1195,118207768879236),(1196,968374536339898420),(1197,100615582834820),(1198,9664471073),(1199,55529364168745),(1200,68727060865084),(1201,2535541388028047405901083754987552),(1203,7969898769480768733329),(1204,571992890495352870),(1206,572019281995743270),(1207,2555863417153749640113457493278761),(1209,55531041890345),(1210,572008834085085222),(1211,38387195238940657437827113),(1215,76171182117838041390874820),(1216,139100905914420),(1219,563012082606768164),(1221,16980295893),(1223,34088551882790),(1224,463926291520200745),(1225,59380406591556),(1227,1416249785051858071799064795492179242675150872),(1229,8523849836),(1230,571992890495377446),(1234,62128917127200),(1236,4685909891719534927897),(1237,563017031214399533),(1239,4686036006802416959543),(1241,55531042127945),(1242,218254266122244),(1243,5704785973),(1244,5704687652),(1245,3579060193706555678737),(1246,328801260268757017),(1248,38085258954455229361668140),(1249,10133700633),(1250,68727664648261),(1251,8892362091551219982469),(1252,103366375276596),(1257,4169401049959085973529),(1260,508960089106333764),(1262,8389492821),(1263,68727060865092),(1264,139103255052384),(1268,18438148129687273660932100),(1269,139103656788055),(1271,70126220757660545743331415),(1272,14966071328),(1275,1130522268155822230),(1276,30240126844950),(1277,77078282337941882249027756),(1279,391851654649405462),(1280,69827377897573),(1282,9076770979996205498463),(1283,1024053),(1284,74355690090206354200764448),(1285,56631425687559),(1288,314474553079719074496963362862),(1289,999917329071923353),(1291,1026890542418370613),(1296,68723839205401),(1297,567522276753776686),(1298,35737685065760),(1299,328789163828887577),(1301,495452589698629654),(1302,954846694020915332),(1304,139650863194285),(1309,1040455223679312073),(1310,972895730301067411),(1311,55528894382085),(1312,60480052568102),(1314,1107994922022486151),(1316,1144046262788087982),(1317,38387490413869084560539692),(1319,138551351550127),(1320,9076667379610442629286),(1321,972869339471618183),(1323,572019281593229374),(1324,8523849781),(1326,4990062091780815136696132941717512),(1330,972865490711134341),(1331,55531847458841),(1332,609136625549358370994986082329),(1333,8389058613),(1335,1148524020133937318),(1336,9076811516241478590614),(1339,463918595878494230),(1340,9076843046387410083975),(1341,7969952822025031721012),(1342,572025879736934494),(1343,124807187562548),(1344,124805576818740),(1349,7969961829224622252167),(1350,8892371100950437871782),(1351,1148550411634647175),(1352,4612194980715517452305),(1353,117661972824128),(1356,495452589698654246),(1358,84023517546405530666336262),(1361,1107986125392363572),(1368,572019282331623472),(1370,8523849793),(1373,1139540462862303355),(1374,1148524020133707828),(1381,8855337958878606925848),(1385,1135033556780195901),(1390,1148518522240204950),(1392,117108257235078),(1395,6510329873),(1396,824242854582960260),(1400,508929300297359377),(1402,563012082606710825),(1405,103366039478324),(1406,68726725320740),(1408,508960089106317320),(1409,62128917159968),(1415,69825498669088),(1419,4685981958111746252841),(1420,6107603012),(1421,1837530776884428881),(1423,8523395679932774555780),(1424,34155475169369098644021280),(1426,69827176046639),(1427,508967237811183693),(1428,117661972742198),(1429,16980123760),(1431,3173083187703512612868),(1434,37480722248671019093557292),(1435,508942496047636512),(1438,30238717452307),(1439,1837530776884404256),(1440,47832917008403),(1441,34088551653395),(1444,38083524775852071021019158),(1446,35737148137504),(1447,122604070322238),(1449,117107988676660),(1450,55531042119757),(1451,8485894127209840713753),(1453,69822679752751),(1454,1024059),(1455,3800421132488487018521),(1456,328785314934104086),(1457,40134926139417),(1458,4685936903971114770473),(1462,454917444138770437),(1463,33853243727977340482420752),(1464,22542136057873),(1467,4685972942113311342617),(1468,33852284393686771224117264),(1469,1040453574143418569),(1470,981902929958609095),(1476,118209782145156),(1477,22542136057861),(1478,1139540462862303419),(1479,572013783632502857),(1480,69827377619015),(1487,68726255394893),(1488,1842040971433844782),(1489,59380540940324),(1493,1139516820878950452),(1494,11953868506667541897220),(1497,1139516820879081524),(1498,787368252881775604444546121774),(1499,69825297080375),(1502,1071983720276877513),(1506,360328107062009881),(1507,572024229395554336),(1508,563009333827764284),(1513,1040449725718405270),(1518,74357129229057801099329671),(1520,972895723387936791),(1522,70126220946838673564442760),(1524,68916741670855888258367620),(1525,55529028624425),(1526,65289927318511755197464628),(1528,1824027674583752780),(1529,1783495277937418316),(1530,70126220825214540153864254),(1531,563012082606932016),(1532,631424986976031819071848169606),(1536,4706091023448653364388929567383605),(1538,486444291670548557),(1539,968391031362986036),(1540,8389492827),(1541,562985690569449504),(1542,8523395679382079217814),(1543,574473094970082794893887996036),(1545,72846340893919642727358599),(1546,4868352776762445137906007257776264),(1547,72846304000439192561197189),(1548,574473094970082798742581878982),(1549,972894630654926900),(1550,463901001410486308),(1552,549710667369639997507639894057),(1554,8523395679932774531204),(1555,1144046262788169902),(1562,1139543212379906212),(1564,463924641380319239),(1565,2089231806845254059076751080964100),(1566,56631426162767),(1572,631423777164660361275428536358),(1573,562985691106353184),(1576,69521167687169556727668870),(1577,6510329921),(1578,53331683188761),(1579,100616454529047),(1580,572010483352567863),(1584,56629546967087),(1585,6778691657),(1588,495452588758982663),(1589,8191327264458147291289),(1590,508960090515644448),(1591,7969961822626344386713),(1593,97926681115942210632744964),(1594,696339),(1599,463918595744276548),(1601,37783101318056913930887174),(1603,30226134187202777844858884),(1607,8389304380),(1608,12684615805),(1609,8892375604550803234868),(1610,62128917299273),(1611,1085497268072390820),(1612,9076770979996407218326),(1613,69826370822199),(1615,572019281391935567),(1622,1031448024424554697),(1625,8523368657785120546951),(1627,6376087637),(1631,6510215193),(1633,6509764630),(1634,53330676228118),(1635,117108257234996),(1636,1013430326977044532),(1640,8781695141208057897161),(1641,4362526773),(1647,574468863618817452035002777672),(1648,8707908163812835532964),(1649,9335178527112722751676),(1650,9076770979996205965462),(1653,436884902143926289),(1654,8449622214436684669076),(1655,9076798002144061571207),(1657,8191327264457945718919),(1658,68723839262773),(1659,9335137996365948010660),(1661,4686035998007800373303),(1662,4685981937217938071569),(1663,1139528917520589001),(1667,35738289143833),(1670,572025879736934462),(1671,1031444175731146949),(1673,968358592548855860),(1676,4685981958109330333737),(1677,571992890830938160),(1681,571992890495352854),(1684,1135039063399170237),(1685,9076798003793396162695),(1686,508967236401635369),(1688,1040449724912705683),(1690,53330676531260),(1691,67405584369311056089612424),(1696,9076784491345178968159),(1700,968384431541919879),(1701,12684599381),(1704,91816133935174),(1706,21442154643463),(1708,959364588171894836),(1710,7969961814377993674887),(1711,139653010940109),(1714,463893304023654407),(1720,84122639843380),(1722,626466878298031200566765748248),(1725,1148550411634647238),(1727,38386715538020300621275180),(1731,901253294632539205489865859109),(1735,8302034750497363517593),(1741,959370085729984564),(1742,4362280982),(1745,9076694401206528942132),(1746,9335065929424986906676),(1747,116009483796532),(1753,70126147164364328548991125),(1756,14295203927),(1757,1677860872),(1758,70126220505421030774784055),(1760,8449599694789079015572),(1761,76171182117838041390915780),(1767,67103352950408151892246566),(1768,1139534415213011092),(1770,463901001746030614),(1772,463918595274121235),(1774,436900846203641888),(1775,495452590436966473),(1776,508960090314432585),(1777,47832447000584),(1778,21103786568223535939442643953273323524),(1779,123315045791168742289932332),(1780,67625804152854),(1781,116558232870965),(1782,4649011904371877331020),(1786,563017029335531597),(1793,1139534415213011140),(1795,139652338819167),(1803,4686036006805437079607),(1804,314470926228392185669124931588),(1806,4027015221),(1807,1080990362929848399),(1808,30829305680793252013326340),(1809,1144037465621504206),(1810,5152341173534926836468239774138518),(1812,21762140573662811898560516),(1815,1819489987276906528),(1816,436896997912944708),(1818,495452587550908438),(1820,55528894382121),(1821,62128917127193),(1823,572025879736991852),(1826,463909248888594464),(1827,1031424930250530868),(1829,1139534415213011077),(1832,990909029500002437),(1833,1022421581635739802),(1835,4649011904371877355596),(1836,963883583378350217),(1839,563017030140936269),(1840,9076870068535266394247),(1841,391853303446970393),(1842,2069028632356399463574783756935207),(1843,572025879736737840),(1848,2287643987311497232388),(1849,2576175538829759720132764454305838),(1857,3800421132487614603289),(1860,7969961814378463568008),(1861,53332018651161),(1863,572008833883758630),(1864,391851654649405465),(1868,4685936913316963606569),(1869,55531914371117),(1872,222105711386670),(1873,436884902143983641),(1875,74357129228998971589320742),(1876,968378385771577497),(1877,135802303840308),(1879,328789163828871193),(1883,69827377856572),(1884,4686036006804967137335),(1885,162179173105668),(1886,1148524020133584948),(1887,131947905490976),(1888,34156176249234388490338350),(1890,17531453733450004876681220),(1892,172880058922299996417120099891054009958404),(1894,572024229798355023),(1896,1085494519158989007),(1899,53331481927712),(1900,69826370871355),(1901,70126147164364874680680500),(1904,360328106927792153),(1907,508942496182009897),(1910,1085494519158644788),(1913,62129789599789),(1914,14905541230836763295776),(1916,30829748429675369062522886),(1917,68727664943181),(1918,52232104517700),(1919,314466089750377500406322790441),(1920,572019281995808830),(1921,67627347927078),(1922,563012081197359145),(1924,3800358072196287201305),(1928,5704851461),(1929,7969898772232433369169),(1931,47831507476487),(1933,62128782958640),(1934,4612235519709502054408),(1936,37936372719621),(1940,572025877991931983),(1943,16979329088),(1944,88859811120683203371794438),(1945,30239321432071),(1946,68726724984891),(1948,12953026656),(1949,62128917241935),(1950,70126220870269782511984775),(1952,55529699713065),(1955,8389533741),(1959,15101075580),(1964,9076667379610442629270),(1967,62129655373895),(1968,9076811514592278274198),(1971,4685936895723972141081),(1974,571987392802971689),(1975,9335137994714801275044),(1976,30240126869509),(1977,68724644683836),(1979,8389492787),(1981,139104394936384),(1982,3557171245),(1983,1144053406526062688),(1984,98417364869254),(1988,3557138473),(1990,495452588557656105),(1991,16980385904),(1992,1139510768799842358),(1993,1139542662220480576),(1994,1085497268072390852),(1995,508966136890007593),(1996,53330676531248),(1998,106113677393944),(2000,1819489987813892140),(2001,69827377356839),(2002,138553499295951),(2003,237713202851774116047855476780),(2004,68726724984883),(2009,65289669010055928600780935),(2010,21104030036376312445122396702735024172),(2015,8523364153085175996551),(2021,562985691710447648),(2026,534855084150562462456311185433),(2030,27203708975713965023019052),(2033,1013416029232005144),(2034,67706967008232606685118516),(2040,572024230469156911),(2041,12214345781),(2043,572019281996005446),(2044,77077913371533560258347208),(2047,572019282331172911),(2048,2361467000100808409132),(2050,628947897750361596845895303334),(2051,9372053975568166846516),(2053,8523395679382884892825),(2055,8523368657784918974599),(2056,572024230267854903),(2057,959367336950964276),(2058,74659729681894429093560372),(2060,62129655373872),(2063,572019282331312175),(2065,508967236468842544),(2068,1112516666678870180),(2069,9076694401208206639236),(2076,572013781216280623),(2077,255033179546553311831286497284),(2083,27204041026120537021349913),(2085,53329065615377),(2086,571992889958408224),(2087,98531217821736868141146180),(2089,270245117787709446),(2092,8560320698774203703348),(2094,8560329707621518287023),(2097,118209782268051),(2100,2515298598248603998723620597235756),(2103,14942245545809868374022),(2104,38387564164811084083363872),(2106,8523395679932775022742),(2107,1040457422299799716),(2110,16911884341),(2113,40136536694801),(2117,1144046262788145343),(2118,29140413915141),(2122,10134659209),(2123,30226466282644251840389124),(2125,124807321936022),(2126,9408911456361728368806),(2127,69825095983126),(2128,12819341489),(2130,3557064723),(2131,247727118711201797),(2132,139104327958615),(2134,139104395182176),(2135,88859811120687052333850660),(2136,139103053717710),(2139,8389091381),(2140,1728597),(2143,62128917127233),(2146,1040437629076996246),(2149,53332152868889),(2151,125348016988201),(2154,3800452665382795665449),(2155,139101174472756),(2161,53331213230105),(2166,1035911484024823841),(2171,139652204838999),(2172,139652339761278),(2174,104465886683271),(2176,4685981958111276490793),(2179,14905478154053365456928),(2180,15101075568),(2181,59927410679853),(2183,69827377405997),(2184,963875881762865213),(2186,14646994047940528488452),(2187,345767763420896643920313983711795510304774),(2191,46732801024005),(2193,40133852315653),(2196,76473450461726245939486926),(2202,38388006891177951707627582),(2203,572025877454987272),(2206,38385424153325907137044505),(2207,574473397201542205999301558324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7fe50381ff105d 0x6f61ea81bd0bc5 0x37c2c5803906f5 0x1754129858d1f12) (w 0x12146c340399ece 0xe413e8d2d1562 0x1cdc3e5810f214a 0x1f6408587790ef6)) (q (w 0x3d9c038812b058e 0x163411e863d037a 0x7fc0198035105e 0x20b2019c333140e) (w 0x1445f40358c22 0x20ba01cc4f721f2 0x7206fc0330c4e 0xce01980df1b72))) (q (q (w 0xca06fcfa90581 0x1a344d94033940e 0xce019882a837b 0x244a013cf6d004d) (w 0x7fe80088c50412 0x292c4938c611225 0xf5c5c786e1221e 0x1fea11ed0b707a2)) (q (w 0xc4446540338066 0x1a6425482351df2 0x8d61528969069e 0x1ae47258b8904b9) (w 0x1a4c11c81aa84bb 0x20920d5c63d0d1e 0x123415d4265875a 0x84444416982d2)))) (q (q (q (w 0x99440d42bb9116 0xe0638b882c84cb 0xa6c10243898066 0x420c4b487f70362) (w 0x242c0bf871710ea 0x20a47a7845f054a 0x218a1cec2650066 0x9942c6839d1f22)) (q (w 0x208a1cec0330cde 0x9443243af80fa 0xe741d743b390b2 0xfac3548382873b) (w 0xa6428482050a06 0x20741c1c1d308be 0x5fc10387de877b 0x16c0338b2f214a))) (q (q (w 0x47c097812900a6 0xef4412816b05a6 0x47e1ce80331052 0x208a103c0211049) (w 0x228208fc389023e 0x9444d43898e16 0x9444f439d9172 0x74c4f743cb917e)) (q (w 0x47e01a811e879f 0x26f40d883c91519 0x3e540bf839703e6 0xf5e038862b186a) (w 0x438c4518beb10b5 0x3e242c543df823e 0xf7c16990e31146 0x20a408f803307ae))))) (q (q (q (q (w 0x20b401987171046 0xef4411411f806a 0xcc132829f1052 0x127c0134265823e) (w 0x99408f881b00e2 0x2c947d181f4804f 0x42dc0ff41f58d7a 0x7d424f829f03ff)) (q (w 0x19bc08f82d300e2 0x9e13280270066 0x99640d8a6b023d 0xcc1dec71d1039) (w 0x9e08f829f004e 0x1c40fa849f03fd 0x20a42b7862483eb 0xef41328027104a))) (q (q (w 0x398c0fa41ff8066 0x19bc013811f03fe 0x21aa013c5c30066 0x228208fc877004a) (w 0x5a20fac7130706 0x94455406d80da 0x9c11f4169912e 0x1c4441740278066)) (q (w 0x9e2e1802683ff 0x296440e81f90065 0x218a0fcc5c3075e 0x213c416423f8572) (w 0x8f625d823d04cb 0x1ca43c8805b18e5 0x93202dc75b0ec2 0x377c2f08a77006e)))) (q (q (q (w 0x64c16186930d2a 0x89481d403787a2 0x41448588cb2246 0x178215cd0b71bb2) (w 0xcac3498ddf049a 0x101400b82c50586 0x42dc1e8800100ce 0xcac88580de80cf)) (q (w 0x1664033805b006e 0x12ec1e890b70572 0x12ec33782651bb2 0x9c01981f9047a) (w 0x6047be8eae806f 0x15bc6dd849680b7 0x1fc4038866f171e 0x2f143ff8b5f0856))) (q (q (w 0x36e41bd406787a2 0xce43e540df8f02 0x19bc06f8c090fce 0x37b42e1805b0976) (w 0x2d8c02d858f0b16 0x2d7c21587f11d06 0x19c1e88bc50ffe 0xcc013803703f2)) (q (w 0x2fc46ee879e804f 0x1fea019ced7161e 0x8944854027804e 0x59401940379196) (w 0xc7413c8d1a80b7 0x46c15b8f5880cf 0x3dcc20140df8d72 0x3b4489441f98906)))))) (q (q (q (q (q (w 0x21645de885c844b 0x1caa11ec85510be 0x209a126c77917e2 0x99611e86b706ba) (w 0x3872126c1230499 0x9361268279862e 0x29631480a50cfd 0x1a5c37890230445)) (q (w 0x263c052841d098e 0x1ecc14184df1df2 0x64c0ad80030002 0x1ec4152890b1232) (w 0x1dc43bf877b0f4a 0x22c2052c7750ebe 0x2ed215bc8a30e36 0xa0c24089270d86))) (q (q (w 0x1dfc31486790cf6 0x1bea15cc7710f0a 0x229218ec3570aee 0xadc11b88b70e36) (w 0x107418e423d847a 0x8f431d82b90836 0x1dc43e08785014a 0x1e82052c24d0ef6)) (q (w 0x1ed434b8577097a 0x1d9c3b6876b0b52 0x2d0c4c784a9038e 0x2edc1a98c9b08b2) (w 0xb020e3c6c5054e 0x71c11e863b0216 0x29612680a5054e 0x15c433d84871669)))) (q (q (q (w 0x75c5ad824b0d86 0x209a085c645029e 0x994524881b0f5a 0x1bb4337810b1052) (w 0xc2a085c0a50482 0x92c33d8f1b085a 0xbea0e3c64516b6 0x64c0018001021e)) (q (w 0x1ee43e0875d0ea6 0x19ac22582c30aee 0x1b0c37d81c7047a 0x42c11c82590d1e) (w 0x19bc05282410c8a 0x27a446540a58dda 0x42e1528cc3147e 0x43e4c784a91c41))) (q (q (w 0xc640808d5513f1 0xa9451f890b1196 0x1a4c2dd8a9c8327 0x451f818f074e) (w 0x34c4da40018006 0x154001c12902a6 0x19fc1418dbb02b6 0x15dc0cd84330856)) (q (w 0x1dec3e089271d82 0x9e43ba87710efe 0x63e428812881a7 0x16f20cdc5b30585) (w 0x55c0cd8693057a 0x124c141809f0cfe 0xaa40cd867e813f 0x54c4da80b70172))))) (q (q (q (q (w 0x27c6dd815b00aa 0x32dc29d853f0752 0x34c20e86c30df2 0x1ec43c987750002) (w 0x1de439b87450ef6 0x400413c87710efe 0x27e321800184f2 0x27a05cc253112d)) (q (w 0x93401380a50326 0x15405b8002813f 0x28fc1418dbb02b6 0x1bdc37d868f1e36) (w 0x1dc43ba877f2002 0x222a000c00104f2 0x27c000400386f6 0x9c052824d0326))) (q (q (w 0x28fc88a8bf280ab 0xa940eb8355037e 0x2de248822a813f 0x1a3c3a08a3f00ed) (w 0x1de52b8ff1083e 0x2c6c3a087530d09 0x63c03b82450cfa 0x57c6618b0f025e)) (q (w 0x1914593809f016e 0x20a45bd881e80ef 0x19e42db84db0006 0x27e2b380b9089e) (w 0x34e30b8c050cf1 0x294161809f0615 0x1a3436186fb01a6 0x8e412c868f0d16)))) (q (q (q (w 0x29402a864500ee 0x11642c94055804e 0x27e0af82791382 0x19ec3bf84910505) (w 0x9e431487710cf2 0x241445940a58246 0x1c3c0e988a1110e 0x27e04f80a481a7)) (q (w 0x22844439063035d 0xeca052c70f03a6 0x27c2d780a50216 0x3dfa04fc3cb073a) (w 0x48e1e580b9004a 0x55e09790a71c51 0x2d2408080fd02be 0xa943e488cb016e))) (q (q (w 0xe7406980b78766 0x34e091809f0796 0x34c2d780a5016d 0x48c04f83cb073a) (w 0x15640e802700aa 0x27e1a783491339 0x18ba052c4a317c9 0xd244c740b78c3e)) (q (w 0x187c46580b706ea 0x1562e18054816f 0x22041a2800d111d 0x3f6006881e81a7) (w 0x63c8538b3d11a9 0xa940af810b04f2 0x2740a941019216 0x55c3aa8bf3028e))))))) (q (q (q (q (q (q (w 0x1b0c5a1815f1232 0x53c0eb8355037e 0x27601381010422 0x2f4c433838310a9) (w 0x42e595886a8203 0x27408585590201 0x15441480271056 0x321a04ec82d1042)) (q (w 0x26e42cb8c75002e 0x57c53384df031e 0x21d41c188628203 0x27474588f1113e) (w 0x27602a882b1052 0x21f2085c7171049 0x20b20a3c8670e36 0x154415809d0216))) (q (q (w 0x270c5e9409d875e 0x54e88f81e68217 0x55e0978129031e 0x208c40f810b1042) (w 0x42e0b5805f1052 0x14c04a88dd025d 0x119c51d84a317ca 0x64e441889d114e)) (q (w 0xa6c3fb87170fdd 0x59c485817f040a 0xc4404f8b5b06fe 0xd3c4ce82c10362) (w 0x344124167854a 0x12ac51e808e8337 0x117c40d88250a52 0x208c0c9881f07ce)))) (q (q (q (w 0x20a40c9845f02ce 0x27402a80270216 0x227401288bc8217 0xd341378e2882cf) (w 0x4bc05b818f167a 0xeca05bc16b214e 0xe7435a80b7118e 0xf2c0b390ad0712)) (q (w 0x154013809d0216 0x220c006889080ab 0x2de5958868813b 0x330c097803102a5) (w 0x159c5fa403182be 0xd3c4ce8c010362 0xd601a80548217 0xd202ac027103d))) (q (q (w 0x294440e4153806e 0x206c0e9850f0d52 0xf9c23386b5043a 0xd402a85c31052) (w 0x7b4411403582a6 0x20b401a8153868a 0x4bc0af88a4806b 0x44f443881e90e36)) (q (w 0xe7448581870176 0x423405d418789ee 0x15640cd40bb854a 0x3b24661419397a6) (w 0x2fac152908d04f2 0x44f20d7c90b1e66 0x228a0dfc9050362 0x2fac0df886f0e36))))) (q (q (q (q (w 0xd40c381af1216 0xebc01a80bb00aa 0x2cd205dc03709ee 0x2cbc23e82a91c72) (w 0x9b43228fff0cfa 0x2c0c0c78b0f1716 0x61e661815f049a 0x3cbc27b8031016e)) (q (w 0x15401a85c30326 0xc603e80bb1052 0x42bc34380651d75 0x604107827703ee) (w 0x63e595886e80cb 0x4ec16282290f7e 0x64c032882b016e 0x1542e18181214a))) (q (q (w 0xc405d80351052 0xc64168153105a 0x330c0af8b8b01fd 0x1dc8348ffe806b) (w 0xb1c12683b107ea 0xc40af8b03161e 0x42c202ac8f1004e 0x330c12880fb19ca)) (q (w 0xecc35c85250992 0x249402a83ae80cb 0x147b383ae80ab 0x2ee7c4818680ef) (w 0x14018805500ee 0x4ee595886681ff 0x38e41fa82a716f1 0x257c3328e9b2096)))) (q (q (q (w 0x35948528ba30862 0x63c0c489910b4e 0x3fc415813b007a 0x9c018805509aa) (w 0x3fc032888681ff 0x1541398077000a 0x1441180270062 0x3d9c080889480cb)) (q (w 0x13dc05d40778026 0xc402a806500ee 0x40405b40ff804e 0x2de013806501fe) (w 0x1de01a80770175 0x2de27b80b7075d 0x2a4c87c80771655 0x1540328013016e))) (q (q (w 0x1562e18031004e 0x19643d84bb10f1 0x51a03bc01321f1 0x31d461d40b78336) (w 0x9e415284df0f66 0xc15280372072 0x5c4dc40bb816e 0xae4215822281ff)) (q (w 0x2cd2080c63d058e 0x1a2c3618c3d0856 0xfd411c83b11ffe 0x3ffa080c2c70202) (w 0x290400085b70486 0xb1c0d582c30202 0x137c0ad88f10c7a 0x9e405d84f702ae)))))) (q (q (q (q (q (w 0xdea000c0b70006 0x278405c84bb000a 0xeaa000c0010173 0x40043c884130836) (w 0x3c0c11c40bb8ef2 0x3fc31e80bb036e 0x3d9c27b84df11e2 0x2dc00182791f12)) (q (w 0xc4b980010172 0x600080b9016e 0x4001c123023d 0x114a000c0b909ee) (w 0x404420986fb0d16 0x170c00040b7869e 0x6018802700aa 0x21e442a825d10fd))) (q (q (w 0x22ac0068894804f 0xeba018c025110e 0x441640558976 0x21ec01288868003) (w 0x650380008173 0x338205dc0131129 0x1c5444340ff88b6 0x442440e410190ce)) (q (w 0x4c4174123904a 0x15d464f8f2882a7 0x600087fa82af 0x253a0c0c4bb0c1d) (w 0x1ad4223846509a2 0x2f847c641878a52 0xfda0c7d1011baa 0xbac4ad8115138e)))) (q (q (q (w 0x199c2358825113a 0x435b82370f5a 0x64e38e860c822b 0x1c5c43a8cd310c5) (w 0x18ec64d419b8e3a 0x12a40d891170bda 0x6ae1a78067133a 0x218445d871b10e6)) (q (w 0x942d5819b02ce 0x25c255419b8d6a 0x2b840f541af88be 0x429584c9201e) (w 0x21743fe8856836f 0x40ca81af10aa 0x1f414f81b719a6 0x119c0524195877a))) (q (q (w 0x1c8c74440a5812e 0x65441541af91de 0x65641288291046 0x5ee190817b104d) (w 0x170463782a105c9 0x74c08c9063036a 0x6de000852b004a 0x206a052ca3b0149)) (q (w 0x6543378373036e 0x207a0dfc8231052 0x5ec05281bf046a 0x208c00081951052) (w 0x6dc0b981ae82f7 0xdc20d7c0010a56 0x1f40ca817b142e 0x664007417b9046))))) (q (q (q (q (w 0xa4449b820307e6 0x4314354908b0c66 0x4b42e08ea920c6 0x940e981190316) (w 0x1a3411c412d8002 0x5ee0bd8824832b 0xa7c884819310e5 0x5ec22b81150336)) (q (w 0x94414882f1046 0x6bc40d41159046 0x1ad422b80250356 0x19bc411881d0b56) (w 0x29647a7817b022a 0x2094411807d1052 0x1414f882c822b 0x20ac41283bd022a))) (q (q (w 0x5ee08a84bb1042 0x206c00086091039 0x209c1c9882c8327 0x20840bd8115000a) (w 0x20ba0bdc1150976 0x21920cdc00105de 0x247c415819b0e22 0x12ec0bd80bb000a)) (q (w 0x207a0d5c115104a 0x1f7c41688271522 0x1438381aa835f 0x45425d817b0176) (w 0x12ec05d81930357 0x64e08a882502f6 0x10fa01cca6b0071 0x6ac0c980390e2a)))) (q (q (q (w 0x12ec0bd80bb000a 0x82a01cc115104a 0x40142358e5920ba 0x1adc0e982370f5a) (w 0x4520bdc5ab08ae 0xef441241938c4e 0x136026817a8357 0x20940c981ff1036)) (q (w 0x45427b80390186 0x20b467a817b8002 0x21da0dbc115000a 0x50a0dfc7110e3a) (w 0x3a6000813f01d2 0x1340bd8109087d 0x30c0c981b7037e 0x441284f7000a))) (q (q (w 0x12ec4108039022a 0x2d201cc829022a 0xf9c7df8535076e 0x502084c82308ce) (w 0x2b8440d81190e46 0x208c29384c9201e 0x66c026413f8002 0x13609f84f71036)) (q (w 0x115c02683cf1035 0x13609f85d50072 0x261c048874f17ed 0x20ac0d783210916) (w 0x4416881f104e 0xe440d819b03a6 0x13409f80050baa 0x189414f823e809b)))))))) (q (q (q (q (q (q (q (w 0xe427b804d0ade 0x2892026c13f0baa 0x1584105815904d2 0x25c299881b03a6) (w 0x13602684670002 0x134048c00520f9 0x132483a413f875e 0xc2401c417b8a4e)) (q (w 0x13609f804d0baa 0x207209fcdb9075d 0x29ac09f4193809a 0x206c10c882e827f) (w 0x13dc000813f0326 0x2284135812c8337 0xecc08f807303ea 0x134000813f0336))) (q (q (w 0x218a039ca59009b 0x15bc04880730c4a 0x1342ea8039000a 0x64a096c823009b) (w 0x1ce039882d0e32 0x11409fcebf103d 0x1cc0968527081a 0x40c985d50072)) (q (w 0x13602680010212 0x43dc67d84bb10d1 0x175401c88230026 0x6f444c4073809a) (w 0x5fc04f8c35029e 0x36f415d890b0c3e 0x2a4c87c834f00ce 0x117c039882d00ca)))) (q (q (q (w 0x175401c858d0026 0x99c0874067809a 0x42a42b78b41120e 0xaea04fc34f0072) (w 0x43e41a7809f03b2 0x2a4c039882d00ca 0x4c000812500ce 0x1342ea80390b1a)) (q (w 0x36f40ec888880cb 0x119c54990f9069e 0xe4000812500ca 0x19602680130baa) (w 0x42c40e406780fa 0x194010846707ce 0x19c2ea8039009a 0x19e02680e280cb))) (q (q (w 0x3344212814b1ca5 0xe346138c150436 0x73c1c382990522 0xac0b781f1041a) (w 0x306429a8c0f028a 0x34c41f389350be6 0x14b4170809708ce 0x403280670042)) (q (w 0x4c2ea80390b1a 0x62c40d4065809a 0x13403280670042 0xe600085d50072) (w 0x3a2026c0911045 0x19600085610222 0xb02033c0391051 0xdf4722835f05ee))))) (q (q (q (q (w 0x206c03281591896 0x4298832107a2 0x19c1768825103e 0x14416804d103a) (w 0x246026881a80e7 0x7fc41585d90501 0x209429981030186 0x244039881d044e)) (q (w 0x1254039cdb90002 0x18ec6a8909c813f 0x29dc51585670d22 0x3ec40f83d111a2) (w 0xb2033c06706ce 0x664106860b0782 0x19c3c4909b0522 0xd9c5708633001e))) (q (q (w 0x401c81310cc6 0x5430d80c4805b 0x378424580d913b2 0x22e444388bd07a2) (w 0x135401c809f005a 0x1cc0488609104a 0x56002882d0002 0x3e942cb83fb1e25)) (q (w 0x198c00783b71ca2 0x209404b80390262 0x14cc03281590c12 0x2b9c3fc402d8002) (w 0x5bc002802d1c0e 0x1824412853300ca 0x1cc02680151036 0x20b452c88230002)))) (q (q (q (w 0xca00ac823000a 0x54071402d82c6 0x540588000802b 0x30e43d989b48067) (w 0x31d434884df0eea 0x232c26c8037062e 0xa9481c80331042 0x4fa019c0391052)) (q (w 0x103441680450e32 0x5401980210a4e 0x1f452c80010ba6 0x14ac4124033802a) (w 0xcc5358f38806f 0x2df2019c81b0ba6 0x15242c980c91a82 0x46401282bf02fa))) (q (q (w 0x25c74481590d72 0x5401980010a5a 0xf6444840458b1a 0x14b408c8039111e) (w 0x5401986b9060e 0x42e4635404d8002 0x11402685930ace 0x14b404b8e8902b2)) (q (w 0x11600080150066 0x11447e831f1411 0x14b404b8e8902b2 0x401981190d72) (w 0x171c41c4045802a 0xdbc1e2817d0516 0xc0c15a8d5f09da 0x4e40e88a451c46)))))) (q (q (q (q (q (w 0x284c64c876f19ca 0x13240748c5105aa 0xe42c680210a4e 0xcc08c86b9004a) (w 0x18ca026c0150002 0x46435c80390962 0x19600a80010066 0x1ae474481591411)) (q (w 0x5400080330232 0x114026882480cf 0x23f418f806680e7 0xcc08c807300ca) (w 0x11402680150002 0x4022804d006e 0xa8c4764037802a 0x1fe429581b4808b))) (q (q (w 0xdf469a816102d2 0xc7c02282e9068e 0x9427b8037023e 0x401981190d72) (w 0xe2c1744037802a 0xa6419d820d1f02 0x25c0a08e890d72 0x37ac04980458232)) (q (w 0xc1c4b3814112ba 0x408c86b9012e 0x13601b80150066 0x134010840d18a1) (w 0x5401c80010043 0x112026c0370066 0xe2c74440458cda 0xe445380450caa)))) (q (q (q (w 0xdc01980150002 0x18cc234850680cf 0x229c02280671aba 0x13dc026811507b2) (w 0x401981190072 0x192022c037002a 0x40b98e89012e 0x13601b8033002a)) (q (w 0x13402280211155 0x5401280390002 0x81a010c0370066 0x8429585270a5a) (w 0x388a00ac001002a 0xedc728841108c6 0x414a010c3e716f6 0xce00a904d063e))) (q (q (w 0xde293852d00b9 0x153472880e508b9 0x2b8450985891c46 0x339464c80251516) (w 0x1ae400081190992 0xbc0b280328073 0x435c81190832 0x388c277402f8072)) (q (w 0x32cc01ccae10067 0x33945098025005e 0x1ae400081190992 0x2082017c81d0ba6) (w 0x209440e802f136e 0xdc000402f80fa 0x2082017c825005e 0x3d04413825d0e62))))) (q (q (q (q (w 0x542248ff3063e 0x2d2017c81d005e 0x1ea426c4037811a 0x4940dd88211ee2) (w 0x30c40d80150002 0x52022c4f70002 0x116022881b219e 0x13631e818f0029)) (q (w 0xf1a022c0451051 0x357c237816d177a 0x45c7df8c250a92 0xf9c35a852d0012) (w 0x17c40c480d680cb 0x3ec4fc81b1104e 0x10542a483970772 0x1ad400a85fd05e2))) (q (q (w 0x34c4007802107ce 0x942968065006e 0x25cc41040678002 0x94296848f104e) (w 0x8403380150002 0x19401b8d31001e 0x206c00080250a5a 0x305c0074021808a)) (q (w 0x4698852d0f9a 0x20b201bca3b0946 0xe441cb88270f8a 0x14b401b882b091e) (w 0x438d8015004a 0x11451d84a3005e 0xf6441440218042 0xbc29681771656)))) (q (q (q (w 0xde01080010232 0xbc00081730f6d 0x10f459583ca808b 0xdc45587f9140e) (w 0x14b44b3802509ee 0x1140008119005e 0x8402281db0042 0xba010c0250002)) (q (w 0x8402e40378e32 0x296401b882c808b 0x20aa01bc4f7075e 0xde01b8829009a) (w 0x149c29580451049 0x13dc1d78001006e 0xcc0bd40379036 0x2b8435a802519ca))) (q (q (w 0x149c01b84c9201e 0x3bc86740338002 0x540198113001e 0x149c01b84c9201e) (w 0xba019c58d0002 0x20aa026c0331e72 0x19e413871d15ea 0x5ec4128f6105f2)) (q (w 0xdc35a802f002a 0x13401980010a4e 0x3c077806680e7 0xbc0398113104a) (w 0xdc264900f002a 0x13401980010a4e 0x281c0178f39008a 0x339401c40339036))))))) (q (q (q (q (q (q (w 0x149c2648a1300ae 0x163402e81190d72 0x8401780250002 0x32a01bc8250066) (w 0xa5402384270142 0x96c06f906307da 0x26c00784a1147a 0x3d84532814311de)) (q (w 0x5401b81730a56 0x46435c802f0042 0x208a000c0010066 0x8600080159b72) (w 0x209a000c0011045 0x22ca017c81f0186 0x82019c8870186 0x425d8821140e))) (q (q (w 0x11345408cf68003 0x1442010c0010eca 0x3a8477f4037869e 0x120c8268b0f00b6) (w 0x59401780398b2e 0x20b449790b10896 0x9441780458002 0x331c2d78021103a)) (q (w 0x86000882d000e 0x1d942f784f105f9 0x132429380c3198e 0x2292023c001094e) (w 0x21b442d88ab006e 0x369429382250042 0x42c402380250aae 0x4003882d125e)))) (q (q (q (w 0x403c1f687c28043 0x42fc45e404d8d6a 0xce01280450066 0x21cc24587e30b2d) (w 0x4003803310ce 0x229c68c88a48067 0xcc436885b1156 0x30c00385af0042)) (q (w 0x42c402680471b4a 0x1324253882d125e 0x8600080250a4e 0x1ae4019c119200d) (w 0x466380250042 0x9d40ba872c8043 0x35408689970e96 0x25a416f83d50556))) (q (q (w 0x191c0dd8b650c92 0x52022c34f0a0a 0x422a40218042 0x1f442a38d0f0436) (w 0x1ad42d58eed1da2 0x57419f40578002 0x379470c405d869e 0xb7c32182f30076)) (q (w 0x346c84f8e911686 0x784082834f11be 0x370c89f403b84fa 0x16ac1da852f0bf2) (w 0x30400740678002 0x29e4007407396a6 0x11046948379125a 0x115c07a81a10a02))))) (q (q (q (q (w 0x43b286b50b56 0x2460668498811b 0x116c1f480830829 0x41da80990a4a) (w 0x3164043837e8107 0x21e1a782cb00b6 0x203c04387191005 0x205438b80571016)) (q (w 0x20240418805004a 0x3ec2214087800a 0x24e31e834f11be 0x25141658ed71641) (w 0xd3c408880b14ae 0x202401288151006 0x1ad4407409b800a 0x2d4c12f809319de))) (q (q (w 0x26c6e8855b0a46 0x9440a84c91006 0x440880051012 0x1de401682228137) (w 0x18f41d88c9b1de6 0x115c0ea402d8916 0x3aac5a9802d101e 0x435c40582d114fe)) (q (w 0x204404d83731fc6 0x9440a8765010e 0x144048083100a 0xb60008021105a) (w 0x21e08e8b530f4d 0x84404802d1002 0xb6000882d000a 0x207a04dc4eb059d)))) (q (q (q (w 0x26c375409f8106 0xb2c1be409b8002 0xc3c38b881d069e 0x1a84354809b21ae) (w 0x18ac3ed844d19ee 0x141d780010eca 0x1402e83ae8137 0x286016809f105a)) (q (w 0x27c41683ad1e5d 0x80a058c0a1005a 0x1ec2b380fb17ba 0x3c6368129052e) (w 0x1b4079815f0ff2 0x435c6cd8eab05a2 0x2c408f81670006 0x8404f809b0142))) (q (q (w 0xb43b2882d000a 0xb600080250992 0x3bd2036c001010d 0x41c4138805b1d42) (w 0x218424588ad0b2a 0x14e4185407b8002 0x343c77e8087890a 0xf241f78ff70806)) (q (w 0x3ec3dd851906da 0xe5c1dd8d9d001e 0x148c70180eb04be 0x216c6e88e4b0ab6) (w 0x141d984c900f6 0x206a03dc00110c2 0x20b44c5802d00da 0x116c81487bc805b)))))) (q (q (q (q (q (w 0x18b41578765076a 0x315c094409b8002 0x843fd409f86fa 0x12482587de8143) (w 0x33fc1da80990a4a 0x2dc2058c81f0002 0x149402487ef0146 0x3467f83b50132)) (q (w 0x1ad414740a38002 0x24c075825f01a6 0x51c6e8855b0a46 0xc4051888310fa) (w 0x1354050823b0162 0x2c6000802d105a 0x2cc04c85251515 0x426485af100a))) (q (q (w 0x28c82587e48167 0x2642928a8b0092 0x42648cff076a 0x19bc02c813a8093) (w 0x84059804910aa 0x4416802d0162 0x121c11086288147 0x34b48268b371562)) (q (w 0x18f403c827d1db2 0x3cc35640b58002 0x2d44338bab0183 0x21f444080a31106) (w 0x2e4013884710aa 0x16bc05880b30092 0x20b4002802109aa 0x282013c001005a)))) (q (q (q (w 0x126013802d21c6 0x3dea051c15f02a1 0x405340b180ba 0x2c442d8f7b0167) (w 0x28402487171156 0x20b4012802d004e 0x20b402e8f2e8163 0x2d602480270142)) (q (w 0x1ee00080a700f5 0x1ec429825d10d9 0x216c0608fe480f7 0x2d403d871b0002) (w 0x9c05080490042 0x86058882d005a 0xa7451382470765 0xc0b4827d04ba))) (q (q (w 0x124058802102ce 0x1401280270142 0xe00a802d105a 0x1ab200ac0f30659) (w 0x860008bb30352 0x109c00785431a55 0x9e25384f10266 0x331c0238527125e)) (q (w 0x24bc0378026805b 0x1fec66380470a4e 0xb2013c0010eca 0x403780010eca) (w 0x9e0138822805b 0x42268c930681 0x33ec1ad8384808f 0xb3418782b1008e))))) (q (q (q (q (w 0x331c0618a8105a2 0x43b280030daa 0x12467d88028093 0x502013c0270006) (w 0x3c02882030096 0xac41a083c1045e 0x369c166813314f6 0x1b54663853105a2)) (q (w 0x12600087650006 0x9e01388250ff6 0xc3c3098a7f0b99 0x1ee00083588097) (w 0x32b429784a3227d 0x28600083b508b6 0x2b4a013c07b004d 0x231447385671842))) (q (q (w 0x343a053c34f0daa 0x403c00780e1009a 0x129c28f85270992 0xc29380a70002) (w 0x13488888e6809b 0x13640e80270006 0xb3a053c0f70005 0x25a40f782a302fe)) (q (w 0xc5409387490366 0x3a6447386db061e 0x41a786bd1226 0x3324213844b0cde) (w 0xc2988cc719da 0x1bb436a87210002 0x207400180a7104a 0x1ec3fd8027009a)))) (q (q (q (w 0x3d40fe85ce804f 0x1d9400186d508ae 0x11c415404d8002 0xb4436a8d590562) (w 0x1c66387651502 0x425a053c0010006 0x1cfc0fc840700c6 0x122c1e880d918fe)) (q (w 0xd940538de11052 0xc3c41184d50b5e 0x1340168049104a 0x1c6ac82b1008e) (w 0x2a0416880030daa 0xb60008cc70eca 0x11e36f834d0d7d 0x1f543bb8ba103f1))) (q (q (w 0x6341a6864f0f9e 0xf4454c856d0ad2 0x1b62024c1bb21aa 0x1aec4fd86890c26) (w 0x1abc329846117f2 0x3fe46bd8a8f07ba 0x4031c5f71dda 0xb4c0248829105e)) (q (w 0xc1d784f70186 0x288c0fc40498cde 0x318432787cf0eee 0x2a642b68569031a) (w 0x29e0dd90d507a2 0x21dc053806310e1 0x1c169866f0092 0xc1d784f70186))))))))) (q (q (q (q (q (q (q (q (w 0x3e8408340498002 0x2c043d1879f00d2 0x3cec84b40639c62 0x3e5c30d80631e42) (w 0x9f42458de11e0a 0x12426a85af1056 0x9c01683af06ca 0x412740498006)) (q (w 0x21da024c04900c7 0x11c36e40a78e22 0x112c41583271dce 0x331c2988ced084e) (w 0x20940ff80031992 0x4013802d0092 0x1fec0008007103a 0x5247e5801e804f))) (q (q (w 0xd3c751816b0db6 0x20c441401f8d7a 0x39ca016c23b113a 0x1af443e8e3f043e) (w 0x3fc3098e3e808f 0x29f41a98355008e 0x1d940018d0d0c7a 0x23443340478002)) (q (w 0x20c43e888100be 0x337a024c0030daa 0x11c024887b08b6 0xb433787650b5e) (w 0x2072016c3af0002 0x7e0138003003e 0x11e15980eb0599 0x8140f181cd00e5)))) (q (q (q (w 0x113400f82990e0a 0x7e000876505a6 0xc35e8ecd1056 0x2f1a024c8250baa) (w 0x49402b801f21da 0x12400186bd004e 0x17c0468872803f 0xc36a801f116a)) (q (w 0x229a00fc049004e 0x12400f88a500ae 0x15e27280f4803f 0x1d94024801f1136) (w 0x7e1d780010006 0x7c0168e3b1049 0x8ec415401f804e 0x8340298de2805b))) (q (q (w 0x43b2844d0532 0x9c865801e8093 0x27444e401f904a 0x341c1a783ae80e7) (w 0x2074041c003064e 0x400a408d804e 0x7c884808c802b 0x8ec0508882811b)) (q (w 0xaac1e984ce813b 0x348c4ff86db05be 0x1af4119834f2022 0xc04e81ff020a) (w 0x8cc02b88708163 0x29c00087650006 0x20ac04e80490162 0x12600f8027011a))))) (q (q (q (q (w 0x2b4a046c0a1103d 0x15dc604861301ea 0x3fc45d086430f82 0x26bc48b90111a1a) (w 0x1d9436a86bd069e 0x441a04ec0010006 0x2741d740a7866e 0xac410d409d8b1a)) (q (w 0xe5416482890522 0x399c7d38757061e 0x1dfc0ac815b0506 0x18743bc8771061a) (w 0xd541a983471c7e 0x2c600086bd1df6 0x18f453e8c69103a 0x163400187651a1a))) (q (q (w 0x276000809d011a 0xc04e80571051 0x15e1d780010eca 0x207c193815d014d) (w 0x385a04ec0030142 0x20a422b80a781a2 0xc02b808d0466 0x85c1188040811b)) (q (w 0x11046cd86391db6 0x115c07a804d0a02 0x1d9400186d50b56 0x37b2026c0010cde) (w 0x37a477d84c10c7e 0x23441d18a7709f6 0x21c205ac10507a2 0x13405a88b90e2a)))) (q (q (q (w 0x15c04e808d0202 0x7c2c680490142 0x11a00fc0270006 0x20c01340478002) (w 0xee01d80888093 0x5ac001823b1056 0x194c05e404d91b2 0x42fb88ab0d5e)) (q (w 0x17dc05f805783fe 0x13446c816b16ae 0x23640b5803b1056 0x7c01380030092) (w 0x1265b1802c8077 0x20ac024815f0355 0x2d746bf8fb48093 0x2c0c587899b0812))) (q (q (w 0xc35e85af178e 0x3f4412404d8092 0xca2026c04d0107 0x1a4c3b882dd0f2e) (w 0x178c2ef861d1722 0x18f41a983551c7e 0x22644d81bb1a1a 0x136026815f0105)) (q (w 0x20e00180490112 0xc404c85251fa9 0xc600083b509aa 0x208a041c083075d) (w 0x9c00f803b009a 0x13340758dc0809b 0x11143f68f3d1db6 0x172c6e18af1004a)))))) (q (q (q (q (q (w 0x17e40bf882f12fe 0x13405c83b520ee 0x19bc36a80830b56 0xc013803b0092) (w 0x177a026c001003e 0x18f40bf8e3f11ca 0x12441481bb1e12 0xff433784890006)) (q (w 0x7c01d8049009a 0x3d8417c4083804e 0x2094044c52314e2 0x1ad4051812b01f6) (w 0x208c02480710992 0x7c01d804d0106 0x3b82024c3af004e 0x102436b842d138a))) (q (q (w 0xb2026c6bd1336 0x397c73240839cc6 0x3744d4856f16ee 0x29a046c6bd020a) (w 0x207a04cc87d0bf2 0x20a404c806780ce 0x55c046866f0daa 0x36c082909f0106)) (q (w 0x186c4cd40838006 0x7c7318082811b 0x219a041c0270092 0x20ac01e81710e26) (w 0x432c02440998b5e 0x15c415409d804e 0x27404c8e831052 0x9c024803b003e)))) (q (q (q (w 0x26ac04240578106 0xb74320868f1446 0x4140dd8e3505be 0x302472b8678810b) (w 0x3c421486130c76 0x1abc534897f0b96 0x21f445583b50bf2 0x16ac33780030daa)) (q (w 0x274042882900ce 0x9c024803b0daa 0x15c33780830006 0x9c0248e63003e) (w 0x19dc770401f803e 0x1ae46638032804f 0xee3fd80338002 0x1512024c01f1035))) (q (q (w 0x2ba202bc0011922 0x20bc3598add1066 0x404c72381a500ae 0x41578003000e) (w 0x13202bc0490ff6 0x1c489b872b0ad6 0x18745ae9000809b 0x19e686863d1c7e)) (q (w 0x3cc45138255004d 0xc6c79a8f170392 0x1dcc508876d0f16 0x5e404683610f3e) (w 0x43f2013c0710d7a 0x74410281f12142 0x1b603688228107 0x1e45108363025d))))) (q (q (q (q (w 0x1fc417408d8002 0x20a400c808d103a 0x26c40f806d1056 0x1134001800b03a2) (w 0xddc023800f0106 0x43b2862d055e 0x543568866808f 0x4dc4118001001a)) (q (w 0x3626a80730006 0x444180431139 0x2722036c003026e 0x400412481ef02fe) (w 0xc3c33886771226 0x3d1c5ae88e71336 0x3122039c0010006 0x4840d8892d061e))) (q (q (w 0x2b743598ebd14de 0xc439d88191142 0x494039839d023e 0x57c02382af0016) (w 0xc3958567197e 0x1b4415881f0002 0x10a018c23b008e 0x14bc00640438002)) (q (w 0x32021c043112e 0x10c43d887d0a46 0x36023823b0062 0x3ec08f82631045) (w 0x16bc0af8b61009a 0x545c440318002 0x5635c85230112 0x1ae400a809110d9)))) (q (q (q (w 0x208c00ac001055e 0x10e001866f0062 0x19a018ce3b0061 0x21ac38a88a105ea) (w 0x5444d889d112e 0x1c405980430062 0x11c0058003001a 0x400f80570092)) (q (w 0x11c09b802c801b 0x67c43340158006 0xb6000866f007a 0xb44158035008d) (w 0x1240068825002a 0x3ecc007402d80ae 0x306c157873b06ee 0x128c40e8001076a))) (q (q (w 0x12400a852f195a 0x5640f802d00ae 0x15c024804721c6 0xd0a018c825005b) (w 0x640138b5d1e8e 0x1354059802d0246 0x11c00680150b5e 0xc02b8049003e)) (q (w 0xc303881c8007 0x11c00a80b30062 0x266a001c0570092 0x137c403400d8696) (w 0xa34020800f01ce 0xe5c4c083350052 0x33dc3ed8a7f1502 0x11343b280030c56))))))) (q (q (q (q (q (q (w 0x5f452940158002 0x13c0f887871826 0x11343b282e1012e 0x148200cc52d0002) (w 0xb346d986a713e2 0x13c2fd81650562 0x16840288117041a 0x642268765202a)) (q (w 0x4001858d06e6 0x3c0458786803f 0xa63cc8894804f 0x40542d0801f004d) (w 0x1d9400181330032 0x42c68373089a 0x266c02584ca8033 0xc00c8807102a))) (q (q (w 0x54416844d0eca 0xc00980011046 0x220c0b2836a802b 0xdcc00a87248033) (w 0x54001801d0b1a 0x4164032800e802b 0x430185ab1a62 0x180c00683ae803b)) (q (w 0x21e4022888e803f 0x89c416402d912a 0xf601b88288063 0xf6c08687530f39) (w 0x191c2eb82ad1416 0x1145b2896905be 0x1061a781bb0a0a 0x10e0b2805b1c5d)))) (q (q (q (w 0xe2023cb8d0435 0x3074414403982ca 0x20b4142801f02fe 0x74410866f0b5e) (w 0x7e00180130b1a 0x3c22e81170a39 0x3dbc34d86a70772 0x429681330af6)) (q (w 0x39c22e84168093 0x14c3fc8141095e 0x30740f9895704f6 0x429681bb006e) (w 0x1240bf81a91052 0x4c00e8603003e 0x206c000858d0006 0x19bc02083ae803b))) (q (q (w 0xe740218880803f 0x7e3158c97003e 0x2e407c80690b91 0x30740f986a50082) (w 0x20a4009802d0376 0x195c4c08046805b 0x69401684e70fae 0xc4315801f02fe)) (q (w 0x400e80030cde 0x7e0678038803b 0x208c00a801d1035 0x123c01e401d8ff6) (w 0xebc00180130a5a 0x208c00e80150ff6 0xf60018820805b 0xd3c4a280430031))))) (q (q (q (q (w 0xebc00e8015005a 0x39c11640159036 0x18a00cc00101da 0x7340f84015802a) (w 0x5600a87fa803b 0x29fc02888cf1301 0x113461a8cf7004e 0xb600087650266)) (q (w 0x20b4014856f18a5 0x4c3b2844d005a 0xa600080150006 0xd3c74c8dbd13d5) (w 0x20b44bb89eb0bee 0x13dc0018b2919f6 0xc27b802900ee 0x9f47cc4029802a))) (q (q (w 0x163401487248087 0xa6001801306e6 0x200440a8cfb0301 0x5400180130052) (w 0x13dc0038a928053 0x543fd80010006 0xc0a940158052 0x54745803c8053)) (q (w 0x108c16840159036 0x144a023c0010006 0x45c16e800f0546 0xda024c00101f6) (w 0xbfc473404b8a56 0x222c00380bb0702 0x5400188071122 0x1c5c405404d8002)))) (q (q (q (w 0xb22016c015005a 0x4166404f8002 0x15e00082ce80a7 0x39a033c00105a1) (w 0x407540698002 0x1ce00080ec80db 0x64203bc00101e5 0x4157407f8002)) (q (w 0x22e00082b08113 0x435a046c0010351 0x44e440918002 0x26e00089528133) (w 0x147a04ec0011579 0x44c040a18002 0x29e0008aa28147 0x2eca059c0011755))) (q (q (w 0x405440b58002 0x2e60008afa8153 0x301a05ec0011a25 0x449740bf8002) (w 0x30e0008eaa8183 0x401a062c0011c8d 0x448d40c98002 0x33600090148197)) (q (w 0x24b2067c0011ae9 0x475e40d18002 0x356000854e81a7 0x2a06bc00116a5) (w 0x4205400b8002 0x36e000895881b3 0x2fb206ec0011b45 0x46b840df8002)))))) (q (q (q (q (q (w 0x396000819e81c3 0x3692073c0011b35 0x466340e98002 0x1ae000806a81d7) (w 0x1402076c00109e1 0x43b240ef8002 0x1e000800681e3 0x8a02cc00100b1)) (q (w 0x40ce40238002 0x1e6000807881e7 0x1d207cc001032d 0x409940758002) (w 0x3fe000820081fb 0x18b2080c0010fad 0x43d341038002 0x42600086ac820f))) (q (q (w 0x20ca085c0010b7d 0x419e410d8002 0x446000811c821f 0x1b2a08ac001071d) (w 0x42d0411d8002 0x4860008134823f 0xa4a037c00100dd 0x245401340018002)) (q (w 0x48e07880fd08b6 0x9c05180510039 0x7607880fd008e 0x3a8463a906f09bd) (w 0x70c10182691a36 0x373a092c1b10382 0x3a3c02486930ace 0x3f41a7812505b2)))) (q (q (q (w 0x7407f8f9301e2 0x204429581231106 0x54411802d114e 0x13425d882d0baa) (w 0xb62968036803b 0xb4025804510f9 0x5402684bb1046 0xb6003881d003a)) (q (w 0xdc29480451009 0x202c3288fe31006 0x12ec00a8003005a 0x13200ec01d009a) (w 0x132a00ec01d00aa 0x22c027830f01e2 0x9c028820d0bf6 0x113407885d501fa))) (q (q (w 0x4c0068814804f 0x9c22680f10006 0x2092013c04d003a 0xdc03e402d802a) (w 0x79201bc0630a56 0x192432389690db6 0x2a4c35e834f0a0a 0x6ec00984bb21f2)) (q (w 0xb401b8003000e 0x9e026801d004e 0x1b6c34a82ab0dd1 0xd3c4b483511722) (w 0xde35e81bb16ca 0xf92013c0270ff5 0x379c5d08eb70eae 0x176c0768ea6808b))))) (q (q (q (q (w 0x1143708df50032 0x159c3248e1f0db6 0x1af41a788c51226 0x13dc091888302ce) (w 0x5445385d50b5e 0x208c078800710e6 0x204400e804d0976 0xdc45e4019804e)) (q (w 0x21cc00185af0026 0x9c00c8811000e 0x2aea00cc04d003a 0x18ec32b86f70146) (w 0xc315810109ce 0x78c1348702803b 0x11c08f8a4f1172 0x113407e87eb019a))) (q (q (w 0x1c36a800301e2 0xc541928208804f 0x11647388c51226 0x12636a8ad311cd) (w 0x3984022824103b9 0x1ad4489863b0bda 0xd3c02485ab0bee 0xe040018013004e)) (q (w 0x12ec1d78019005a 0x208c003881d009a 0x362013c04d0976 0xd3c489863b09ca) (w 0xd542b240458006 0xf0c31d84291226 0x184c0468f9501b2 0x2d744cd87ab0812)))) (q (q (q (w 0x205440486bd0fc2 0x16ac2fb87110976 0x16bc1c08027101e 0xb400c804d0006) (w 0x115c37280468033 0x338a013c0f101ea 0x15f437c84270d76 0x20aa023c5550ace)) (q (w 0xe0401640198032 0xc00688208093 0x12422680f1001b 0x1364410404980fa) (w 0x6ec00189690d2a 0x1f8438b88b68097 0x7402e8884809b 0x12c026834f1052))) (q (q (w 0x12e38b83ca803b 0x20a200ec4f7003a 0x16bc4108045006e 0xb4024801d0006) (w 0x38a00cc07d0032 0xef400c801d8006 0xdc40164019805a 0x206c00c882a806f)) (q (w 0x18f42ae85de8033 0x28141b440458376 0x3ccc64140498972 0xe8461d404d93ba) (w 0x137c7a38695097e 0x24c447404f89b2 0xc00c802d0a56 0x9e0c3802680ab)))))))) (q (q (q (q (q (q (w 0xc403837b00aa 0xb437680190cde 0x24c4074055905a 0x6406781230a52) (w 0x24a03ec02d0e36 0x13dc402886711f6 0x249c1cc84d68117 0x1a3436183cd0382)) (q (w 0x7ec46d8f0112da 0x23631e8c9b069e 0xb438d808b06e2 0x15400c882d00fa) (w 0x19bc0138829002a 0xb441686ed0032 0xb409187fa804f 0x1f655a881c80ab))) (q (q (w 0xa5c565408b800e 0x239c1878395038a 0x200c68683471f3a 0x203c31e8eb91212) (w 0x9c33780150116 0x47202ac0550032 0x9c36a8055030e 0x1bb400c866f0006)) (q (w 0x24c4144027805a 0xdc4045c52900ab 0x116c0068019005a 0x23405b400d81e2) (w 0x25b40fd88210382 0x6431e8003069e 0x2de27b8037011b 0x21a443c8c690161)))) (q (q (q (w 0x18f448480f1002a 0x2c600c80031a1a 0x18f464d804f103d 0x2dc0588d0d06aa) (w 0x3400c84f7011a 0x25d2006c829004e 0x6c42018427010e 0x17ac2f683c907da)) (q (w 0x1ad427b863b0c86 0x237c64d8ec4809f 0xd3c80f804f03f6 0x9c00a881f06e2) (w 0xf0c00883970c26 0xc07885cd0882 0x19bc01686ed030e 0x16ac22b80ef0032))) (q (q (w 0x1734309899b001a 0x3c400685ab08ae 0x13640ca80ae801b 0x20a2013cf1118ea) (w 0xdc400680191a32 0x61c40f404f805a 0x19bc01686ed010f 0xc8c013408d8032)) (q (w 0xc4108ee70626 0x6413e834f002a 0x9e027808d001a 0x13e13e834f0bd1) (w 0x1de2013c027006d 0x1c8201bc27704da 0xdcc36a86ed0cde 0x20a2046c019004e))))) (q (q (q (q (w 0x340018821008a 0x1bb404380458032 0xb600c866f005a 0x3024338867314b9) (w 0x3c7448991350c76 0x95482740878d7a 0x7cc3c8879b0cee 0x3d1c16b8779144e)) (q (w 0x21c1a9812b0db2 0x1c40bc8f1d226e 0x16bc4348007100e 0x1af427b80150006) (w 0x17540068027011a 0x6402286b50b56 0x18c3fd4015805a 0x1c489b804c808b))) (q (q (w 0x340168015008a 0x740468019004e 0x4c40a400d8052 0x36006881a802b) (w 0x201c070844d0105 0x40c07880031122 0x204200cc00d020e 0x1ae42e087bd089a)) (q (w 0x72c00c84bb1046 0x3c4044882d0146 0x1ef200cc00d0206 0x28c34d801d8396) (w 0x2244449844d19ee 0x40c07880890006 0x740514027801a 0x3ec41b401d889a)))) (q (q (q (w 0x40c18780890252 0x1ae4016c00d00f2 0xb2026c019001a 0x20b42268cf70d36) (w 0x9c25d804d113a 0x3a00cc0f10032 0x3407880c501fa 0xc4738014804f)) (q (w 0x4440138103061e 0x239c05d4015801a 0x34081830f0006 0x6600c86350032) (w 0xa6404d81cb0409 0xc4488869089a 0x64006810301e2 0x21cc00e8874809b))) (q (q (w 0x40c0788089022a 0x21aa00ec019001a 0x7435c882d016a 0x64078800d0976) (w 0x352c0814019809a 0x6600c804d001a 0x20b403080a70145 0x3435c8103005a)) (q (w 0x6e00d82e2803b 0x1ae400e802d0029 0x95c1014015801a 0x314013895b00a2) (w 0x7600681cb01e2 0x72c00e809f100d 0x1e4081830f0146 0x2ea00ec003001a)))))) (q (q (w 0x223c00a88890ba2 0x74449800d0016 0x20f200cc0030032 0x2e2200ac019002a) (w 0x72c05382e70036 0x21d200cc6b90112 0x21a400c80a3191e 0x3c400186b9022a)) (w 0x34081830f020e 0x19802a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1108003718585311385),(1,1876181),(2,16980287575),(3,1581209),(5,15504023735),(6,1876150),(9,2089172),(10,15368462376),(12,15369691176),(15,4685936918815058698281),(16,1139536614236102839),(17,12617719955),(18,2089175),(20,1876094),(23,117108256833608),(24,16912228417),(25,1144032517147779225),(26,508960090045620249),(27,1819516375757365289),(28,4685909886771934011433),(29,1144032517147779096),(30,1876052),(31,38387564200849227488174121),(32,314470623701852423931210047512),(33,508960088569397289),(34,524312),(35,5132016674272170890991506111324222),(36,74356907868095928550973502),(37,1085491213711147094),(39,4685981937217938202649),(41,11946721428),(42,69521204589624766528757815),(43,103366039732372),(44,100613635973145),(45,1824027674583572545),(46,571997289212993561),(47,572010483352526873),(48,118209782145048),(50,76775312950215533927800967),(51,12617810068),(52,10268876947),(53,1031430429822206102),(54,14295408787),(55,118211795853465),(57,10268876933),(58,1108003718115483801),(59,14295408773),(60,12281454625),(61,1581080),(62,12885942397),(63,1315075283132653572),(66,2555893129225886643726892440821785),(68,1499315),(69,569520428081633494391455227959),(71,110510717607976),(72,16980123837),(73,65289926931160952537096247),(74,110510650499112),(75,110511187370024),(76,12617965732),(77,12953559214),(78,140200686051478),(80,118211795779737),(81,16980091054),(82,8523409190180961329192),(84,1026874047126118425),(85,4706083593995028985776418560475268),(86,539804728798110070748749037703),(89,139101174423700),(92,12617924741),(93,14228111444),(94,118207836004499),(95,118211795820677),(96,120960709206169),(97,16577429668),(98,125906363555973),(99,53332421566486),(100,1144049557564473492),(101,16577429652),(104,14295728275),(105,140200686051463),(106,1107991073731559572),(107,14295408774),(109,118209782268054),(110,1107994922022281365),(111,7969961830873016991878),(112,10268876934),(114,106115153920072),(115,117110606168211),(116,1139534415213011097),(117,14295441557),(120,15369281576),(121,11074052136),(123,69827377766487),(124,11611185192),(129,125906699345960),(131,125906363514920),(132,1031442525121339524),(133,103364361756712),(134,1107991073731584147),(135,139100503253032),(136,118209782013992),(138,1107991623890296872),(144,1139545960085102745),(158,7933005263191407755399),(164,4686035998007196393489),(166,14832582811),(170,563012082607079492),(179,131949851967574),(180,123153758814294),(189,8523395679382884524182),(193,1015895),(194,72846340961481333920702609),(209,9371972926721148035132),(211,1035927981732978729),(214,1026915284114505769),(220,831933489058313194882934046736),(229,100617059360808),(239,1035927981531652137),(240,391843406902665221),(257,792724804889280552),(265,4648867771589467684908),(272,62129789444141),(275,8389402689),(287,117659959001142),(304,37480722248666069948809260),(323,15301517385),(324,106114751782952),(351,8892299031260832145448),(365,1013428127551135879),(374,12885925985),(389,3542202753600629358668),(408,123157516820505),(409,2089046),(413,132506789158952),(432,4169356017261548478489),(436,69825297276990),(440,15100510272),(448,16175079548),(456,8523364150336397279385),(461,563005483926495240),(470,572010483889397785),(471,1032278),(479,572013784303329327),(524,609136020532996767301737037958),(558,968384434159108228),(563,128108608430120),(593,123709689569481),(603,122106193546840333605068832),(605,712789),(628,17114603632),(633,10133643272),(636,55529901105197),(652,999917878962077846),(684,10134233113),(805,563003285440143392),(812,4685968437415044980791),(895,851271047671849061),(911,4665503919507254170815735641989161),(917,6510329881),(940,67707815756634327472046120),(945,3350821),(956,222105241501740),(966,2761029),(975,222657145061452),(983,3318097),(1009,12885696545),(1054,1753173),(1139,8523849788),(1151,64987179143083960426365063),(1184,83569393967159),(1200,68727060865084),(1201,2535541388028047405901083754987552),(1207,2555863417153749640113457493278761),(1225,59380406591556),(1229,8523849836),(1234,62128917127200),(1245,3579060193706555678737),(1248,38085258954455229361668140),(1257,4169401049959085973529),(1260,508960089106333764),(1263,68727060865092),(1275,1130522268155822230),(1280,69827377897573),(1302,954846694020915332),(1304,139650863194285),(1309,1040455223679312073),(1321,972869339471618183),(1368,572019282331623472),(1370,8523849793),(1406,68726725320740),(1415,69825498669088),(1419,4685981958111746252841),(1420,6107603012),(1423,8523395679932774555780),(1435,508942496047636512),(1439,1837530776884404256),(1444,38083524775852071021019158),(1446,35737148137504),(1447,122604070322238),(1450,55531042119757),(1462,454917444138770437),(1463,33853243727977340482420752),(1469,1040453574143418569),(1487,68726255394893),(1494,11953868506667541897220),(1508,563009333827764284),(1524,68916741670855888258367620),(1541,562985690569449504),(1542,8523395679382079217814),(1545,72846340893919642727358599),(1577,6510329921),(1578,53331683188761),(1580,572010483352567863),(1585,6778691657),(1608,12684615805),(1610,62128917299273),(1612,9076770979996407218326),(1631,6510215193),(1634,53330676228118),(1653,436884902143926289),(1657,8191327264457945718919),(1662,4685981937217938071569),(1663,1139528917520589001),(1690,53330676531260),(1691,67405584369311056089612424),(1700,968384431541919879),(1735,8302034750497363517593),(1756,14295203927),(1776,508960090314432585),(1777,47832447000584),(1810,5152341173534926836468239774138518),(1848,2287643987311497232388),(1864,391851654649405465),(1900,69826370871355),(1907,508942496182009897),(1919,314466089750377500406322790441),(1946,68726724984891),(1955,8389533741),(1964,9076667379610442629270),(1967,62129655373895),(1979,8389492787),(1991,16980385904),(2030,27203708975713965023019052),(2053,8523395679382884892825),(2060,62129655373872),(2069,9076694401208206639236),(2083,27204041026120537021349913),(2086,571992889958408224),(2122,10134659209),(2136,139103053717710),(2149,53332152868889),(2161,53331213230105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x72c101909500d5 0xc434809b0512 0x34083810301e2 0x6441e4003802a) (w 0x88413040038006 0x413476c867d1562 0x9f403c85af166e 0x5631e8003001a)) (q (w 0x40ac6a48c1302f9 0x314086852d001e 0x180c00686b90112 0x6641583730ff6) (w 0xc412801f103d 0x3400588290032 0xe014800d00b2 0x28c6c782db008d))) (q (q (w 0x1d48158347001e 0x2240628001021a 0x6600686b906e6 0x22ec00c80591021) (w 0x66001800d0702 0xc27b804b02cd 0x5441440038032 0xa4001800d0016)) (q (w 0xc55a80288007 0x12ec01e40039046 0xe40e80030017 0x42405c8c911059) (w 0x22441180030042 0xe014800b001a 0x77c0d382150159 0x4f404088ff02fa)))) (q (q (q (w 0xc040d680e68017 0x30405e814d042e 0x11c4005400d8006 0x34007811719e6) (w 0x1bc07580bf0936 0x1a7c37380568017 0x28401580090832 0x155c858800b17d2)) (q (w 0xc07584c90182 0x2fa4373810a8013 0x42c407584c9057e 0x37a005c0030182) (w 0x2c00481170dce 0x20b2004c0eb0182 0x1ad4090400b80fa 0x1fec293800b0012))) (q (q (w 0x612004c8231056 0x24410400b8bfa 0x3602f881a8013 0x264128009103a) (w 0x59402d84b71a69 0x1bb401d4015869e 0x34405c800e8033 0xc3c47380588037)) (q (w 0x6405481110036 0x7641080030112 0x7e03b80f300a5 0x76411801d0011) (w 0x3c036811b01a9 0x1ae40448111003e 0x7600e8824803f 0xcc00f80a91005))))) (q (q (q (q (w 0x74434886d10d6 0x2600186ed0012 0x44c00780bf103d 0x3ac3ac801d822e) (w 0x863f189a50a4e 0x9e0178b171051 0x132435a8e2502f5 0x206a014c5270182)) (q (w 0x843768029004e 0x1fec00e80090ff6 0x159c8058828803b 0x276464a803f0792) (w 0x2840108397003a 0x208400680090ff6 0x2640e88251046 0xc00f80a90031))) (q (q (w 0x208c4108009104a 0x42c01180aa8013 0x3600180970a5a 0x3200cc30f18b1) (w 0x5440f400d8676 0x135400c800d002b 0x2c00a400d8ff6 0x33ac02087df1052)) (q (w 0x20ac40d834f001a 0x3f7477f400b8ff6 0x2c004400d96aa 0x19402a400b904a) (w 0x3c00a86ed0a5a 0x5600c810b0046 0x2c00a834f0085 0xcc4412881b0ff6)))) (q (q (q (w 0x502005c81d0012 0x464296809701c2 0x3e410d40158222 0x1a405e8067060a) (w 0x20b200cc10b001e 0x6418780a30346 0x1fec0008075002a 0x1ae426a86ed0222)) (q (w 0xc41340158006 0x303438f80da8033 0x7635c80750a5a 0x20345a6800d0b2d) (w 0x314c2b38571003a 0x1e4587904d00c2 0xc544b1400d8006 0xc26a8c0b0346))) (q (q (w 0x26451881ac803b 0x1d406a80a300e6 0x600186b90002 0x20b400080391009) (w 0x346298571003a 0x54030904d161e 0x164a000c0790dda 0x318c5b7400d80f2)) (q (w 0x315432581491402 0x342b88059104e 0x40018079161e 0x2074412800b0012) (w 0x1c6431b40019046 0x2600180910dd6 0x242758d372161 0x27dc06580c301f2)))))) (q (q (q (q (q (w 0x11740478c990a32 0x2605f809101a2 0x1ae408881150035 0x1564004400b8112) (w 0x207a004c52519fe 0x2440d800d875a 0x403d800b105a 0x2e45168f588013)) (q (w 0x22435c80b3021e 0x208200ac091000e 0xefc41440098012 0x18845bd879f0ef2) (w 0x15ac2b8832f0636 0x239c4cd88270ace 0xc0af800d0b26 0x24410800b1036))) (q (q (w 0x26412800100f6 0x4005c0a900f5 0x2641280030012 0x2400080071281) (w 0x36072881a800f 0xc4138a011059 0xc143400d801a 0x5440d400d801a)) (q (w 0x2400384d5001a 0x2a003c8250002 0x185c4c940098006 0x24412400b874a) (w 0x641180070002 0x2003c1190191 0x36e4000400981ee 0x2400084bb1042)))) (q (q (q (w 0x20b47c78001904a 0x2c7c3458b4e8013 0x4295801116da 0x2655a8008801b) (w 0x2440e871d0001 0x12426e40099056 0xe44738839701f6 0x3b9c00684a30646)) (q (w 0x429580a51476 0x3635a8009069e 0x135c321830b06d1 0xe7c32c800b1632) (w 0x24c414800d103e 0x3a4295834f1042 0x209c411881b0ff6 0x20b400480010b1a))) (q (q (w 0x294a005cab50006 0x3740078d8f0b36 0x1c08680db00e6 0x1bb429586b90232) (w 0x2c1b988230002 0x119c20b40078ff6 0x22c256809507ce 0x1f7c00480010a52)) (q (w 0x207a005c00919fa 0x206c003800b00ba 0x2c02780088017 0x1a005c81b000e) (w 0x62003c00b00b2 0x1c004c0091402 0x2400083711046 0xebc000c0090306))))) (q (q (q (q (w 0x264168005000f 0x13a2005c001105d 0x20b4193882712c2 0x20940018013000a) (w 0x1c002882d044e 0x3640e800b0026 0x3e415800b0e26 0x2bf43b1801700fd)) (q (w 0x57c59f89df1e8e 0x20b403d80190c2a 0x2ec0068007000a 0x1e4128001001e) (w 0x1a007c15b0251 0x1e005800d0e2a 0x55427c86931691 0x3600086151792))) (q (q (w 0x4a008c31b1e69 0x1e005800709aa 0x209200ac0010175 0x1ec00a800905da) (w 0x3312004c00b09d2 0xc00380a9020a 0x3ddc1978b48802b 0x113c5b7842d0dbe)) (q (w 0x544168cbf0e56 0x1408289bb018e 0x1c00080090152 0x15a482340158006) (w 0x32fc3958b9f089e 0x5442e823f02be 0x2c01280090152 0x564128003000e)))) (q (q (q (w 0x89c00a80590011 0x209400a80e5103a 0x56388800a8013 0x405d882b0012) (w 0xccc00280308013 0x114002c00b104a 0x768718006802f 0x2ec0048017104a)) (q (w 0x2641580150002 0x1600080050175 0x20b400c832712c1 0x2c00280090e1a) (w 0x560548168800b 0x5e00080070006 0x19e200fc0050089 0xdc4e087af0372))) (q (q (w 0x430a826d04fe 0x36e405d4021800e 0x8e000801f002e 0xc0008015003d) (w 0x1440e4015800e 0x84c7af8e90804b 0x1413b826d0042 0x1c00080090c2a)) (q (w 0x124c3c68bac8043 0x406433f81e1173e 0x44007800d0042 0x6430a90cb010a) (w 0x4140118009000a 0x4003801f002e 0x1bfc029400d9036 0x7a007c0d70036))))))) (q (q (q (w 0x460038009006a 0x228c43680d3001d 0x1400480111156 0x3404480230176) (w 0x360008003002a 0xc00f90cb10b9 0x18541cd896e8007 0x122c4e983d10006)) (q (w 0x7c1b080711bc2 0xe00080070012 0x8c0018de310b5 0x7c006801700e2) (w 0x740064003800e 0x13cc04e4009803e 0x1400488ab10da 0xc00f800d00e2))) (q (w 0x2a000c0070002 0x135400080250e2a 0x4009800a8003 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h28 h44 h46 h52 h58 h59 h60 h64 h79 h92 h122 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3924,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1031,Z1831,Z2683⟩,⟨⟨Z176,Z4107,Z176,Z176⟩,Z1202,Z2021,(R u128 Z2899 128)⟩,⟨Z520,(R u85 Z1481 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u128 Z3247 128)⟩,⟨Z894,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2414,Z3547⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3970 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1078 21),(R u101 Z1889 101),Z2770⟩,⟨⟨Z289,Z4132,Z289,Z289⟩,Z1232,Z2046,(R u121 Z2939 121)⟩,⟨(R Z560 u79 79),Z1513,Z2222,(R u128 (R Z3312 u124 124) 128)⟩,⟨Z925,Z1727,(R u128 Z2477 128),Z3663⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4032,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1129,(R u101 Z1937 101),Z2813⟩,⟨Z373,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u57 Z2076 57),(R u57 Z3112 57)⟩,⟨(R Z615 u92 92),(R Z1550 u78 78),(R (R Z2299 u46 46) u173 173),Z3359⟩,⟨Z954,Z1758,Z2574,Z3757⟩⟩,⟨⟨⟨Z153,Z4061,Z153,Z153⟩,(R u85 Z1169 85),(R u101 Z1985 101),Z2851⟩,⟨(R u65 Z446 65),Z1381,Z2144,Z3192⟩,⟨(R u14 Z791 14),Z1580,(R Z2378 u78 78),Z3495⟩,⟨(R Z985 u81 81),Z1796,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3930,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1039 u92 92),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2692⟩,⟨⟨Z180,Z4114,Z180,Z180⟩,Z1213,Z2026,Z2908⟩,⟨Z532,(R u85 Z1490 85),Z2198,Z3263⟩,⟨Z898,(R u128 Z1641 128),(R Z2432 u79 79),Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3974 u15 15) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1085 21),Z1905,(R Z2778 u53 53)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4139,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u57 Z1245 57),Z2052,(R u121 Z2943 121)⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R u14 Z1517 14),Z2254,Z3317⟩,⟨Z929,(R Z1734 u33 33),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3689⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4041,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1140 21),Z1957,Z2824⟩,⟨Z402,(R (R Z1336 u92 92) u122 122),(R u121 Z2093 121),(R u121 Z3137 121)⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1554,(R u101 Z2313 101),Z3382⟩,⟨(R Z962 u17 17),Z1765,Z2586,Z3816⟩⟩,⟨⟨⟨Z157,Z4068,Z157,Z157⟩,Z1182,(R u101 Z1995 101),(R Z2855 u117 117)⟩,⟨Z489,(R Z1390 u92 92),Z2156,Z3204⟩,⟨Z795,Z1588,Z2383,Z3501⟩,⟨Z992,Z1800,Z2639,Z3906⟩⟩⟩,⟨⟨⟨⟨Z35,Z3936,Z35,Z35⟩,(R u21 Z1050 21),Z1866,(R Z2699 u124 124)⟩,⟨⟨Z184,Z4120,Z184,Z184⟩,Z1219,Z2031,(R u57 Z2926 57)⟩,⟨Z541,Z1501,Z2207,(R u128 Z3298 128)⟩,⟨(R Z904 u17 17),(R u128 Z1648 128),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3639⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4018,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1106 85),(R u37 Z1911 37),Z2796⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4146,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u121 Z1268 121),Z2060,(R u121 Z3037 121)⟩,⟨Z592,Z1527,Z2262,Z3322⟩,⟨Z936,Z1750,Z2547,Z3696⟩⟩,⟨⟨⟨Z139,Z4049,Z139,Z139⟩,(R u21 Z1144 21),(R u37 Z1961 37),(R Z2832 u53 53)⟩,⟨Z406,(R (R Z1340 u92 92) u122 122),(R u121 Z2106 121),(R u121 Z3150 121)⟩,⟨(R u14 Z685 14),Z1562,Z2325,Z3428⟩,⟨Z970,Z1773,(R Z2592 u122 122),Z3823⟩⟩,⟨⟨⟨Z161,Z4072,Z161,Z161⟩,Z1191,(R u101 Z1999 101),Z2862⟩,⟨Z501,(R u21 Z1449 21),(R Z2167 u122 122),Z3226⟩,⟨Z821,(R Z1605 u79 79),Z2390,Z3517⟩,⟨(R (R Z1012 u52 52) u148 148),Z1810,Z2644,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z3964 u15 15) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1066 85),Z1870,Z2766⟩,⟨⟨Z188,Z4125,Z188,Z188⟩,Z1226,Z2042,(R u121 Z2935 121)⟩,⟨Z548,Z1507,Z2218,(R u128 Z3305 128)⟩,⟨Z921,Z1723,(R u128 Z2467 128),Z3645⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4024,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1110 85),(R u101 Z1933 101),(R Z2803 u117 117)⟩,⟨⟨Z366,Z4153,Z366,Z366⟩,(R u121 Z1280 121),Z2064,(R u121 Z3041 121)⟩,⟨Z609,Z1539,Z2276,Z3327⟩,⟨Z944,Z1754,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3752⟩⟩,⟨⟨⟨Z149,Z4055,Z149,Z149⟩,(R u85 Z1159 85),(R u37 Z1972 37),Z2840⟩,⟨(R u65 Z434 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R (R (R Z2140 u10 10) u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z777,(R Z1576 u15 15),Z2366,Z3449⟩,⟨Z981,Z1785,Z2610,Z3866⟩⟩,⟨⟨⟨Z172,Z4103,Z172,Z172⟩,Z1197,Z2016,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R Z510 u78 78),(R u21 Z1461 21),Z2181,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z825 u78 78) u79 79),Z1620,(R Z2406 u15 15),Z3524⟩,⟨Z1016,(R Z1814 u97 97),Z2676,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3925,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1036 u92 92),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2685⟩,⟨⟨Z177,Z4110,Z177,Z177⟩,Z1203,Z2022,(R u128 Z2900 128)⟩,⟨Z521,(R u85 Z1482 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3251⟩,⟨Z895,Z1634,Z2420,Z3606⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3971 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1080 21),(R u101 Z1891 101),Z2771⟩,⟨⟨Z292,Z4133,Z292,Z292⟩,Z1235,Z2048,(R u121 Z2940 121)⟩,⟨(R Z564 u79 79),(R u14 Z1514 14),Z2250,(R u128 (R Z3313 u124 124) 128)⟩,⟨Z926,Z1728,Z2483,Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4033,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1130 21),(R u101 Z1938 101),Z2814⟩,⟨Z399,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u57 Z2080 57),(R u57 Z3117 57)⟩,⟨(R Z616 u92 92),(R Z1551 u78 78),(R u101 Z2304 101),Z3373⟩,⟨Z956,(R Z1760 u97 97),Z2579,Z3767⟩⟩,⟨⟨⟨Z154,Z4063,Z154,Z154⟩,(R u85 Z1170 85),(R u101 Z1986 101),Z2852⟩,⟨(R u65 Z447 65),Z1384,Z2147,Z3193⟩,⟨(R u14 Z792 14),Z1583,(R Z2379 u78 78),Z3496⟩,⟨(R Z988 u81 81),Z1797,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3931,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1040 u92 92),Z1845,(R Z2694 u124 124)⟩,⟨⟨Z181,Z4115,Z181,Z181⟩,Z1214,Z2028,(R u57 Z2923 57)⟩,⟨(R Z533 u15 15),(R u85 Z1493 85),Z2201,(R u128 Z3292 128)⟩,⟨Z899,(R u128 Z1642 128),(R Z2433 u79 79),Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3977 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1086 21),(R u37 Z1906 37),Z2790⟩,⟨⟨Z332,Z4140,Z332,Z332⟩,(R u57 Z1248 57),Z2054,(R u121 Z2944 121)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1518,Z2256,Z3318⟩,⟨(R Z930 u81 81),(R Z1735 u33 33),(R u121 Z2516 121),Z3690⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4042,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1141 21),Z1958,(R Z2827 u53 53)⟩,⟨Z403,(R (R Z1337 u92 92) u122 122),(R u121 Z2096 121),(R u121 Z3138 121)⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1557,(R u101 Z2316 101),Z3424⟩,⟨Z967,Z1770,(R Z2588 u122 122),Z3817⟩⟩,⟨⟨⟨Z158,Z4069,Z158,Z158⟩,Z1187,(R u101 Z1996 101),(R Z2856 u117 117)⟩,⟨Z495,(R Z1391 u92 92),Z2161,(R Z3209 u122 122)⟩,⟨Z796,Z1592,Z2385,Z3503⟩,⟨Z995,Z1801,Z2641,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3938,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1867,Z2753⟩,⟨⟨Z185,Z4122,Z185,Z185⟩,Z1221,Z2033,(R u57 Z2927 57)⟩,⟨Z542,(R u14 Z1503 14),Z2211,(R u128 Z3299 128)⟩,⟨(R Z906 u17 17),(R u128 Z1652 128),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4019,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1107 85),(R u37 Z1912 37),Z2797⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4147,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u121 Z1271 121),Z2061,(R u121 Z3038 121)⟩,⟨Z596,Z1530,Z2264,Z3323⟩,⟨Z941,Z1751,Z2548,Z3703⟩⟩,⟨⟨⟨Z141,Z4050,Z141,Z141⟩,(R Z1154 u151 151),(R u37 Z1969 37),Z2837⟩,⟨(R u1 Z417 1),Z1341,(R u121 Z2109 121),(R Z3155 u117 117)⟩,⟨(R (R (R u14 (R Z693 u10 10) 14) u46 46) u142 142),Z1566,Z2356,Z3430⟩,⟨Z971,Z1774,(R Z2593 u122 122),Z3824⟩⟩,⟨⟨⟨Z162,Z4075,Z162,Z162⟩,Z1192,(R u101 Z2000 101),Z2863⟩,⟨Z505,(R u21 Z1452 21),(R Z2168 u122 122),Z3231⟩,⟨Z822,Z1606,Z2394,Z3519⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1811,Z2645,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z3965 u15 15) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1873 37),Z2767⟩,⟨⟨Z190,Z4126,Z190,Z190⟩,Z1227,Z2043,(R u121 Z2936 121)⟩,⟨Z554,(R u14 Z1510 14),Z2219,(R u128 Z3306 128)⟩,⟨Z922,Z1724,(R u128 Z2471 128),Z3649⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4025,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1111 85),(R u101 Z1934 101),Z2806⟩,⟨⟨Z370,Z4163,Z370,Z370⟩,Z1288,(R u57 Z2067 57),Z3105⟩,⟨(R Z612 u92 92),Z1541,(R u37 Z2287 37),Z3328⟩,⟨Z945,Z1755,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3754⟩⟩,⟨⟨⟨Z150,Z4056,Z150,Z150⟩,(R u85 Z1166 85),(R u37 Z1973 37),Z2841⟩,⟨(R u65 Z437 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z788 14),(R Z1577 u15 15),Z2367,Z3488⟩,⟨Z982,(R Z1787 u33 33),Z2613,Z3868⟩⟩,⟨⟨⟨Z173,Z4104,Z173,Z173⟩,Z1199,Z2017,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z512,(R u21 Z1462 21),Z2183,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z826 u78 78) u79 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2408 u15 15),Z3525⟩,⟨Z1018,(R Z1817 u97 97),Z2677,(R (R Z3919 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3928,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1037 u92 92),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2686⟩,⟨⟨Z178,Z4112,Z178,Z178⟩,Z1205,Z2023,Z2901⟩,⟨Z522,(R u85 Z1487 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3252⟩,⟨Z896,(R u128 Z1636 128),Z2425,Z3608⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3972 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1081 21),(R u101 Z1895 101),(R Z2776 u53 53)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4134,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u57 Z1239 57),Z2049,(R u121 Z2941 121)⟩,⟨Z565,Z1515,Z2251,(R u128 (R Z3315 u124 124) 128)⟩,⟨Z927,Z1729,Z2488,Z3668⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4035,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1131 21),(R u101 Z1939 101),Z2815⟩,⟨Z400,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u57 Z2083 57),(R u57 Z3118 57)⟩,⟨(R Z617 u92 92),(R Z1552 u78 78),(R u101 Z2310 101),Z3378⟩,⟨(R Z957 u17 17),(R Z1761 u97 97),Z2580,Z3774⟩⟩,⟨⟨⟨Z155,Z4064,Z155,Z155⟩,(R u85 Z1171 85),(R u101 Z1987 101),(R Z2853 u117 117)⟩,⟨Z455,(R Z1388 u92 92),Z2150,(R u128 Z3199 128)⟩,⟨(R u14 Z793 14),Z1584,(R Z2381 u78 78),Z3498⟩,⟨Z989,Z1798,Z2630,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3932,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1041 u92 92),Z1846,(R Z2695 u124 124)⟩,⟨⟨Z182,Z4116,Z182,Z182⟩,Z1215,Z2029,(R u57 Z2924 57)⟩,⟨(R Z534 u15 15),Z1496,Z2203,(R u128 Z3293 128)⟩,⟨Z901,Z1646,Z2435,Z3633⟩⟩,⟨⟨⟨Z87,(R (R Z3979 u15 15) u79 79),Z87,Z87⟩,(R u85 Z1103 85),(R u37 Z1908 37),Z2791⟩,⟨⟨Z333,Z4141,Z333,Z333⟩,(R u57 Z1251 57),Z2055,(R (R u121 Z2945 121) u122 122)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u14 Z1519 14),Z2258,Z3319⟩,⟨(R Z932 u81 81),(R Z1737 u33 33),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3691⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4043,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1142 21),(R u37 Z1959 37),(R Z2829 u53 53)⟩,⟨Z404,(R (R Z1338 u92 92) u122 122),(R u121 Z2100 121),(R u121 Z3143 121)⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1558,(R u101 Z2317 101),Z3425⟩,⟨Z968,Z1771,(R Z2589 u122 122),Z3818⟩⟩,⟨⟨⟨Z159,Z4070,Z159,Z159⟩,Z1189,(R u101 Z1997 101),(R Z2858 u117 117)⟩,⟨Z499,(R Z1392 u92 92),(R Z2164 u122 122),Z3211⟩,⟨Z797,Z1597,Z2387,Z3505⟩,⟨Z1001,Z1808,Z2642,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3939,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1060 85),Z1868,Z2764⟩,⟨⟨Z186,Z4123,Z186,Z186⟩,Z1222,Z2034,(R u57 Z2928 57)⟩,⟨Z546,Z1504,Z2215,(R u128 Z3300 128)⟩,⟨(R Z908 u17 17),(R Z1653 u92 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3642⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4022,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1108 85),(R (R Z1931 u46 46) u166 166),Z2798⟩,⟨⟨Z353,Z4150,Z353,Z353⟩,(R u121 Z1274 121),Z2062,(R u121 Z3039 121)⟩,⟨Z600,Z1533,Z2267,Z3325⟩,⟨Z942,Z1752,Z2551,Z3706⟩⟩,⟨⟨⟨Z146,Z4053,Z146,Z146⟩,(R u85 Z1156 85),(R u37 Z1970 37),Z2838⟩,⟨(R u1 Z420 1),Z1355,Z2117,Z3158⟩,⟨(R (R (R u14 (R Z694 u10 10) 14) u46 46) u142 142),Z1571,Z2358,Z3445⟩,⟨Z972,Z1775,Z2594,Z3825⟩⟩,⟨⟨⟨Z163,Z4077,Z163,Z163⟩,Z1193,Z2009,Z2869⟩,⟨(R Z506 u78 78),(R u21 Z1456 21),(R Z2169 u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z823,Z1609,Z2399,Z3521⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z1812 u97 97),Z2646,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z3966 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1076,(R u37 Z1875 37),Z2768⟩,⟨⟨(R u14 Z262 14),Z4129,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1228,Z2044,(R u121 Z2937 121)⟩,⟨Z558,Z1511,Z2220,(R u128 Z3310 128)⟩,⟨Z923,Z1725,(R u128 Z2473 128),Z3651⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4026,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1112 85),(R u101 Z1935 101),Z2811⟩,⟨⟨Z371,Z4164,Z371,Z371⟩,Z1293,(R u57 Z2070 57),(R u57 Z3106 57)⟩,⟨Z613,Z1544,(R u37 Z2290 37),Z3351⟩,⟨Z946,Z1756,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3755⟩⟩,⟨⟨⟨Z151,Z4057,Z151,Z151⟩,(R u85 Z1167 85),(R u37 Z1974 37),Z2849⟩,⟨(R u65 Z440 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R (R Z2142 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u14 Z789 14),(R Z1578 u15 15),Z2369,Z3489⟩,⟨(R Z983 u81 81),(R Z1788 u33 33),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3895⟩⟩,⟨⟨⟨Z174,Z4105,Z174,Z174⟩,Z1200,Z2019,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z515,(R Z1470 u157 157),Z2185,(R u128 Z3245 128)⟩,⟨(R (R Z827 u78 78) u79 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2409,Z3545⟩,⟨Z1027,Z1818,Z2679,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3929,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1038,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2689⟩,⟨⟨Z179,Z4113,Z179,Z179⟩,Z1206,Z2025,(R u128 Z2903 128)⟩,⟨Z528,(R u85 Z1488 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3257⟩,⟨Z897,Z1640,(R Z2431 u79 79),Z3610⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3973 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1083 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2777 u53 53)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4137,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u57 Z1242 57),Z2050,(R u121 Z2942 121)⟩,⟨Z570,(R u14 Z1516 14),Z2253,(R u128 (R Z3316 u124 124) 128)⟩,⟨Z928,Z1732,(R u57 Z2490 57),Z3670⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4038,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1133 21),(R u101 Z1941 101),Z2823⟩,⟨Z401,Z1331,(R Z2086 u33 33),(R u121 Z3132 121)⟩,⟨(R (R Z644 u5 5) u15 15),Z1553,(R u101 Z2311 101),Z3380⟩,⟨(R Z959 u17 17),(R Z1763 u97 97),Z2583,Z3810⟩⟩,⟨⟨⟨Z156,Z4067,Z156,Z156⟩,Z1180,(R u101 Z1988 101),(R Z2854 u117 117)⟩,⟨Z488,(R Z1389 u92 92),Z2152,(R u128 Z3200 128)⟩,⟨Z794,Z1586,Z2382,Z3500⟩,⟨Z990,Z1799,Z2632,Z3903⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3933,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1044 21),Z1865,(R Z2698 u124 124)⟩,⟨⟨Z183,Z4117,Z183,Z183⟩,Z1216,Z2030,(R u57 Z2925 57)⟩,⟨(R Z538 u15 15),Z1500,Z2205,(R u128 Z3294 128)⟩,⟨Z903,(R u128 Z1647 128),Z2444,Z3635⟩⟩,⟨⟨⟨Z88,(R (R Z3980 u15 15) u79 79),Z88,Z88⟩,(R u85 Z1104 85),(R u37 Z1909 37),Z2792⟩,⟨⟨Z336,Z4144,Z336,Z336⟩,(R u121 Z1265 121),Z2056,(R u121 Z3036 121)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R u14 Z1520 14),Z2260,Z3321⟩,⟨(R Z934 u81 81),Z1749,Z2541,Z3694⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4046,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1143 21),(R u37 Z1960 37),(R Z2830 u53 53)⟩,⟨Z405,(R Z1339 u122 122),(R u121 Z2102 121),(R u121 Z3144 121)⟩,⟨(R u14 Z674 14),Z1560,(R u101 Z2322 101),Z3427⟩,⟨Z969,Z1772,(R Z2591 u122 122),Z3820⟩⟩,⟨⟨⟨Z160,Z4071,Z160,Z160⟩,Z1190,(R u101 Z1998 101),Z2859⟩,⟨Z500,Z1393,(R Z2166 u122 122),Z3225⟩,⟨Z820,(R Z1603 u79 79),Z2388,Z3506⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1809,Z2643,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z3963 u15 15) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1062 85),Z1869,Z2765⟩,⟨⟨Z187,Z4124,Z187,Z187⟩,Z1225,Z2035,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z547,(R u14 Z1506 14),Z2217,(R u128 Z3304 128)⟩,⟨Z920,Z1712,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3644⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4023,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1109 85),(R u101 Z1932 101),(R Z2802 u117 117)⟩,⟨⟨Z365,Z4152,Z365,Z365⟩,(R u121 Z1277 121),Z2063,(R u121 Z3040 121)⟩,⟨Z606,Z1537,(R Z2275 u124 124),Z3326⟩,⟨Z943,Z1753,Z2560,Z3750⟩⟩,⟨⟨⟨Z147,Z4054,Z147,Z147⟩,(R u85 Z1157 85),(R u37 Z1971 37),Z2839⟩,⟨(R u1 Z421 1),Z1358,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3167⟩,⟨(R (R (R u14 (R Z696 u10 10) 14) u46 46) u142 142),(R Z1574 u15 15),Z2361,Z3446⟩,⟨Z980,Z1782,Z2606,Z3854⟩⟩,⟨⟨⟨Z164,Z4078,Z164,Z164⟩,Z1195,Z2011,Z2875⟩,⟨(R Z507 u78 78),(R u21 Z1458 21),Z2170,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z824 u78 78) u79 79),Z1614,(R Z2404 u15 15),Z3522⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z1813 u97 97),Z2674,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z3969 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1077 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2769⟩,⟨⟨(R Z270 u5 5),Z4131,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1230,Z2045,(R u121 Z2938 121)⟩,⟨(R Z559 u79 79),(R u14 Z1512 14),Z2221,(R u128 (R Z3311 u124 124) 128)⟩,⟨Z924,Z1726,(R u128 Z2475 128),Z3661⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4030,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1128,(R u101 Z1936 101),Z2812⟩,⟨⟨Z372,Z4167,Z372,Z372⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2074 57),(R u57 Z3111 57)⟩,⟨(R Z614 u92 92),(R Z1549 u78 78),(R u37 Z2291 37),Z3352⟩,⟨Z953,Z1757,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3756⟩⟩,⟨⟨⟨Z152,Z4058,Z152,Z152⟩,(R u85 Z1168 85),(R Z1983 u167 167),Z2850⟩,⟨(R u65 Z441 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R (R (R Z2143 u10 10) u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u14 Z790 14),(R Z1579 u15 15),Z2372,Z3491⟩,⟨(R Z984 u81 81),(R Z1791 u33 33),(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨Z175,Z4106,Z175,Z175⟩,Z1201,Z2020,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z516,(R u85 Z1475 85),Z2188,(R u128 Z3246 128)⟩,⟨Z883,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2413,Z3546⟩,⟨Z1028,Z1825,Z2680,Z3923⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
