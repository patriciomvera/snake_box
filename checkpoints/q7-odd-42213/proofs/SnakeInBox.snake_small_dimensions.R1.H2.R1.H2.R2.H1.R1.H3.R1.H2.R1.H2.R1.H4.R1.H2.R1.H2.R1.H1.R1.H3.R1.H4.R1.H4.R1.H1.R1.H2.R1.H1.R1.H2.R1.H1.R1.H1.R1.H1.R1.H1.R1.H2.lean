import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139653412798566) (lf 57349) (lf 57349)) (lf 3288719399) (lf 7969930299079227113608) (lf 13429788193594314162220)) (node (lf 9961593105863934074886) (lf 12148170899) (lf 132505178595529) (lf 2056371)) (node (lf 10404369013426366930962) (lf 106115557073053) (lf 8255168603) (lf 3309861)) (node (lf 30239724216359) (lf 55531042054213) (lf 15101206689) (lf 1753174))) (node (node (lf 13221568645) (lf 16040452263) (lf 5167947789) (lf 62129856897103)) (node (lf 7674638256168252833928) (lf 846777897163571348) (lf 8855446076609906933904) (lf 17114816731)) (node (lf 1812127759) (lf 35738356211759) (lf 15101239453) (lf 3178821)) (node (lf 100617059360903) (lf 125907840311429) (lf 1062977070778040516) (lf 138548935098396))) (node (node (lf 11208302727) (lf 35737416572945) (lf 6375989319) (lf 140203773452463)) (node (lf 29139004465157) (lf 855785096552530086) (lf 5704925252) (lf 69827176546398)) (node (lf 10625756967207516209168) (lf 106115691372719) (lf 69825498701911) (lf 3342673)) (node (lf 101716168319113) (lf 12027736546106405347334) (lf 128108608413863) (lf 123157516910646))) (node (node (lf 110510650499207) (lf 132503030833297) (lf 53331750412361) (lf 132507192107241)) (node (lf 954862087519248516) (lf 549473243359494170) (lf 119311441649815) (lf 3252619)) (node (lf 10773132750418941878276) (lf 106115691421857) (lf 140202833862863) (lf 3309947)) (node (lf 1417261) (lf 1646665) (lf 132506789159081) (lf 139651399532616)))) (node (node (node (lf 1204357) (lf 4228243495) (lf 8560262142083443753096) (lf 132507057823917)) (node (lf 1187857) (lf 837769598330101906) (lf 132505178595473) (lf 137454121795762)) (node (lf 119859250946194) (lf 139100905971885) (lf 2056411) (lf 3309863)) (node (lf 56627600613383) (lf 46734412128261) (lf 194620404039779) (lf 1966192))) (node (node (lf 13221666949) (lf 1450033) (lf 15906513101) (lf 69826438291535)) (node (lf 3422740499) (lf 1499191) (lf 6107603027) (lf 2072701)) (node (lf 6375858191) (lf 69823350956079) (lf 16980287693) (lf 3162439)) (node (lf 1035923583082487942) (lf 1026937276964839556) (lf 1062977070777794724) (lf 138549740404776))) (node (node (lf 13355835527) (lf 91882494582086001678942224) (lf 7449731087) (lf 1080995317645164718)) (node (lf 10182836931262867980292) (lf 855784546461073558) (lf 117112149942421) (lf 140204578824415)) (node (lf 123708011454609) (lf 140200551833775) (lf 8523620447) (lf 3309923)) (node (lf 8560081976655523119240) (lf 113812943986823) (lf 1044962122311188646) (lf 138550679928886))) (node (node (lf 110512261111941) (lf 132504104607889) (lf 53331750395977) (lf 1085498367919390896)) (node (lf 47832446984211) (lf 16845889723) (lf 999917878962176150) (lf 3178761)) (node (lf 95119098552453) (lf 106115557105825) (lf 1843297) (lf 92368640737296)) (node (lf 486415151055273996) (lf 44535120437257) (lf 1080992018976014504) (lf 138552693194836)))) (node (node (node (lf 1409359877) (lf 7449600047) (lf 1695949) (lf 139104127590605)) (node (lf 2951695233922430500872) (lf 3557179412) (lf 132506252353741) (lf 8389615675)) (node (lf 6936696433977169445004) (lf 9298023808194401697948) (lf 15101288661) (lf 3244331)) (node (lf 10847144907794660253702) (lf 11953940565911115702276) (lf 59930162520133) (lf 105563585773596))) (node (node (lf 1543577607) (lf 35737416622097) (lf 13758931085) (lf 13503584176538181550126)) (node (lf 10403111059) (lf 34088551858198) (lf 14430150867) (lf 8389607532)) (node (lf 6509830173) (lf 8523341883) (lf 1008926177527169180) (lf 3342663)) (node (lf 22542605918217) (lf 56630687899719) (lf 56631493189671) (lf 123157382692916))) (node (node (lf 7305658333200028598407) (lf 106114751783057) (lf 14027448463) (lf 62129856946257)) (node (lf 117110136283283) (lf 106115288703145) (lf 1761367) (lf 140204511707326)) (node (lf 1351717) (lf 1581121) (lf 69825364418639) (lf 3309933)) (node (lf 385069) (lf 127008023109831) (lf 128108608659657) (lf 123158187999296))) (node (node (lf 42333143965709) (lf 3691421747) (lf 53331750395921) (lf 1007699)) (node (lf 47832446984199) (lf 106115557187765) (lf 123709622509781) (lf 3244303)) (node (lf 125905424130181) (lf 869299194305118368) (lf 6510329888) (lf 131951059927056)) (node (lf 12684992677) (lf 43985364615176) (lf 62129722662957) (lf 126458199326806)))) (node (node (node (lf 4630814725) (lf 11879702671) (lf 1679437) (lf 1135039063399170220)) (node (lf 7674566190327676371080) (lf 103916265447589) (lf 123709085524113) (lf 13946306041455445753914)) (node (lf 2214780943) (lf 1564735) (lf 14698586269) (lf 3244337)) (node (lf 127005338443943) (lf 125908377215173) (lf 55531914428452) (lf 123155772080156))) (node (node (lf 4764917767) (lf 26941055115281) (lf 1695823) (lf 140203907735759)) (node (lf 1220629) (lf 105015777091751) (lf 14430134419) (lf 16980484285)) (node (lf 35736342732817) (lf 8523341871) (lf 53332690034775) (lf 3293515)) (node (lf 26391030841352) (lf 47834057990151) (lf 56631426072614) (lf 105565330604086))) (node (node (lf 40134926016521) (lf 97318390276241) (lf 16040845519) (lf 62129789829200)) (node (lf 117110136283269) (lf 1531963) (lf 51682885648406) (lf 3162371)) (node (lf 55528894308389) (lf 4362584096) (lf 123710025195735) (lf 3342703)) (node (lf 1433773) (lf 963883583378350214) (lf 128108608430249) (lf 117661166649416))) (node (node (lf 95118293082253) (lf 3691405331) (lf 62128917192721) (lf 679987)) (node (lf 117657878806662) (lf 139100906021045) (lf 119311374647496) (lf 3244315)) (node (lf 810742502202318980) (lf 1613893) (lf 15101321377) (lf 1490998)) (node (lf 15906349229) (lf 119310502125705) (lf 68726792429645) (lf 131956428636256))))) (node (node (node (node (node (lf 155655) (lf 138554572243056) (lf 155655) (lf 155655)) (lf 4228259887) (lf 8560226109437932765320) (lf 13429788191944442740780)) (node (lf 113811198713999) (lf 12550856883) (lf 114912858284177) (lf 1859795)) (node (lf 120409073885339) (lf 139101174472877) (lf 8255135771) (lf 3326245)) (node (lf 56628003282983) (lf 46734143692805) (lf 1013431976446263456) (lf 1835104))) (node (node (lf 11074117765) (lf 16040583343) (lf 486432745389064204) (lf 62129856897071)) (node (lf 1204243) (lf 828761849185206420) (lf 8855446076609772716176) (lf 17114816699)) (node (lf 4228079639) (lf 4362592311) (lf 16980385997) (lf 3227973)) (node (lf 127005875364007) (lf 125908377182341) (lf 1062977070778040484) (lf 139648446742556))) (node (node (lf 13355786375) (lf 62126769446953) (lf 7449731143) (lf 131407143362735)) (node (lf 46731190509573) (lf 855785096552530070) (lf 5704925204) (lf 69827176546366)) (node (lf 106113677893777) (lf 140200686117047) (lf 6510338135) (lf 3318163)) (node (lf 128105521160329) (lf 12027736550504854511622) (lf 131407143297191) (lf 125356540198966))) (node (node (lf 110512261111943) (lf 106114751733905) (lf 62127843434569) (lf 1085498367919587536)) (node (lf 1237015) (lf 12819341499) (lf 118211661586583) (lf 3293443)) (node (lf 10773348923201055662084) (lf 106115691389089) (lf 140202699612375) (lf 3342715)) (node (lf 3288703013) (lf 44535120453701) (lf 1080992019110461640) (lf 117661971955796)))) (node (node (node (lf 1204359) (lf 3154436111) (lf 647245) (lf 139104396091597)) (node (lf 26940249612297) (lf 1482805) (lf 123709085556937) (lf 2056315)) (node (lf 1286173) (lf 139100905971869) (lf 1794203) (lf 3326247)) (node (lf 56628540203047) (lf 55531042021381) (lf 15504023779) (lf 2064508))) (node (node (lf 13221798021) (lf 35737416622121) (lf 14027432077) (lf 69826438291503)) (node (lf 10134659219) (lf 34638307680295) (lf 5704933395) (lf 8389607532)) (node (lf 423372451980984334) (lf 8523358271) (lf 14295867549) (lf 3211591)) (node (lf 1035927981531652230) (lf 1630279) (lf 1892455) (lf 139649252048936))) (node (node (lf 11208417415) (lf 91882494649641645491191824) (lf 4058707078566841466894) (lf 1144046262788145326)) (node (lf 10182981046450943836164) (lf 106115288719541) (lf 14564368533) (lf 140204578824383)) (node (lf 105563922071696) (lf 864796144299327662) (lf 69825364451415) (lf 3342691)) (node (lf 8560118005452542083208) (lf 127008023060679) (lf 1071984270166769830) (lf 109964048269376))) (node (node (lf 110512261177481) (lf 8855301943827497320616) (lf 62127843418185) (lf 1085498367650955440)) (node (lf 3691175943) (lf 12550824091) (lf 972895731106496662) (lf 3211529)) (node (lf 125905692598437) (lf 106115288670369) (lf 53332689952801) (lf 117657408552976)) (node (lf 11879686309) (lf 43985364631620) (lf 1941613) (lf 139652204838996)))) (node (node (node (lf 4630585349) (lf 4058562945784431820814) (lf 1794253) (lf 139104127590573)) (node (lf 2951695242168969052172) (lf 29140413874196) (lf 123709085556881) (lf 8523833435)) (node (lf 2214813719) (lf 9298023808194401632412) (lf 16980386011) (lf 3309867)) (node (lf 10847144912193109417990) (lf 117111747322053) (lf 59930162274341) (lf 109961632350236))) (node (node (lf 2617319431) (lf 62126769446959) (lf 1941709) (lf 140203907735783)) (node (lf 14161207443) (lf 30239925518358) (lf 14698586323) (lf 1024108)) (node (lf 4362346513) (lf 4228309039) (lf 1135030266031079580) (lf 3162443)) (node (lf 26940786647049) (lf 47833655336967) (lf 61029808136231) (lf 131953475846196))) (node (node (lf 1122313) (lf 132504104607919) (lf 14966972615) (lf 62129856946225)) (node (lf 99516339626117) (lf 101717040857256) (lf 52232641470487) (lf 140204511576254)) (node (lf 29140078370853) (lf 35738356162593) (lf 6376054863) (lf 3342701)) (node (lf 483373) (lf 118211393151111) (lf 128108608659625) (lf 125357211287616))) (node (node (lf 9887797121271134789636) (lf 3959857203) (lf 62128917192777) (lf 1007667)) (node (lf 118209782145171) (lf 106115557187741) (lf 119311441764553) (lf 3178773)) (node (lf 125906229502117) (lf 869299194305052832) (lf 53332622835744) (lf 1277980)) (node (lf 11611185293) (lf 114912455614661) (lf 68727060930637) (lf 131955757547606)))) (node (node (node (lf 9463472261) (lf 16040468655) (lf 5436448837) (lf 1135037413527748780)) (node (lf 7674638247921714299016) (lf 103916265447573) (lf 132505178546321) (lf 17114833147)) (node (lf 4228128791) (lf 35738356244535) (lf 16980336797) (lf 3309875)) (node (lf 100616656707719) (lf 117111478853765) (lf 130307766132933) (lf 125354795368476))) (node (node (lf 4765048839) (lf 62125695672361) (lf 5436465223) (lf 140203907735727)) (node (lf 29139004465171) (lf 105015777091735) (lf 14698569875) (lf 139105000063164)) (node (lf 53328528777233) (lf 96114251527134608856891438) (lf 69825498701915) (lf 3342667)) (node (lf 26391030824968) (lf 56630151012359) (lf 60480052314150) (lf 109963377180726))) (node (node (lf 9740061023700435124228) (lf 132503030833321) (lf 16040714383) (lf 62129789829168)) (node (lf 810733704834072708) (lf 4228341787) (lf 47834259308566) (lf 3187075)) (node (lf 55528088969221) (lf 35738289045536) (lf 140202833862875) (lf 3252619)) (node (lf 1532077) (lf 1035941177416278150) (lf 132506789388489) (lf 123158724870216))) (node (node (lf 112710479126669) (lf 11289668611578937106450) (lf 101553901283135817486237712) (lf 67076786634802)) (node (lf 1269787) (lf 106115557138605) (lf 123159866687688) (lf 3244321)) (node (lf 1026915284316102788) (lf 46734412161093) (lf 123710025179297) (lf 1572928)) (node (lf 15906218125) (lf 128106595147913) (lf 68726792429613) (lf 126459138850916))))) (node (node (node (node (node (lf 141838207991812) (lf 139654083887216) (lf 141838207991812) (lf 141838207991812)) (lf 3288719375) (lf 8560262138234951729288) (lf 139104396091621)) (node (lf 95667176464518) (lf 12282388627) (lf 132506252353743) (lf 1859763)) (node (lf 119857237680274) (lf 139101174472861) (lf 549490837693284378) (lf 3211559)) (node (lf 30239321546759) (lf 55530236715013) (lf 1859683) (lf 1867876))) (node (node (lf 13221601413) (lf 16040452239) (lf 14027432133) (lf 69826572574799)) (node (lf 1543675923) (lf 846776247694688404) (lf 1728595) (lf 16846119099)) (node (lf 4228046863) (lf 69823350956087) (lf 15101173917) (lf 3293509)) (node (lf 127005875298439) (lf 954875284611965060) (lf 1044961022799544484) (lf 100066832859176))) (node (node (lf 10134610055) (lf 62125695639569) (lf 5302181903) (lf 140203773255855)) (node (lf 46732801187861) (lf 828762948696850582) (lf 46734747664404) (lf 69827176415294)) (node (lf 123705863938193) (lf 140200686117039) (lf 69825498701903) (lf 3162467)) (node (lf 6789194545579406164104) (lf 118211393167559) (lf 1071984270166999238) (lf 126456051843126))) (node (node (lf 92918464454789) (lf 132504104607913) (lf 62128917192783) (lf 1085498367919587504)) (node (lf 3691175955) (lf 12685107379) (lf 122609976533143) (lf 3326211)) (node (lf 10773348927599370608644) (lf 106115691323553) (lf 140202699579599) (lf 1179664)) (node (lf 7315267629) (lf 40136939708425) (lf 1049465172316979368) (lf 123159530176596)))) (node (node (node (lf 9798992004) (lf 7449468967) (lf 745549) (lf 139104396091565)) (node (lf 44533509398537) (lf 29140480991253) (lf 132505178579145) (lf 8523849851)) (node (lf 17594132414476) (lf 139100905906333) (lf 14698569883) (lf 3162411)) (node (lf 56628540137479) (lf 11953868503918762827780) (lf 15436906723) (lf 2080894))) (node (node (lf 7231862348606289805445) (lf 26941189333009) (lf 1679557) (lf 13503521126143398363182)) (node (lf 12013707411) (lf 34638307581975) (lf 6107619411) (lf 8389607532)) (node (lf 1318945) (lf 4228341815) (lf 16980287645) (lf 3227975)) (node (lf 1384489) (lf 47834058006599) (lf 61029808365639) (lf 100067638165556))) (node (node (lf 13355901063) (lf 106114751783081) (lf 14027448519) (lf 1144045712428351662)) (node (lf 99516339626131) (lf 101717107974313) (lf 14295802005) (lf 140203773386943)) (node (lf 123156108116112) (lf 1144019871287689390) (lf 6376087639) (lf 3178861)) (node (lf 8560118009301034123400) (lf 118210990497927) (lf 1071983720075411622) (lf 116561118134336))) (node (node (lf 900799099506311300) (lf 8855234388183685070992) (lf 44535388905489) (lf 1085497268139327664)) (node (lf 5838659591) (lf 16845856923) (lf 999917878962077846) (lf 3326217)) (node (lf 99517145063557) (lf 7121298999747529801888) (lf 6510329936) (lf 123154966773776)) (node (lf 12685025453) (lf 40136872591368) (lf 68727060930661) (lf 123159664394326)))) (node (node (node (lf 2483200005) (lf 11879702695) (lf 1794255) (lf 130307497500845)) (node (lf 2951695242168969035784) (lf 3557064724) (lf 132505178579089) (lf 8523833403)) (node (lf 4228128795) (lf 9298010295745849426076) (lf 15101288605) (lf 3326251)) (node (lf 100617059377319) (lf 125907840344261) (lf 59380406698052) (lf 116558702215196))) (node (node (lf 4764803079) (lf 62125695688721) (lf 1679501) (lf 132507192058063)) (node (lf 14161240211) (lf 34088551759894) (lf 14295916691) (lf 16980599021)) (node (lf 6509830161) (lf 69823216672815) (lf 1135026967093543068) (lf 3195211)) (node (lf 26391030841380) (lf 56629748359175) (lf 60480052543558) (lf 138550545711156))) (node (node (lf 40134925950983) (lf 132503030849681) (lf 16040714439) (lf 62129856716849)) (node (lf 117108525670533) (lf 105565532897448) (lf 52232641372183) (lf 140203706269886)) (node (lf 55528357437477) (lf 35738289045536) (lf 8523604055) (lf 3211631)) (node (lf 483375) (lf 127007486173319) (lf 132506789404873) (lf 126456722931776))) (node (node (lf 86321394720901) (lf 3557187603) (lf 53331750363153) (lf 811091)) (node (lf 118209782145159) (lf 139101174472891) (lf 123709622509769) (lf 3227925)) (node (lf 125905692565637) (lf 869299194036617376) (lf 6510215200) (lf 1376296)) (node (lf 15906218149) (lf 128106595147973) (lf 68727060930605) (lf 138552827412566)))) (node (node (node (lf 10000343173) (lf 12819226791) (lf 7315529805) (lf 1957999)) (node (lf 7674638256168252850316) (lf 101716973625493) (lf 132506252353681) (lf 16980599003)) (node (lf 6375612439) (lf 4362592315) (lf 15101239501) (lf 3244351)) (node (lf 127005875314855) (lf 125907571875973) (lf 130307766132901) (lf 126454307012636))) (node (node (lf 9597689991) (lf 35737416605713) (lf 6376005711) (lf 132507191861423)) (node (lf 46731190509587) (lf 101717107859607) (lf 981902380739747986) (lf 2089087)) (node (lf 53330676293661) (lf 106115691405495) (lf 6510338139) (lf 3178833)) (node (lf 101716705222823) (lf 56630687883271) (lf 131407277777095) (lf 116560447045686))) (node (node (lf 9740205138888510980100) (lf 106114751766673) (lf 8781650092566125265038) (lf 62129789599792)) (node (lf 954848892909928580) (lf 8254906427) (lf 51682885550102) (lf 3195139)) (node (lf 55528894341157) (lf 4362469408) (lf 123710025162959) (lf 3187075)) (node (lf 1532079) (lf 1035945575462789254) (lf 132506789388457) (lf 131954818023496))) (node (node (lf 918828892453707908) (lf 12282405043) (lf 101553901350691461298487312) (lf 2056419)) (node (lf 3959660571) (lf 106115557138589) (lf 123159866671304) (lf 3178789)) (node (lf 1026919682631049348) (lf 55530505183301) (lf 15101272273) (lf 1638472)) (node (lf 8707709976289488437388) (lf 119310502109321) (lf 68726792233005) (lf 138553766936676))))) (node (node (node (node (node (lf 1106053) (lf 139654889193596) (lf 1106053) (lf 1106053)) (lf 7449485359) (lf 8560262142083443769480) (lf 132507057823949)) (node (lf 113261375774854) (lf 12550824083) (lf 123709085573265) (lf 1728691)) (node (lf 119859250954395) (lf 103915996946589) (lf 1827035) (lf 3227943)) (node (lf 56628540153895) (lf 55531042086981) (lf 6913040483) (lf 1884262))) (node (node (lf 11074183301) (lf 8781505959783715618958) (lf 1712333) (lf 69826572574767)) (node (lf 3422724115) (lf 846777897163456660) (lf 5839167571) (lf 1144052860663316666)) (node (lf 6375858199) (lf 4362592303) (lf 16980385949) (lf 3342661)) (node (lf 819750800968704134) (lf 1026932878649892996) (lf 1062975421309026468) (lf 105564391079976))) (node (node (lf 11208351879) (lf 62126769446929) (lf 7449862223) (lf 1144046262788341966)) (node (lf 46732801122309) (lf 855785096552431766) (lf 5704810516) (lf 69826371108926)) (node (lf 123708011454621) (lf 140200551866551) (lf 6510338127) (lf 3228003)) (node (lf 8560118009301034123428) (lf 127007486189767) (lf 1071984270166999206) (lf 131953610063926))) (node (node (lf 110510650499205) (lf 132503030800529) (lf 53331750412305) (lf 8892402629997261095088)) (node (lf 5838659603) (lf 16845873339) (lf 999917878962176198) (lf 3350935)) (node (lf 99517413531813) (lf 106115557171361) (lf 1008928926708973774) (lf 85771570872336)) (node (lf 7315234853) (lf 44535120453641) (lf 1080992019110232232) (lf 131955623329876)))) (node (node (node (lf 1089541) (lf 4228243471) (lf 181425459019852) (lf 132507057627309)) (node (lf 2951623176328392572936) (lf 3557179428) (lf 114912724066449) (lf 8389615707)) (node (lf 10805813397) (lf 7084401006900703232156) (lf 16846119067) (lf 3195179)) (node (lf 10846928735012546469894) (lf 11953940561512800755716) (lf 1876069) (lf 100066027552796))) (node (node (lf 1105927) (lf 62125695688745) (lf 15906480325) (lf 13503584177088541343790)) (node (lf 14161191059) (lf 34088551858214) (lf 5839151123) (lf 1024122)) (node (lf 4362346525) (lf 69823216705591) (lf 16980222109) (lf 3293511)) (node (lf 26940786663461) (lf 56630151028807) (lf 61029808365607) (lf 105565196386356))) (node (node (lf 13356032135) (lf 132503030849705) (lf 16040730831) (lf 1974385)) (node (lf 117108525670547) (lf 106115288719529) (lf 972894631594852500) (lf 140204511707358)) (node (lf 123158188531868) (lf 1144019321196298414) (lf 8523604059) (lf 3244397)) (node (lf 8560118009301034107016) (lf 127007083520135) (lf 132506789404901) (lf 117660629778496))) (node (node (lf 900812293645844612) (lf 1466419) (lf 62128917192781) (lf 1007715)) (node (lf 5838921751) (lf 9224227824150620029082) (lf 999917328870719638) (lf 3244301)) (node (lf 125906229469349) (lf 869299194305118384) (lf 53332622835744) (lf 125353990062096)) (node (lf 15906250925) (lf 43985364631560) (lf 62129722662989) (lf 125358687682646)))) (node (node (node (lf 4630683653) (lf 12819243183) (lf 14631420108) (lf 1080994217999302828)) (node (lf 6493974569610265067656) (lf 101716973740181) (lf 132506252353737) (lf 8255135803)) (node (lf 6375612443) (lf 9298023808193998979228) (lf 16980336853) (lf 3178801)) (node (lf 96218610196615) (lf 112713432342661) (lf 59380406698020) (lf 117658213859356))) (node (node (lf 2617434119) (lf 35737416605737) (lf 15906480269) (lf 132507192058031)) (node (lf 7748434236364146507923) (lf 279253416822489110) (lf 14698602707) (lf 139105067180221)) (node (lf 6510092321) (lf 8523341879) (lf 1826911) (lf 3244363)) (node (lf 22542538801160) (lf 56630687948871) (lf 60480052543526) (lf 139650057355316))) (node (node (lf 40134925950981) (lf 106114751766697) (lf 13893165199) (lf 62129722499121)) (node (lf 117110136348821) (lf 105565532881064) (lf 51682885648454) (lf 1148555359906676926)) (node (lf 29139809902597) (lf 4362584112) (lf 8523604047) (lf 3309935)) (node (lf 163831125229612) (lf 127008023044231) (lf 132506789404841) (lf 138551351017536))) (node (node (lf 95117487743109) (lf 3959873587) (lf 62127843385361) (lf 811059)) (node (lf 100065692762246) (lf 103916399665309) (lf 123709622493385) (lf 3326229)) (node (lf 125906229436549) (lf 869298094524989600) (lf 15101321433) (lf 1474612)) (node (lf 12684992653) (lf 119311039013063) (lf 62129722466349) (lf 125359358771296)))) (node (node (node (lf 11074084997) (lf 11745419407) (lf 7315497029) (lf 69826572574823)) (node (lf 7674638256168252850312) (lf 846777897163571364) (lf 8855446076609906966728) (lf 16980598971)) (node (lf 6375858209) (lf 69823350956091) (lf 16980386005) (lf 3350935)) (node (lf 127004935774343) (lf 125908377247941) (lf 128108474179749) (lf 131951865233436))) (node (node (lf 10134560903) (lf 62126769446957) (lf 7449747535) (lf 140203773452495)) (node (lf 46732801122323) (lf 105015642742935) (lf 1744981) (lf 69826438225983)) (node (lf 53330676293649) (lf 140200686117051) (lf 53332690001999) (lf 3293521)) (node (lf 97318121824393) (lf 12027664488512367419398) (lf 131407277777063) (lf 117659958689846))) (node (node (lf 92918464454791) (lf 132504104607917) (lf 1712209) (lf 62129655382064)) (node (lf 954862087519248530) (lf 8254873627) (lf 122610110881943) (lf 3227907)) (node (lf 55528894275589) (lf 106115691421873) (lf 140202833862871) (lf 3219847)) (node (lf 12483674284) (lf 1035945575865442438) (lf 128108474212521) (lf 138551887888456))) (node (node (lf 3154255887) (lf 12550840499) (lf 123709085573321) (lf 2056403)) (node (lf 6107144219) (lf 139101174472885) (lf 1794139) (lf 3227941)) (node (lf 1368103) (lf 42336097181701) (lf 15101272225) (lf 1736788)) (node (lf 1433647) (lf 8560262142083443769540) (lf 13429734148748914294828) (lf 138553901154406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x4bc404c32306b1 0x20361d884d69017 0xa9a407c27d0585 0x1b12408c0d302da) (w 0x205619b88138d1a 0x44240bc4a709b1 0x130240cc1f103e6 0x2076355881b8ce2)) (q (w 0xcfe19f834503bd 0x139a40fc6710d89 0x19dc15948218aca 0xec426e48238b72) (w 0x209e2a48814904b 0x1b0a414c6850b8d 0x19fc367482b8c3e 0x20be33982b0905b))) (q (q (w 0x19e426c48318d8a 0x20d613882b09067 0x129c261483781de 0x20ee34686ae9073) (w 0x13b241ec0ef09b5 0x133a41fc55d078a 0x16d2420c0d90736 0x19d42cc48438b0e)) (q (w 0x1dd4167877a908b 0x6742e448478ef2 0x1722425c3cb1093 0x212c3ba484d8796) (w 0x1de43c387810efa 0x1e1c3be87750bb2 0x213e1e584ea9097 0xa4a428c68d0d81)))) (q (q (q (w 0x19c4360485384e2 0x1dea42bc4d710ab 0x1b0a42cc77505a2 0x1a6c35d485b8d1a) (w 0x217e1e684ec90bb 0x217a430c3250d89 0x1a7c177485f8abe 0x219612b81de90c7)) (q (w 0x83e107820b055d 0xd6a433c26506ed 0x1a2c36248698632 0x1c4c3a1873890d7) (w 0x77a436c1d7081e 0xa04150486f8c76 0x215a439c0d110e3 0x32222c4450892))) (q (q (w 0x59c1534449879a 0x75c373871490af 0x21d625384c48e2b 0x77a43bc6770b31) (w 0xa14006487983d6 0x21f60ce85ca90f7 0x77a43fc30b0541 0x17b43c24881868e)) (q (w 0x221634986c49107 0xb12443c6050cc5 0x19e426248898d0e 0x1c4e38981d69117) (w 0x1932446c61f0d8d 0x207c26c488f88aa 0x21fe13e887e9123 0x224e2f082650399))))) (q (q (q (q (w 0x1a2244ac5ed0d65 0x1d404b48978a12 0x226e33f86d69133 0x169244ec325055d) (w 0x1a94344489f8732 0x228e33c82909143 0xd6a452c37907d5 0x1a6c36748a78656)) (q (w 0x22ae02c87649153 0x1c44456c75b0dbd 0x7d430c48af800a 0x77a458c5a10b4a) (w 0x1cda459c2f90612 0x22b62078005115a 0xa3a45ac3a31161 0x1d6c39b48b784e2))) (q (q (w 0x22ee33785969173 0x168245ec54109ad 0x18442d148bf8c22 0x230e13882ae9183) (w 0x1b92462c07b0131 0xa0405b46e58dce 0x231e33a85948dcf 0xa0c34448c98982)) (q (w 0x21c606688709197 0x77a466c1590369 0x1a3435548cf8506 0x234e34e868891a3) (w 0x166246ac0c50985 0xcf41b848d782b2 0x1f4c1c087ca91b3 0x19ac0f7866291b7)))) (q (q (q (w 0x237e331861b11bb 0x1ab2470c6a303bd 0x11e42b948e38bea 0x239e1c084c091cb) (w 0x12474c5eb0d55 0xdba36fc6e10dbe 0x130a370c21d042a 0x23b614988eb8cf2)) (q (w 0x199433584290c35 0x23c625b88a091df 0x1eea479c7150eb1 0x1aaa47ac7c30702) (w 0x9f414f48f7883e 0x23ee0cc81de91f3 0x75a47ec47307dd 0x5cc47c48af915e))) (q (q (w 0x1abc339829091ff 0x240e23983ea9203 0xaba388c71103ad 0xc6436b49058cee) (w 0x130c33886aa920f 0x242e33785949213 0x77a39bc737081d 0xbdc0ef490d85e2)) (q (w 0x19c4357490f860e 0x1b5a489c4c11223 0x18542d149158a6e 0x24664458292922f) (w 0xa8248dc01f00dd 0x184c2d1491d83e2 0x248633986c4923f 0x1b6636d86d90009)))))) (q (q (q (q (q (w 0x245236dc0e309b9 0x14dc2b849158d16 0x249614182ee9247 0x1b42493c3230569) (w 0xc6415a49298d36 0x24b613882b29257 0x136a497c3a30b49 0xb9c18949318cf2)) (q (w 0x17b4355493383f2 0x24de03c809c926b 0x1a2249cc6730d5d 0x1e9a49dc4b5050a) (w 0xa423d3c7b9033a 0xc8c461493d818a 0x25060988570927f 0x1a224a1c4b109d1))) (q (q (w 0x135a175c2ed05d6 0xbec48642ed8ce2 0xc440ed8316921b 0xc5e25884ce8623) (w 0x25162aa832b0d89 0x251e33584290cc9 0x16d24a4c21f010d 0x253626d894b8cea)) (q (w 0xdd41b882511219 0xddc12e833e929f 0x7ac14f495186e2 0x254e0f786bb0d02) (w 0x21b24aac61f0d81 0x7f207ec0fd01fe 0x77a4abc25f0cc2 0x3e24acc33d0682)))) (q (q (q (w 0x77a4adc009000e 0x7b4136495d8c82 0x257e1ba83710436 0x139a4b0c55d09cd) (w 0x13aa4b1c4b70ab2 0x259e07989658972 0x25a61a1855f0da5 0x25ae179830103bd)) (q (w 0x16da4b6c3790b4d 0x5ec14f496f8b0e 0xdda4b8c1db04fe 0x13c1624973828e) (w 0x11543254975809a 0x18a4315886c92ef 0x25ee33a85b892f3 0x20524bec58b0b8d))) (q (q (w 0x94c1ba497f8aaa 0xddc1a0896a9303 0x25ac46c498386ea 0x260c12f825303be) (w 0x261633785b491b3 0x160a4c3c5fb0d61 0x17324c4c4850aba 0x11dc1f8498b8756)) (q (w 0xdd24c7c059131b 0x7bc1bb4991842a 0x1aec219857f0c2e 0xd0412f81de9327) (w 0x26561b88377067a 0x16e24cbc1a30581 0x16d24ccc5870762 0x25ec26d499b8c3a))))) (q (q (q (q (w 0x267e19e81de933b 0xb024d0c5551025 0x13c44a149a38686 0x7400f82a69287) (w 0xec44bd84d6934b 0xafc02581a692f7 0x181435d49a7843a 0x26ae1d884da9353)) (q (w 0x172243cc21710f1 0x9fc43c49ad8086 0x21e61bb82a1054e 0x205a4d7c61f10a1) (w 0x19f436849b18aaa 0x26d6342829e9367 0x1b424dbc6850545 0x125c33549b98436))) (q (q (w 0x1b9400249bb8bb6 0x26f62af84ec8dcb 0xfc24dfc1ef0b4d 0x94c48649c180b2) (w 0x271623b865e9387 0x26461a089910581 0x24324e3c1a50589 0xddc1ba89c98682)) (q (w 0x27361d885ba9397 0x22021a6c2e30699 0x5dc15148818692 0x274611082c0939f) (w 0x274e34d83490da2 0x9f4407821d0589 0xd36407834d13ab 0xa8a4ebc3cf080d)))) (q (q (q (w 0x157c274491d923a 0x5fc18c82c693b3 0x277630f865a93b7 0x1dc24efc61d0dad) (w 0xb023b8c2430482 0x161c2dc49e18632 0x2796346894493c7 0xd3613e834d0541)) (q (w 0x279e3b282450f11 0x22ca4f4c343101d 0x1b424e9c27d13a6 0x1c06e49eb91c2) (w 0x11dc3b249ed8016 0x181c1ca85a093df 0xc0c17a81de93e3 0x7640ee831493e7))) (q (q (w 0x27cc10d892893eb 0x27e634086d093ef 0x168a4fdc58b0b89 0x18ec47049fd83de) (w 0x1b4a4ffc6d50da6 0x19cc34582b10632 0x103c45c87229403 0x17b42f988b9871e)) (q (w 0x272c4e189949407 0xbec12f83769387 0x281633e85a69397 0x21e617f887906e1) (w 0x7ce01181f302f5 0x20fa4a4c0471291 0x1adc499483f89ea 0x27a616589e89267))))))) (q (q (q (q (q (q (w 0x249a42fc4f510bd 0xc244a9492781de 0x11162a8844492a7 0x12371c6e30009) (w 0x1c340eb40058dba 0x75e38781d68dbb 0x103a13dc71b04f5 0x1cd4207470d8e66)) (q (w 0x1c6e39c840e8e1f 0x1622207c73b081d 0x1d2c2c447338e8e 0x1ce63a485888e6b) (w 0x1a622c4c7450b11 0x1d8434c473b8ec6 0x1ca63ae87288d33 0x1c3236ec75d0db9))) (q (q (w 0x1d742c4470d8eba 0x163af80048b13 0x1c3a0ebc75f03ad 0x1d6c37a470f8ebe) (w 0x1bfe3ad86fe8deb 0x1c8a383c75b0e0d 0x1d6c39647238eb6 0x1cce3ad87328e5b)) (q (w 0x1cba392c7430e49 0x1d0c39f472f8e86 0x1b8e3a186e28e7f 0x1c0a38dc7430e35) (w 0x1c7c38547038e3e 0x1bb638f86ec8e17 0x27da37bc71f0ded 0x17ac2d3471f86be)))) (q (q (q (w 0x133c34187438d66 0x1d1e19188368e8b 0x1d260ac8877051d 0x22ba3a5c561082d) (w 0x55c3adc27504e6 0x10223aec2950522 0x1d7e24b85db0732 0x176c24b839d0811)) (q (w 0xc8c07782b08ec3 0x181c24886628ec7 0x281e2ad874a93ef 0xa82504c337106d) (w 0x1a04351891d0626 0x282e13882908627 0xd62506c8810585 0x88c1a54a0f8656))) (q (q (w 0x284634d88a90da6 0x137425783b30dbd 0x11b42114a1389b2 0x1c62fc837d00e2) (w 0x108e2a9854d0e35 0xdd2236c159051d 0x1c7e4f9871f068a 0xdc4128825d133d)) (q (w 0xd041ba499f86ee 0x267c4f98251142b 0x1c7e38f8370942f 0x286649a867308d9) (w 0x9fc50dc027053d 0x85c0ef897192e2 0x21e41bb837112a6 0x2876390838c90f3))))) (q (q (q (q (w 0x287e2cb866f0d55 0x288625584a91159 0x15d2511c47307e1 0x5442cc4a2588de) (w 0x130405c8675054e 0x222c1484a27898e 0x60c0c488ae9453 0x28b634d86d29457)) (q (w 0x21e2517c61d0cb5 0x25c4150487985fe 0x9440ef497184fe 0x15242b84a3184ba) (w 0x28d629d88849467 0x28de232846f081d 0x25ba066c0cd0019 0x14f42b84a39830e))) (q (q (w 0x28f6121835c9477 0x28fe38d87510c05 0x28da520c2790561 0x14ec2b84a439476) (w 0x291e16588f8948b 0xac2524c4330c2d 0xc8c1ad4a4b8cf2 0x293e0c385b8949b)) (q (w 0x294619b85490d8d 0x2082529c3c90801 0x6141594a55878a 0x1d403380a094af) (w 0x296e16582c294b3 0x152452ec3310d89 0x187c32c4a5f8d2a 0x298e2f6859494c3)))) (q (q (q (w 0x15d2532c68d1269 0x151c2b94a439486 0x29a63478a3694cf 0x1aba535c2770cf5) (w 0x60c2db4a6d8d22 0x81c3614a6f8c46 0x9f416a4a718406 0x1c5a16ac2a7054a)) (q (w 0x1cf238bc24b0dba 0x29ce23d873d8e1a 0x180253ac3cb09cd 0xb2c1504a7783ca) (w 0x13cc2744a7984fa 0xbec4ff4a7b8962 0x29f6165834306de 0x3d453fc0f30019))) (q (q (w 0x2a0e10182ae9503 0x23262fc83871191 0x16e2485c90b0d55 0x8044b74a858072) (w 0x18cc3ff4a87840e 0x2a2e2c385969513 0x2a3622084470b69 0x2a12547c2ff14f1)) (q (w 0x107453b4a85806e 0x2a4e319866a9523 0x23e254ac5870b29 0x105a54bc2cb05fe) (w 0x1c543a94a998aca 0x1b1254eca771537 0x1b5254fc31f0d2a 0xf2c2e24aa18c66)))))) (q (q (q (q (q (w 0x2a9631985d51547 0x296a553c31f06b1 0xac0064a5b84fa 0x2aae18e83589553) (w 0x2ab62fd88bb130d 0x6da557c60d02f5 0x7943594ab1802a 0x2ad606c800c9567)) (q (w 0x13b255bc0e309d9 0x49c2b84ab98a6e 0x2ae61d58ab89577 0x1a543614abd81c6) (w 0x133c2168532957f 0x2b0e31c88a89583 0x2b16184860d10b9 0x2b1e20d841d1039))) (q (q (w 0x2b2638d87510bfd 0x2b2e03c860d03f9 0x13ba566c72d0e6d 0x1aba567c6d7134e) (w 0x8dc3894ad18d1e 0x68c2e34ad38456 0x97c4ff4ad58c6e 0x171253ec34314fa)) (q (w 0xf2c31984ef0d06 0x13f42744ad78baa 0x2b6e33e86d695b3 0x2b761e680f509d5) (w 0x2b1456fc8810da5 0x12a42604ae18d36 0x2b9619f89fe95c7 0x97c129833f13d5)))) (q (q (q (w 0xbf406b8a7893d7 0x2ba63ab862c95cf 0x161c51c84430b71 0x18cc4a34aeb830e) (w 0x18cc4f58aed8baa 0x13cc2588a7495df 0x2bc61e5840694eb 0x10b41d34af38baa)) (q (w 0x1a7c35d4af5899e 0x139c02680f695ef 0x133c1bc83ec95f3 0x151429d871a95f7) (w 0x2bfe318865a95fb 0x15d2580c4550dad 0x94c0ef4b0388e2 0x11d42b94b0584be))) (q (q (w 0x2c26562833e960f 0x13ba585c10f01b9 0x105a586c0e30756 0x7cc0884b0f878a) (w 0x95404e41f3854a 0x165620d85949623 0x1022589c4b11081 0x1a3c3554b15872e)) (q (w 0x2ad60688ab4962f 0x2c66203802107fd 0x133a58dc3a907fd 0x286c1504b1d81a2) (w 0x2c7e11186489437 0x13a2590ca2d1152 0x38c15a4af995f2 0x123c2004b2389da))))) (q (q (q (q (w 0x1a9a1cbc067072e 0x3d42764b258a12 0x18e446f4b27879a 0x35c48782a091bf) (w 0x2cae34586ae9653 0x299a596ca8706b5 0x2a342b94b2f88c2 0x2cc601d83be951b)) (q (w 0x1d42599c80b0f39 0x2cd62ff838f0e4a 0x2cde190818b055d 0x16d259cc18d0565) (w 0x2a3459dc43f0876 0x2cf63aa862e951b 0x2cfe04f801b0139 0x139a5a0c1950581))) (q (q (w 0x18742db4b438ac6 0x1abc345866f0dae 0x2d1e22a83da968b 0x144420b4b498b7a) (w 0x15c25a6c51d1697 0x6c03e4b4f8a86 0x15c25a8c09d013e 0x38c1634b53827a)) (q (w 0x2d5e23f858296ab 0xf7a5acc045010d 0x14dc26b4b5b88a6 0x1c7e1a1871e96bb) (w 0xbd44f98b051429 0xe044894b5f932a 0x242e2f6890a96c3 0x18cc4f54b638702)))) (q (q (q (w 0x2d9e1c083ec96cb 0x19b24d6c0411359 0x15244a04b698c0e 0x2db6239857296d7) (w 0x2dbe31083af0b69 0x272c5b8c33f06e1 0x2dd6096892296e7 0xe3a5bbc0ef102d)) (q (w 0x20e25bcc6d90e42 0xc041b64b7b8172 0x18240b985a296fb 0x2e061c08a2696ff) (w 0x15ca5c1c4730ad9 0x2e1e09b8b858a86 0x27425c4c58b0b45 0x12c427549d18446))) (q (q (w 0x2e3602581a89717 0x112a5c7c1ef06dd 0x18941d68445888a 0x1b4c4e888e08897) (w 0x6a25c8c8810daa 0x2e561638b93842a 0x285a5cbc4970cd9 0xc1c47f4a178292)) (q (w 0x2e6606989ce91ff 0x15c2066c0d30199 0x2acc1ae40d38a72 0x13d424b85829737) (w 0x219e1688866973b 0x23925cfc58b0d11 0x150c4a048e5826a 0x2e8e19188349743)))))))) (q (q (q (q (q (q (q (w 0x18fc5d2c3c70b89 0x2ea631986ce974f 0x18e45d5c5610da9 0x2ebe138893c975b) (w 0x17325d8c1f502f1 0xb441534bb38c7e 0xe642674bb582de 0x2c6e58c8b1a976f)) (q (w 0x2e5c24b84f50c16 0x1a6c18186ba9773 0xe642d44bbb8c26 0x2efe2438582977b) (w 0x15c25e0c42d099d 0x9041ad4bc3826e 0x139c02684e8978b 0x2f2609b835a978f))) (q (q (w 0x18142d14bcb8646 0x1b3c58f86d2979b 0x54405c8744963f 0x17223a2c28f0522) (w 0x2f3e1e7858b033e 0x29325e8c67f178d 0x216a526c133048e 0x181457b4bd38c3e)) (q (w 0x2f5610b866895ef 0x2eda5ebc1fb0c31 0x162c2d24bd9896a 0x2f76192835697b7) (w 0x172a5efc0e30561 0xc941584be18796 0x19725f2c27117c7 0x18625f3c24708ee)))) (q (q (q (w 0x12dc5e34be983f2 0x2fb6121865c97d7 0x2fbe34d830b1351 0xffa5f8c4810cd5) (w 0xf1424085db0732 0x2fd60a885a897e7 0x17925fbc13d06b9 0x18e43354bf9835a)) (q (w 0x2ff61ed84e697f7 0x13a25ffc13706b1 0x1a0c2d04c01896e 0x301634d89689807) (w 0x1a0c2d28bb10b41 0x90c097835c9763 0x3026106862e980f 0x283a605c19d0589))) (q (q (w 0x2e3c42e4c0d825e 0x303e13e82a2971f 0xa82561c5611585 0x5bc6074c11859a) (w 0x19c2004c13859a 0x2c6421783a8982b 0x121446f4c1787fe 0x20cc15948df8822)) (q (w 0xc6c05288ae9833 0x22be1578b370566 0x306e0b7827f053d 0xea2432c24d10c9) (w 0x172a266c029099a 0xcd44364c1d8c66 0x8340c74c1f865e 0x2122610c5b50b72))))) (q (q (q (q (w 0x31c37248498b16 0x7ec04e4c23817e 0x12d406886e6984b 0x11fc2458416984f) (w 0x30a644089288917 0xdda615c8330561 0xa22616c2a7021e 0x712144c0ad052e)) (q (w 0xa4200dc0230036 0x12dc5a140238eb6 0x1d6e30a85a6852f 0x58a424c5d31091) (w 0x1b8c37f80f114ae 0x1aca52bc7130e22 0x116c3244b4383ce 0x2d0c1474c2f844a))) (q (q (w 0x30c634089909687 0x3c4159803b09b5 0x30d621d83c09867 0xd6261bc45f0135) (w 0x13cc5894c39825e 0x66c05880f89627 0x25f261dc2c105de 0x215426c497d8346)) (q (w 0x2a962c58aa490ab 0x185e29186170d75 0x20c261ec173123d 0x13cc5db4831866e) (w 0x18cc4944c3f8962 0x310e376805c9883 0x3116123813f06b9 0xfaa623c58b1545)))) (q (q (q (w 0x14dc36a4c49883e 0x10bc1d24c4b8c3a 0x313e33f84ee989b 0x14dc4aa4c518dae) (w 0x1a342a086c098a7 0x315e31988ee98ab 0x306e16882f11835 0x260262cc3e30ad9)) (q (w 0x2dcc4e5890d067e 0x2dce30e86589303 0x73a5f8c63917e1 0x10a42d04c5b82d2) (w 0x317e14182c098bb 0x19ea630c63b13e5 0xd0c4944c638d26 0x319e01583a498cb))) (q (q (w 0x1834614c6331851 0x182c248866c98d3 0x31b634586d298d7 0x13325ebc43717ad) (w 0x195c54844cd885a 0x1d7e27b875e9523 0xc4a5f9c4f317e5 0xb2c4e143138d36)) (q (w 0x30b617e8c2c9387 0x1282225c5510895 0x382250c4a30822 0x112a06fc0df0012) (w 0x2ac4b240e188c6 0x128e0b38a968897 0x2596003800b1615 0x1df246bc58711ad)))))) (q (q (q (q (q (w 0x2a1c0da48ab9156 0x31be0ac88b69617 0xaca149c15f0525 0x149c3c84c71830e) (w 0x31d62c6868898e7 0x16da633c42d18cd 0x81c1018905920a 0xac2cf83a698ef)) (q (w 0xec42da402b9782 0x1a2263cc5870b3f 0x148c20b4c7b8d36 0x13ba63fc51318fb) (w 0x2de42604c81896e 0x321613c82b29907 0x23dc2604c8781d2 0x1b6437980c89913))) (q (q (w 0x32360f181649917 0x323e23a813b0ae9 0x32462cb867509b1 0x2242649c5ed1515) (w 0x22460778555066e 0x1d9a45dc8bb1269 0x17323b3c131026a 0x3c4645495d92ba)) (q (w 0x157c2774c9581d2 0x804106865c992f 0xb3c0ce89a29933 0x19740f28a3e9937) (w 0x9f46084a3f8cb2 0x12c02784ec9823 0xfc02184ec993b 0x107c2f8886c993f)))) (q (q (q (w 0x258a650c5990b2e 0xe6c60a4ca38796 0x1a4c2a586c0982b 0x329e41786c2994b) (w 0x21b2654c7310781 0x105a655c54b0aa2 0x32be2498cad890e 0x32c637187090321)) (q (w 0x311a659c32b17fd 0x8f44364c478ba2 0x2040954cb594e6 0x6742e985c6996f) (w 0x308c2074cb98b16 0x165c20f86009977 0x18060ac858711ae 0x32f60fa81eb0ccd))) (q (q (w 0x1c0265fc6d90dd1 0x63a660c1630dc6 0x19720c7c7110e0e 0x12343314cc388e6) (w 0x146c20b4cc58c16 0xa040064cc78a5e 0x25ca664c29f134a 0x116420b497392d6)) (q (w 0x2b944948ccb8a0e 0x2c2417f885d0866 0x332c5164b09958a 0xbfc42e84331252) (w 0x333623988b89997 0x16da667c14306e5 0x61c668c2b30cee 0x33564a0877299a7))))) (q (q (q (q (w 0x205c3bf8cd78a5a 0xd0c3bc80ef0a86 0x1d2c4544cd99996 0x10cc66c87830a26) (w 0x2a623a5c2ff10ba 0x336e4548a998a0e 0x10cc66d874b0f01 0xa9a3a5c2ff10ba)) (q (w 0x147c3bf82ff16f6 0x2dec51c885896f7 0x18fc3c38cd90f06 0x7d42198351082e) (w 0x2eec3c282ff10ba 0x1de43a5861d067e 0x1e0a5bdcccb0686 0x2dee5bd851319b2))) (q (q (w 0x21c6648c370ae9 0x5342988965082a 0x2be44c984cb0f06 0xa9c09686870502) (w 0x1a6c1bb829f185a 0x1e040fd83450866 0x7d43a586cd16f6 0xd0c17f885d03de)) (q (w 0x332c19f8bbb1612 0x2745ac84ee92cb 0x11e43be87650796 0x4c42ba845f08e6) (w 0x146c59087830ee6 0x1e2420a8513096e 0x18fc51c87868a37 0x21641b1851b082e)))) (q (q (q (w 0x1b345bd878112ca 0x7ec3c2874b0c3a 0xd143bc8bbb03de 0x2c246658343067e) (w 0xd4417f885d0866 0xd0c41b87788a37 0x3cc274474b8632 0x181433649658972)) (q (w 0x1aec34e85309327 0x2c26630892895f3 0x745acc4270801 0x1e125bdc3931782) (w 0x1a142f585ed0b4e 0x1e244f7877c985b 0xa4400a8cc093df 0x7bc1b94c37851e))) (q (q (w 0xeb426b4c6183f2 0x308c39a4cc18aa2 0xc3a665c3b10766 0xa3a187c1d903ba) (w 0xb3447c4cd982ba 0x67c1eb85c899b7 0x337e0528c8a99bb 0x338629f85390e6d)) (q (w 0xb1c5068195119d 0x3396062890099c7 0x22b2673c8810dad 0x5fc4c54ce986f6) (w 0x33b602183d899d7 0xf02677c5cf0b8d 0x2662678c7370e5a 0x16bc1574cf3830e))))))) (q (q (q (q (q (q (w 0x33d60c382ae8b5f 0x33d267bc1870371 0x4d42ba4cf584e2 0x33ee2a4856c99f3) (w 0xb0a67ec5f510d9 0x32a25c6c2c1171a 0xeac36d4ca98dca 0x33fe2e686db8592)) (q (w 0x1362680c0290749 0x4bc4534d0381d2 0x34161958356914f 0xad2683c921055d) (w 0x22242744d09823a 0x343613e82c09a17 0x343e13982751455 0x34461df86e50e61))) (q (q (w 0x172689c38111ad 0x3c44ce4cbf997e 0x1bfc388499d877a 0x2d520b0c1611a2b) (w 0x4cc1ae4b558632 0x1040df81a89a2f 0x3466479862e837f 0x21b268dc04f07b5)) (q (w 0x5645454d1d8c46 0x1b8c3844d1f8bda 0x348e25284c29a43 0x13b2024c04907b5) (w 0x9cc1474d2589e2 0x151431486c09a4f 0x34ae569835c9a53 0x166223ec73d08f9)))) (q (q (q (w 0x278a39ec15b0716 0x2afa696c189077a 0x9e433d431f863e 0x34c60c286de9a5f) (w 0x90c1ab4d338e22 0x34de0c38c189a6b 0xa3a69cc6910d59 0x189c3884d3b8b26)) (q (w 0x34fe166880e9a7b 0x35062c3838114c5 0xb826a1c23f06ad 0xdf41f54d4584e6) (w 0x352601d86e49a8f 0x1aaa6a5c1d70e09 0x11041f54d4d8be6 0x352c0c84d4f887a))) (q (q (w 0x187c4c2882a9a97 0x354e2538c889aa3 0x49e093811d06b1 0xd626aac49d0cd1) (w 0x78c1474d578266 0x356e1c087489ab3 0x25546aec66f0b6d 0x6146454d5f8c3e)) (q (w 0x3bc41987629ac3 0x3c436f4d638a86 0x359e0778c189acb 0x16da6b4c18d1339) (w 0xa3a6b5c2090422 0x9c41ab88c3035e 0x21161c088449adb 0x235649e867911a9))))) (q (q (q (q (w 0x19726b7c0c70dbd 0x337a6b8c447087a 0x129c40b84d70072 0x35d60ad81ba9ae7) (w 0x197a6bbc0190375 0x13026bccac70be6 0x110c3174d7b870e 0x2a2c0d7896f13c6)) (q (w 0x2a1c3a9875914ee 0x2a1e221885094ef 0x35f60c38c871159 0x6dc0dd82010325) (w 0x2a5c01380dc9aff 0xec0db4d81951e 0x264e2ed89929b07 0x5940dc81d10325))) (q (q (w 0x1c046c2cd7f191a 0x361e00286e30e0a 0x61c67b8c8d036d 0x36263718ca90e02) (w 0x32360db8c8d0371 0x362e00983e516f1 0x34aa6c6c2470cbd 0x56414a4a9f953e)) (q (w 0x9ee371827a9a57 0x1e2a6c7c15d0529 0x1e0c3b98d918a4e 0x175424b83fe9b27) (w 0x365e13b87129b2b 0x36661c183ad1159 0x17226cdc2ff06ed 0x60c4364d9d8b16)))) (q (q (q (w 0x4c6bb4d9f876e 0x1e2c28d878c9aef 0x276c4464da18eee 0x36843bd49db9abe) (w 0x36960d285c89b47 0x2ac26d3c9590585 0x540dd4ab18022 0x175460e4da98022)) (q (w 0x1dec0978a9e9b57 0x5c66f80a50dc6 0x129c26b80390982 0x2a7e1458839102e) (w 0x1c426d6ca8f0ef1 0x2ddc6d6422d845a 0x2a7e54f88390172 0x2a7c6d7c83b0f15))) (q (q (w 0x36c61068710953f 0x103a52ec69514b9 0x1b1c36284430d26 0x36d60f281ba9b67) (w 0xdec6cc8ccb18c5 0x318e05f84a70702 0x361a548ca910375 0x1dda6c3c0170702)) (q (w 0x149c3b94a9f953e 0x20e46dcc0c51b6f 0xf941d88d7e9b77 0x36fe0498cbe9b7b) (w 0x169a6ddcdbb153d 0x36ec3c14dc18c26 0x110c28287369b77 0x204c4288c890246)))))) (q (q (q (q (q (w 0x2fc36f878b0d1a 0x135c01c8839018e 0x36ec54f8817094e 0x370e6d687769b77) (w 0x35cc6e2c0170981 0x20e425389411b8f 0x46c20d8db29b93 0x308c26085710ada)) (q (w 0x129c26b80391072 0x2a7e6dd8a9f102e 0x36ee2e7863313f5 0xd526e5c71b0e71) (w 0x6e41938cbf0266 0x1b8c36f8ad30e22 0x8bc38843559456 0x22041644dcd8476))) (q (q (w 0x8b611c822c9b9f 0x8e63fb85270f35 0x37463ed85270f25 0x374e30285db0b51) (w 0x9cc56981e906a9 0x31cc3e84dd58dc6 0x375e0a08cb698e7 0xb146ecc34305ad)) (q (w 0xa2c147826f0592 0x6d40bf881701c6 0x80465f81b69bb7 0x377636f8711045a) (w 0x377e18e83270e21 0x361a6f0c9e90eed 0x1de26c3c3b107ca 0x378e3bd877713d2)))) (q (q (q (w 0x37963178d5d05c1 0x379e0dd8d17197d 0xd5a6eacdd5051d 0x36646ef869715a6) (w 0x36f40a9828d0cf6 0x1b7c2538ccb06f6 0x31c00287050dc6 0x90c0898de49bd3)) (q (w 0xd5c1ac81d5035e 0x54c1468ddf06aa 0x32a46ea80a50dbe 0x2de4205841f0842) (w 0x1d6405280c71bd2 0x379a1aac0391846 0x239c147827315a6 0x129c260835502b2))) (q (q (w 0x29401c80c70dc6 0x824105812a86ab 0x814101812a8417 0x32da6eac20b036a) (w 0x4aa19dcdd50676 0x8b410282030282 0x84c08d8092840b 0x8140dc8cbf00fe)) (q (w 0x1c44080867b0b5a 0x1bec37c873b1456 0x6e203fc0390dbe 0x484089873b9b7e) (w 0xe433d82e10b62 0x50408c8090996f 0x4ac04a80808123 0xb7c2db81b10122))))) (q (q (q (q (w 0x1bec3788cb70cde 0x75401c8ca90dbe 0x32fc2d881b88103 0x49416e80930cf6) (w 0x197c31780810236 0x2060ea80391952 0xb7431782451bad 0x75433d85b705be)) (q (w 0x46c08982e08127 0x49409082e0812b 0x19641258095011e 0x6cc049866f0b5a) (w 0x1fc0ea8081035e 0x28ac6ee81b480ff 0x8b40a0833a8103 0x9cc080808103d2))) (q (q (w 0x1bec37c86f10e3a 0x82a047c28f0dbe 0x1c4410281b90122 0x1cc33d85030d2e) (w 0x36f46cc8153051a 0xf941f18ccb06f6 0x1bec37780c5094e 0x31c00287050dbe)) (q (w 0x1fa039c0a50072 0x1d640a9828d0d66 0x1b7c38c86fb0de2 0x23c05280391952) (w 0x106c20f84211952 0x1cc5bc840b081a 0xe40638c230982 0x129c26b8355014a)))) (q (q (q (w 0x376a039c0c5102e 0x35fc65f8779045a 0x1c146ad878d02b2 0x1cc06386df000a) (w 0x29426b8039153e 0x1fe2538839102e 0x2040f28ddb0ef1 0x356c3c681591516)) (q (w 0xe454f8073018e 0x20e440b80a509ae 0x564693807f094e 0x1ce41c8a9f00e6) (w 0x4bc36f8ddf06b1 0x20611b835c80ff 0x2946b9812f00fe 0x205c25384d70072))) (q (q (w 0x1cc25388391b8a 0x38c6f1878c80ff 0x1fc0398a9f102e 0x6d40c0871080e7) (w 0x23e107821280ff 0x214a048c6b90b4d 0x1aca049c0c702ae 0xb7433d4095883e)) (q (w 0xb6c0864101855e 0x22c1168277055e 0x32a46c48187197e 0x1b7c5bc840b0842) (w 0x43633986aa8117 0x1302039cb7700e5 0x46625384d718b2 0x31c5bc841b0ad9))))))))) (q (q (q (q (q (q (q (q (w 0xe426184c1014a 0x46440b84a709ae 0x106c2b7411980e6 0x2946c38b790262) (w 0x32fa090c039002e 0x106c6c4856f0276 0x48462c8b790816 0x135c00b80391ae6)) (q (w 0x129c40b80a50982 0x46608c883900e6 0x35fa090c4a71b8d 0x1de2092c1bb14ee) (w 0xa3c137878d1b9e 0x180446681e102fe 0x4d42b78c35011a 0x5640718125197e))) (q (q (w 0x1438287530e62 0x36ac3c3408d8072 0x2a7c077808c824b 0x34ac06380bf1846) (w 0x239c26b88170072 0x129c03984c1070e 0x2a44545408d8232 0x15b423c8c35197e)) (q (w 0x31c0ac88e7011a 0x308c3a98731017e 0xe403981191a56 0x23640b84a709ae) (w 0x15b421d8ad1081d 0x34ac611808d1192 0x129c40b84d70072 0x35ca046c11900e6)))) (q (q (q (w 0x1cc260838b1282 0x129c04688390232 0xdec1d98d9880e7 0x22a4171886e811b) (w 0x26a46e981f113fe 0x3b461141198d36 0xdec046840f09b6 0x154c2a680bf094e)) (q (w 0x136c01a8d828257 0x103c611813b81da 0x50625385530a9a 0x6c60ac8749070e) (w 0x8e46e881190f19 0xde406285370256 0x129c3c484c10f16 0x6ce2aa88390a86))) (q (q (w 0x34aa0f4c6df0e9d 0x6c603981b30362 0x90c1ae811f06ad 0x106c20f865e8367) (w 0x35c409588b9040b 0x1ca105c54d018e 0x28b20d8c1b10366 0x1f0c3e981b38686)) (q (w 0x28b41a18c72841f 0x1e3c29387c08427 0x31429b878d0426 0x6e2109c8390f16) (w 0x150c109422d80a6 0x1e0a0d8c1b100e6 0x15540d842139b6e 0x3a426d41b180e6))))) (q (q (q (q (w 0xacc0c38ca88473 0x3bc2a9812b09b6 0x130405f8271094e 0x30cc04980731416) (w 0x6c60d884a704e2 0x502125c6330da1 0xa3433986b1083e 0xa3641c84a70982)) (q (w 0xb6e2c5863319dd 0xe3a16ec3430da5 0x308c393812b012a 0x22e216fc839018e) (w 0x1aca095c0c70256 0x19ec3488dcd0bfe 0x1c9439185890ea2 0x6e42dd838f0e42))) (q (q (w 0x136c018803707de 0x4ac220843d088e 0x129c09d8153018e 0xa3416f8ad1012a) (w 0xa3603981b11072 0xb7e1d9805507d9 0xa36253828d0981 0x56446481411071)) (q (w 0x5060d88073051a 0x36120d8c1870b75 0xa3626d89ab07ca 0x1c0219dc5551b45) (w 0xfbc646838f0e4a 0x10f426d8031006e 0x136a1aac0010882 0xecc02a8c8d006e)))) (q (q (q (w 0xd5438d88b90e02 0xc641ab43558002 0xf961218a2d07c7 0x144c2918ac3082d) (w 0x1ec43db87b30a07 0x1a6c36983191a6a 0xd54456456f8f6e 0xa322c4c54d0aa6)) (q (w 0x22e405287010e12 0x5c2c4842306aa 0x1e22146c54d0aa6 0x4643e3435595c2) (w 0x1e341aa87c30f76 0x14dc253828d06f6 0xa3208cc3790f16 0x15bc08c8243040a))) (q (q (w 0x129c3c584c10a6e 0x1eb40d987ae8233 0x36b43bd42058f6e 0x14dc3c58119040a) (w 0x50403985550172 0x46603985431072 0x2902102c5cf0b41 0x234654435581d2)) (q (w 0x441f8456f802e 0x61c2b784c08c03 0xc8c4938355030a 0x368c25380ef09b6) (w 0x20e42aa85530a9a 0x1a5e34586ce8adf 0x504358c56f0231 0x162c10246ef80e6)))))) (q (q (q (q (q (w 0x40613b8100840b 0x1de2378c1e702c9 0x25414646f98596 0x46403984a70df7) (w 0x197a08cc1ad0282 0x1c0632c8631045e 0x46625381190981 0x29c33d8a010f19)) (q (w 0x14dc21185890e72 0x1cc0a08555002e 0x129c08c80ef035a 0x464039856f012a) (w 0x29aa053c1ad0282 0x29c26041198d22 0x29406440a7894e 0x103c45c86f71356))) (q (q (w 0x29f43c4456f802e 0x2e3238ec78d0ef2 0x1ce613e83431322 0x1bfc36f81650275) (w 0x129c6bc8ab31b9a 0x1dea3a7c1ad0282 0x34e43a787770e3a 0x14dc0a0828d083e)) (q (w 0x30c05e81ad00e6 0x1cc2aa84a70982 0xbf453c428d835a 0x1ddc3bd87790ee6) (w 0x2e40d68141051a 0x4a4045873a851b 0x136c20d8421023e 0x3bc2c482b51356)))) (q (q (q (w 0x2ac46458073094e 0x321c4ce81ad0282 0x129c14684c1030e 0x50403986b1014e) (w 0x1302045c839035a 0x50403984a70df6 0x202c04540a7835a 0xd546b04129814e)) (q (w 0x130400b8323124e 0x6b40458141094e 0x249a045c129014e 0x22c26140a7830a) (w 0xc84389408b894e 0x6b404586ee8253 0x4ec13d867a8117 0x140458b85930b22))) (q (q (w 0xa362c986b284f7 0x154c39b86df0276 0x6b4039814104f6 0x22c46480c3017a) (w 0x9ee53684a70982 0x33c46cf8b0b10d9 0x4ec66f84db0882 0x1acc34885930bf6)) (q (w 0x5040398ad10d5e 0xe2c47388c9035a 0x108604584a70982 0x1de213dc83904f6) (w 0x20e2280c77714fa 0xcb443644218842 0x4646ee807e8b13 0x287c36f85910bf6))))) (q (q (q (q (w 0x2f4061828d0276 0x129c26088e70986 0x1fe045827b0842 0x6b40a0833b00e5) (w 0x15342c4413b80fe 0x35ec39e8d7c84f7 0x129c2c38aeb1a5a 0x1fc3c5428d8116)) (q (w 0x2b841f2878880ff 0x22ca19dc78d0ef2 0xcea1f2cce713a2 0x6b409d80730a6e) (w 0x6b40a0877700fe 0x1fe0d680730aaa 0x1fc14680a719e1 0x4ec260838711ce))) (q (q (w 0x1cc220808b094e 0x3bc2a684db035a 0x1fc0d68073094e 0x291a03fc77500e7) (w 0x9f45c8816705f6 0x2f41de86de8117 0x130c39b84db0186 0x29e07784a71192)) (q (w 0x251c09dc6a1082d 0x175c31988df0d9e 0x51c3b980a70f0e 0x1e2c2c782651302) (w 0x22e03f808b0ef2 0x22c053c8950f11 0x21643bd878b0f06 0x154c2a1853700e6)))) (q (q (q (w 0x105a045c78d0a9a 0x1e2429286390a2a 0x5fc4b741418f06 0x187464d89a30f0e) (w 0xd0c16e86d50d02 0x130a146c8470ef2 0x9c461988c91976 0x1cc3c58777051a)) (q (w 0x1534253877b00fe 0x14dc045878d0aa6 0xa361388c328117 0xddc19dc2fb067d) (w 0x24345b8442186ea 0x1086210824d04ae 0x16262ba8a251999 0x5bc1518c2d0d65))) (q (q (w 0x13041bc82d10f0a 0x164605c807f094e 0x1e145da82fb15c9 0x2e429b85910f12) (w 0x22c3c6878b00fe 0x107c67e45919072 0x1abc35981ff0d22 0x182419f46b192d6)) (q (w 0x9942ee86d50cca 0xdca0a0c7890282 0x82c35882290e96 0x50426085530a9a) (w 0x1ddc0628773028e 0x14dc3c587850f06 0x129c3c6854300fe 0xcfa045c08b0b22))))))) (q (q (q (q (q (q (w 0x5061b8837704ae 0x16a2045c08b1071 0x82e2ee816b0c12 0x27fa045c08b0ef5) (w 0x1aa46d045919102 0x1ac406282128d63 0x22c25385430986 0xcfc43283748117)) (q (w 0x306c34f86168427 0x366c433895310ca 0xcf4432461785fe 0x2852358c37706e2) (w 0x1ac417a89f310ca 0x22e045877a85eb 0x2842377c9d31821 0xa0c61d46fb84fe))) (q (q (w 0x308238ecce303be 0x17ec359473b950a 0x1c4c2b7867b0d32 0xc8418d81910b62) (w 0xc13c8355190e 0x1c6c37a87070192 0x5c29c853f19c2 0x1acc3e4456f827a)) (q (w 0x1bd6339828e8d33 0x1e2a3a7c2cd00fd 0x202c06447af8d5e 0x1bdc3bc832306aa) (w 0x130400b8553081e 0x20e4253808b0516 0x352426d47b18a9a 0xc8c077892706aa)))) (q (q (q (w 0x154c2a687b3881e 0x354c33987628f6f 0x130404a87b08f83 0x174c5ed47b1894e) (w 0x1ec63d8878a90cf 0x16a42da85d30f89 0x4ac3e18441088e 0x19bc14781510b26)) (q (w 0x17ac3578ad10ce6 0x1cc3d287ad0d32 0x1ec426083790986 0x164c61b47a5894e) (w 0x9c43598b43051e 0x130426180bf051a 0x1cc3d28777094e 0x1f0434c47a58f62))) (q (q (w 0x22c26087a5083e 0x78c1ab4699894e 0x1ed23d2c28f186e 0x1ec434c87c90e8e) (w 0x7e45cb46998116 0x2e440b3825b054e 0x22543be87890bc2 0x1e0c3c6878511ce)) (q (w 0x14dc03f8c1304fa 0x129c41c80b90a86 0x1aca34cc6990e9e 0x1ebc3bb86731a76) (w 0x129c34c84c10f5b 0x16a42e987868f63 0x110422381510b6a 0x1acc09585eb051e))))) (q (q (q (q (w 0x1ddc3c286730cde 0x13041bc88390f5e 0x1ec403f8699094e 0x153425384c1012a) (w 0x4ae37a86ae812b 0x31f204ac0950f15 0x1ebe45486998c7e 0x13041c380170f6d)) (q (w 0x1ec6253808b0986 0x32a401d892b1459 0x1ec63d887788f6b 0x107c15883530cbd) (w 0x136c152856f04de 0x15ac3b98c950616 0xa2c0398589027a 0x1ec43c2816f012a))) (q (q (w 0x130c00b80b900fe 0x14fc25387790982 0x16a22b5c08b0a72 0x249a2b7c5dd0c0a) (w 0x107c3da86590b66 0x14dc3d9808d0836 0x129c26084c3002e 0x13543c680950116)) (q (w 0xef44d58b788b13 0x103427f87af0f0e 0x25429b84d50b12 0x130426180170f1a) (w 0x2f441e8783094e 0x15bc3c4856b1b26 0x1e140b784c106f2 0x254354807f0f62)))) (q (q (q (w 0xef625387790986 0x8fc07881e90c05 0x111c6b884db0cb2 0xef42058441087a) (w 0x1e242b58d93017a 0x130400b83790ade 0x1de43c2816f0986 0x254354808b094e)) (q (w 0xf92045c7b100fe 0x20e405c8c11123a 0x9f403f878d0d36 0x25429b808b0e9e) (w 0x1dcc06287768117 0xef630e86d483d3 0xf962ba84790ec9 0x7a4206c5270f05))) (q (q (w 0x17845cb44479072 0x2542a1844689ab 0x243c42b408b8116 0x1d9204ac3491102) (w 0xc0410944478266 0x58a0a0c14105e6 0x5bc66d42138dfa 0x51c18286b085e7)) (q (w 0x22c6e444ff859e 0x338c12b8b7c8ad7 0x4b407188470686 0x15c440b81e90ef2) (w 0xa2c03f80731072 0x93412b871c8adf 0x1dea2c4c34306de 0x2f0c045856b0ade)))))) (q (q (q (q (q (w 0x15ae0458b770116 0x22ca2b7c88119c5 0x331435d866d0436 0x2202358c60b091a) (w 0x27a43bd471d91ba 0x205c3bc877701c6 0x1ec60458b770116 0x1e2a090c1211071)) (q (w 0x2e403f87790dde 0x4bc59646ef9072 0xc6438887850f0e 0x203c60581e10242) (w 0x1de413e856f1826 0x2e403f87b114da 0x29426b80390dbe 0x20e425384c1002e))) (q (q (w 0x1bbc045881701c6 0x15be06687728243 0x1412090c1210eed 0x1d3c3bc46ef8d1e) (w 0x22c5bb81210eee 0x1ec611488688243 0xe3a2b5c56b0f05 0x1eb4359808d083e)) (q (w 0x1aa414584a70982 0x31c611872715a2 0x23601c8839014a 0x15ac1458d9103d1) (w 0x205c25384d7011a 0xd5a045c1210116 0x22c261408d8466 0x8f46ef408b894e)))) (q (q (q (w 0x486099835d06b2 0x175c319825b0cc9 0x22e045878c847b 0x302a2b5c6230cb9) (w 0x8cc1ad47ad84fa 0xfb23dac3210f67 0x155404547b78706 0x1dec6e1878a8f83)) (q (w 0x20f62f585968f87 0x1de242bc6850581 0x38c40983191a7e 0x21a65bb808b102e) (w 0x26c23e1c0b90f85 0x22c43487c301de 0x1ddc41c807f0f82 0x21a645988f88f87))) (q (q (w 0x1802437c38319d1 0xf0431684c508d6 0x1439787590712 0x1c14384870b0e1e) (w 0x110c2d9820d0322 0x3a43638d070d26 0xe4039832510c2 0x22c40b84a709ae)) (q (w 0x1e2453087868323 0x177c2d28dd30b16 0x106c20f878502de 0x1b943be840f070e) (w 0x5e1bc801710de 0xfb21c4c6270d85 0xece1d984db0062 0x1de43c3874f0f59))))) (q (q (q (q (w 0x18b625384c08c03 0x5a384c83b0115 0x1e2c3008693076e 0x1fc052808b128a) (w 0x129c26b803901c6 0x18b438487c3102e 0x1f040c888390f82 0xa3a00bc7770f86)) (q (w 0x189c32d419183ce 0x1e2c27f877a8c03 0x1dca316c28b03d2 0x141227fc78b09fe) (w 0x21bc6d986730246 0x13041bd8cc118c6 0x135c01c8c23017e 0x100a091c4a70986))) (q (q (w 0x126403587850bbe 0x4846d98765070e 0xeac1bc862d0656 0x30d44ed847a8243) (w 0x211c09a843b0836 0x1e0c5e185710ada 0x1d04091877d0242 0xe461186df0e62)) (q (w 0x2fc06384c109ae 0x1cc40b883901c6 0x5c38487c10116 0x1ce03f8779094e) (w 0x1cc00b8a090115 0x1ce4bb85c6802f 0x1fe2d48bd70059 0x247a045c53713bd)))) (q (q (q (w 0x18dc2e3412182d6 0x106e2a18bc28247 0x2612253c41d07d5 0x50c1b6462d8c3e) (w 0x169462685a28e13 0x1cbe0f1865a8e17 0x16942d180291899 0x1d3e0c585b68e83)) (q (w 0x17cc67e47c18c46 0x205e29284168f87 0x19bc65048398a2a 0x247e30e8a3e90c3) (w 0x249e32f843f0cb5 0x16a2495c63f1151 0x1d024a2c607072a 0x23ba4a9cbb5136a))) (q (q (w 0x26464b583010c76 0x135a300c2330c01 0x8c655886d0772 0xee614882730c02) (w 0xf62300c61d0b95 0x27f40e4499d8c7e 0x6451449b182d6 0x27f64ba800c93b7)) (q (w 0x17fa508ca370ad9 0x11546764a159536 0x2906246866c947f 0x298602983ab0805) (w 0x21b20a0c1470281 0xeac3004a6b82ba 0x29de23c865c8c03 0x103a548c5df179d)))))))) (q (q (q (q (q (q (q (w 0x34540b14a9b88d6 0x4a618d8128953f 0x32e2585c32b1119 0x124420b4b2d8c7e) (w 0x18344ac836e96ef 0x16225bec2cf04ca 0x1eba2c4c2cf0d36 0x5442d247af8a26)) (q (w 0x2f6e33b85b4979f 0x28b25ddcbbb067d 0x302e34d86d108b2 0x2e3243cc57f10f1) (w 0x1922608c2c10dc2 0x18d42e54c218442 0x30d6306833e985b 0x218261dc1f102f1))) (q (q (w 0x1b1c36286270c4a 0x30d4332486194ba 0x30d65b286331882 0x31361ce81770b49) (w 0xe5420b84810cd9 0x19f42d0869d160a 0x316630289a915ee 0x171a631c6411251)) (q (w 0xbfc3bb4c738c82 0x326e30e8a50992b 0x86c3244ca18b96 0x9c449e87729953) (w 0x32de34f8924927b 0xb02039c0730b91 0xcfc6314cc192b2 0x3162631c9f30606)))) (q (q (q (w 0x14c2004c598bb6 0x332e2518958998b 0x27ca4c9c4971325 0x2c12666c6650c6e) (w 0x5bc4a94cdb95ee 0xf1c616495385a2 0x8f6306823c985b 0x23ee0ef88fb18e5)) (q (w 0x2e9245fc395117d 0x18f43314ba58c6a 0x18060bf860098e7 0x2e22670c69d082d) (w 0x19244944b898b9e 0x26410c826a99c7 0x34840c94ce98142 0x5160a2809e8327))) (q (q (w 0x2cfa671cc0b19c5 0x15447e4b3f995e 0x33be320897c995f 0xa3a678c6211a39) (w 0x143425e4cfd82a6 0xa0c46582ef016a 0x143602a81b8816b 0x328a0dfc215037d)) (q (w 0x158c6404ca389ea 0x1eb616687ac9903 0x30b24a2c5db1289 0x17545d24c2d8baa) (w 0x2a760f28a9c974b 0x185a210c2d10841 0x51c46c461785a2 0xbd616782f491b3))))) (q (q (q (q (w 0x1ce237dc27d0df5 0xb3404a47398596 0x2ee64c98bb8812b 0x320a63bc18b18ed) (w 0xc2c4384c839442 0x347601a8d8a8617 0x13124c8c3051321 0x15c4564d218702)) (q (w 0x1a041644d2d88d6 0xfac69683ec9a77 0x34fe219885c9a5b 0x1002318c8f30c61) (w 0x141c36a48f3899a 0x1ac43328531042e 0x18ec5f786050bb6 0x141e34d89a91166))) (q (q (w 0xc3c67182e30695 0x8fc1198714861f 0x2b165628c288d63 0xe925d2cba5082d) (w 0x1b1a1f9c3f3084a 0x18ec3314bef8656 0x141c4d484971166 0x2202283c6050d36)) (q (w 0x1b1a11ecc41047a 0x1a1430e82c90632 0xeac07185c90b96 0x30a62a088bd09b2) (w 0x21fe3b9856f10fd 0x8a5f2c0e317c9 0x35266c7829502be 0x145c6a9c529082d)))) (q (q (q (w 0x35ce1a18c0a9ac3 0x14dc2a081b30f19 0x1d94182899e9af3 0x4b409881350ee6) (w 0x360e507878c9afb 0x248c5d44d858ef6 0x28f43c44d878d36 0x1dec6c287751b0e)) (q (w 0x77a6c2c77b026e 0x35e42b84d898346 0x4c43b94d859b0a 0x362e00b877f0a5a) (w 0x36126cccd731ac1 0xa426c2c7791b16 0x55c6bf48339066 0x162c2e8889e9aff))) (q (q (w 0x18441cf85a69b17 0x367e28f87829b37 0x361600b877f1b0a 0x5c6d5c51f0efd) (w 0x77a6d9c7831b5b 0x11ac32c4217842e 0x2a7654e85969b7b 0x36fe2c58171125d)) (q (w 0x18742e588290db5 0x19c440f86c10632 0x36f236dc5411852 0x30a6652840f0bde) (w 0x57c149838510ed 0x8c3138c2890ef 0xa5413a815d0dca 0x318c2c44c298522)))))) (q (q (q (q (q (w 0x329609787728b13 0xdf42c9854b0771 0x19e401c83b309ae 0x38414882951852) (w 0xd621d9cd8f10ee 0xa0c16443b98632 0xa42614c88110ef 0x11cc5c34d8f84e6)) (q (w 0x24ec0064dbd8f06 0x17642c58dbf1522 0x1e0c2a188329523 0x1df41d987849067) (w 0x175c2ec85d30f12 0x1e221d9c19d0db6 0x36f63c6823d1b7a 0x3b46a483270f65))) (q (q (w 0x1df409b8a910f0a 0x1a6c11e87891b7a 0x1e0c41983b30f1a 0x1de46c2877b1b5a) (w 0x8f63bb80170efe 0x187418c88570b99 0x137442a881f0756 0x6741d9c55509b2)) (q (w 0x13442c4878d059e 0x18744c584d68f67 0x1a142aa86c7103e 0x38c16382c50632) (w 0xb3c2c4878d0f66 0x1de40ce84d1047a 0x1ece448823d9b0a 0x32300c60110a9)))) (q (q (q (w 0x1d1c3bd40cf819e 0x8f63bb823d1067 0x21563a58c0b1ac1 0x5c3bf87b30f1a) (w 0x105a11ec777047a 0x262e31f87b3873e 0x159e20884130acd 0x352601280210131)) (q (w 0x32a6c2c4ad09b1 0x1dd26dec6d90de6 0x17dc69e4dc39092 0x3734235865f0cba) (w 0x3b450945f78e6e 0x5414740ed8dbe 0x362c3c24d3d9b7a 0x340a6e2c15102b2))) (q (q (w 0x14b43bf4d03895e 0x150466a8dc7802e 0x230a6d9c78d1b66 0x1dea6e4c3350302) (w 0x11cc2688589170e 0x2fde1218bf6970f 0x2fdc3bd8d790ad9 0x2e1c3ba8dc70ee6)) (q (w 0x36b43c18db308e6 0x107c392838c970f 0x9cc2cc85970e26 0x7240a8828f0cee) (w 0xd641148203047e 0x1dcc060813d06ba 0x31143b2806b0a5a 0x16240ce87850ef6))))) (q (q (q (q (w 0x1dfc26885d91522 0x1df43c4869b002e 0x136c29f83c0871b 0x12bc052872909b2) (w 0xcc02e8cbf0dd2 0x90c6d481b50376 0xe343ba8dc5188a 0x16ac3c48b870efa)) (q (w 0x36b43c18777047a 0x1dfc6d98d990ef6 0x4dc6c3423d802e 0x36643bd823d071b) (w 0x1e0c6d980170efe 0x21543bf423d9b5a 0x1d8c3bd43c1802e 0x8f43bc82710782))) (q (q (w 0xeca11ecdb30eee 0x91c3b443b381c6 0x116c02842478486 0x105a028c3d50b9a) (w 0x34121e0c425089e 0x17ac4b645898486 0x176c6018bb68e4b 0x2c22394c6050732)) (q (w 0x31c23b4c303067e 0x1a1c160485584e2 0x2a460778d3692db 0x25ea584cbf1082d) (w 0x11a46a3497b830e 0x2fde08282ee970f 0x300e13282d106dd 0xd2a622c4b30d11)))) (q (q (q (w 0x26a21a5c1d903b6 0x145c20b4c718cfa 0x351e22c86689a6f 0x16626bcc55b1751) (w 0x2eaa0adc15b070a 0x19d42cf4599868a 0x14dc30e8d87901a 0x312e625894c9b33)) (q (w 0xef22ccc6450b31 0x36a322c94d0632 0x174c47d4dad8156 0x8b6114822c9b67) (w 0x6ea6e2c64d0cd1 0x105a3b8c7711156 0x15844954dc78a5e 0x1d8c33c89aa9257))) (q (q (w 0x14dc26e476381de 0x37464a087929b9f 0x15d26e9c71b15a5 0x8f43c34dd588d2) (w 0x1e6609787989baf 0x77a3d1c1310f45 0x14dc4a0425584aa 0x335e2a18cd69bb7)) (q (w 0x302a6eec1ed04d5 0x6941604ddf9776 0x3796098878e9bc7 0x1e0a6f3c1871abd) (w 0x187c6694cd799ae 0x284c07380ec9bd3 0x16a42c585e681db 0x17ac0a88a138b4e))))))) (q (q (q (q (q (q (w 0x270432f81bb06f2 0x27061f0824500b2 0xec433a873b09b9 0xce4363473b901a) (w 0x34f669e8a0a9bd7 0x352a074c0e91ac9 0x20d415983210636 0x1c3c1068b3c9acb)) (q (w 0xe4259ecc791332 0x37b61f783eb0026 0x1bac00284af0471 0xfac1f7801300b6) (w 0x3352009c3b11ad2 0xc7438942398a86 0x1c6c11f823306b2 0xe642014def86ba))) (q (q (w 0x332c6014df18bbe 0x177c44f4ccb85fe 0x335e28f8cd69be7 0x37d6204804307fd) (w 0x1a1c4f983611681 0x292e52589aa9683 0x1c4437180e91671 0x105a074c31b0252)) (q (w 0x16ea6fbc481091a 0x167a6fcc94d055a 0x14dc4064dfb8cde 0x249619e89249bfb) (w 0x1dca5eec24317b9 0xb346864dff981a 0x2946de4d0d833a 0x5dc1d185a69b7b)))) (q (q (q (w 0x4fe09f8b069c03 0xa3a430c88510c1 0xac40788cb102be 0x221613888c306aa) (w 0x8842e184550c91 0x1b5433f8d3b09de 0x13d42734b078da6 0x381633f8e038abe)) (q (w 0x3644e74e0792d2 0x12c427884e69c13 0x27ee31a89fa9c17 0x130a706c4a509dd) (w 0x60469948a39146 0x383e2c285a29a67 0x135a708c41f0bfd 0x2cee59d843d0cea))) (q (q (w 0x69a709c5ed0cb5 0x38562e385c5009e 0x1dfa70bc0170f01 0x13c1644e1999ae) (w 0x1e0400b8e189c37 0x387e2ad82dc9c3b 0x336c13686e10581 0xbfc0b9895906de)) (q (w 0xb2c50b8a9704fa 0x38864b28d808dc3 0x369a711c3c509cd 0x9f42518d8101e6) (w 0xcf408344a3859e 0x12e407982c3016e 0xe044c64d81850a 0x115c22a8226931b))))) (q (q (q (q (w 0x15e42bf84e7082e 0xe0454a4e258a46 0x21941b48cb6952b 0x26343c24cb786ca) (w 0x14c03486130efa 0x5a400d81c503fa 0x389e6ae86c2931b 0x6743c38e298c3e)) (q (w 0xc644ac898d02fe 0x38ae3c482cf06de 0x66c2bc857f1a15 0x342e17a82cf01ea) (w 0x7f45be898d0f11 0x6e0b482cf0036 0x19a24c6ce2b0f19 0x105c2768e2b88aa))) (q (q (w 0x148c2bc857f0b02 0x36040828cb716fa 0x36ac25f84a301be 0x1aa427f810b059e) (w 0xafc4c682f50a26 0x30141b789590036 0x41465b8a170eca 0x3604685800d05ea)) (q (w 0x36ac25f84a301be 0xb3c35484ff0216 0x654712401b8a26 0x6c1b089f31682) (w 0x360417a8105196e 0x36ac25f84a301be 0xb3c35484ff0216 0x36ac00b87810a26)))) (q (q (q (w 0x37e70b8daa8037 0xbd62ae84f51c45 0x2594251cb190019 0x13d423f83c5164e) (w 0x21e471044ff8aba 0x6c6d584bf0596 0x564476487981be 0x1ddc0f487750f0a)) (q (w 0x6c6d5855d10f2 0x148c20b852701be 0x36242e640df8a26 0x27bc4e048798b16) (w 0x1dd43be87650f12 0x37c3708776931b 0xce41c44a178036 0x7a44518a169683))) (q (q (w 0x6c06f86e10a4e 0x15745ab401b9b56 0x1a0c2e640df89ea 0x15745df46e189ce) (w 0x2d5e19b8834942f 0x1dfc3bb81e91415 0x6c3bc85270a3e 0xea42cd86bb05fe)) (q (w 0x2f4464f8401080e 0x122c20b855d0a3e 0x13d42898b0f001a 0x1c07b4b7d8a46) (w 0xf725becb7d177f 0xf442e243dd89c2 0x17b461b44e18c7e 0x1b343254c058bea)))))) (q (q (q (q (q (w 0x342e2af8a2c996f 0x36066dd804f05b5 0x24ba6c4c6871781 0x1aca4dbc177136e) (w 0x8cc5394e218bd6 0x3cc05b42318462 0x139a05bc4b9050a 0xc8c5ff4a738d0e)) (q (w 0x270623b89c09c47 0x180e38a87530c05 0xdd4712c2831609 0x1a3c3e14e2d971a) (w 0x25ac1b84e2f8d22 0x152c4064e31828e 0x23a42d44e33895a 0xa5414881510ce6))) (q (q (w 0x5c66b87e49c6b 0x219460d85e28fcb 0xb440e281cb04ca 0x306e2b1841690cb) (w 0x2884395810103ad 0x7940da4101877e 0x75a545c1551516 0x2a143aa82b304ee)) (q (w 0x40600b81010c5e 0xabc01a80a91a21 0x31dc6b58cf7056a 0x18145c44d11830e) (w 0x38e62af88a89c6f 0x384a653c325194d 0x18442d34e3b8486 0x38fe34d89a89c7b)))) (q (q (q (w 0x922720c44110d9 0x2fc6b742498e32 0x6341da85ba8e33 0x390e25584c29adf) (w 0x15d2722c3db1c15 0x13ba723c56d023e 0x11341ed4e4987b6 0x2f4c5aa894c9c97)) (q (w 0x24442614b558c3e 0x393e2a3856c9c9b 0x207255fc32f157d 0x2942728c37b0be6) (w 0x2b341df4e538c3e 0x16dc59885b4959b 0x39562af89429663 0x391272bc33719e9))) (q (q (w 0x2342722c4150ab2 0x1cb45984e598bd6 0x57437a4b318e6e 0x7ac4df4e5b91c6) (w 0x26fe2ae8bc683d7 0x136a72ec559178d 0x143c20b4e5f8ce2 0x39862c583d10d12)) (q (w 0xb542d285cf17d1 0xe8c0bb8e010596 0x162c609827d139e 0xa6449985a685ab) (w 0x309c25a82ea9267 0x31163508c449827 0x398e166819b0389 0x22c2732c48f0805))))) (q (q (q (q (w 0x34143bd4c5d98ba 0x399e3e186ac9a0b 0xb2c4f4804b1345 0x24e42364e6984fa) (w 0x345e1208d169273 0x27ea422c8450981 0xac26749fb87a2 0x39ae1cc8bb08057)) (q (w 0x11460508451012d 0x25aa736c6070b41 0x39ac5db4e6f84a2 0x233e4678da69cd7) (w 0x39c622a845909d9 0x39ce2958519082d 0x15d24b0c3d112c1 0x83468c4e758262))) (q (q (w 0x34662c385b91086 0x44273bc1e506b9 0x42273cc0ab0162 0x12d458e41098a16) (w 0xf3c03084028a17 0x39ee2fa86b2963b 0x15d42b8843d08f5 0x15662ac8c0088f7)) (q (w 0x2fa273ec3cb1b29 0x78c14a4e7f85fe 0x9c056800c9d03 0x2b63078a40804f) (w 0x290620884150a65 0x1b42112c225010d 0x2a34598495f92be 0x1c06d4a8d944a)))) (q (q (q (w 0x2cc66d68af481b7 0x2d526d6c55510a1 0x2d325aac5bb02fe 0x1932741c4f11312) (w 0xdba742c66304a6 0x34ca654c6d11952 0x38941b74e8784ee 0x3a16742866c9c4b)) (q (w 0x267a744c23b0cbd 0x4024c1c9831cde 0x12345b4499f9a22 0x94c4f98cda96d3) (w 0x3446303820499b7 0x2fae14b8beb07b5 0xf62112c45b0449 0x216a22dcdbb1b02))) (q (q (w 0x20b44104e6f866e 0x3a2e51880969043 0x2086227844d1041 0x37b2746c3250d85) (w 0x161c5314e8f8e46 0x2a165428b3894c7 0x16d259cc54917dd 0x129433a84e70756)) (q (w 0x174411085c897df 0x191c32583cb0b16 0x2c862af8b208c8f 0x2a32170c27705c1) (w 0x31ac5874a8d948a 0x333e1348cce9d23 0x18e4749c5651151 0xe0c00a84c49d2b)))))))))) (q (q (q (q (q (q (w 0xdec26044c582ca 0x27ee2e789fa9d2f 0xf0a74cc3c307d9 0x3a6e1f583f1006a) (w 0x3a762a284610ad9 0x33762c585d319b9 0xb1274fc86f0981 0x37c2750c28501e6)) (q (w 0x21b26f8c0630792 0x147420b4ea38a7a 0x36e00580da9d4b 0x2c7a753c55d082d) (w 0x88c3254ea98d42 0x162c2e981209d57 0x9421883a48243 0x17b44638d208863))) (q (q (w 0x1a0416048c78702 0x2a146024d218dae 0x2ec35786b30cde 0x2cea756c2711416) (w 0x7b410b4b3b8876 0x12e407b421785c6 0x3abe2af84e7137a 0x34b625684af1a59)) (q (w 0x3ac6471867319f9 0x3ace3ba89c10f11 0x3ad60dc82290cd5 0x18cc1ec817f089a) (w 0x173c6dd8d8105b6 0xde472c82049d6f 0x5fc6ce43ed87da 0x2e2275cc3ab0f0a)))) (q (q (q (w 0x3ae40db81511cb2 0x1de275cc7850b9e 0x3ae41f64ebb92fe 0x3acc4558eb70f1a) (w 0x1e2c3ba87650f0a 0x1df4278878119ae 0x114c58043ed89ee 0xf3c6d2445387b2)) (q (w 0x18642848ba49603 0x24ec2d081730866 0x313400683991b16 0x225a759c58b1602) (w 0x28bc5514eb78976 0x1ea412188750fea 0xbcc40187d70172 0x7e43048a47054a))) (q (q (w 0x16942d183790bd6 0x1fa413e858b02e6 0x2282401c5d11d66 0x3aac2e348758976) (w 0x2d415082b91102 0xaf437348a184fa 0x1c2a373c27d0542 0x1c2e2c581731006)) (q (w 0x25f4401c2230591 0x27c4450497d8346 0x1154171841707b2 0x9f42c585c90592) (w 0x12d433f81db0016 0x12ec05980af0972 0xb8c15c82a09143 0x2e9430c42e384fa))))) (q (q (q (q (w 0x168c21783a5145f 0x203c17c82990b4a 0x76c004858b016a 0x2cc25c84b50cfe) (w 0x22842e340b58976 0x162c05780b505c6 0x105c4f883d8816b 0xb2422a897701e6)) (q (w 0x1a9400585c90b8e 0x2d434488e105d2 0x76c0ee858b04fa 0x168c2178a2e8533) (w 0x203c14e87410b4a 0xa6437380d10156 0x1a7c17386a505d2 0x76c05a868905d6))) (q (q (w 0x1ab205ac27d0b16 0x1c2c34482998d16 0x7e415280d1015e 0x5cc61e85a30bd6) (w 0x9f42c581a303be 0x3aaa171c0b50012 0xa7436585a30c12 0xb24162868903be)) (q (w 0x9f405580af12fa 0x171c2e48455016a 0xa9225dc58b05c6 0x1b9e0b985a303f2) (w 0x1a2459288bf19c1 0x25f407980b307b2 0x12ec37381df19de 0xb8c2e485c708aa)))) (q (q (q (w 0x9f42c5800b016a 0x2d600b877e8167 0x27943bd42e38f02 0x1d04580800c8977) (w 0x5cc37385a50052 0x1c2e059827d0b16 0x12cc3d98e6d082d 0x13416482e90d12)) (q (w 0x77c13e85c307b2 0xb8c2c58ad516fe 0x5dc00648a18c6a 0x324f8c1a5117f) (w 0x6944f88a2f925e 0x2cc45085c913e3 0x28ba450c2e30b16 0x171a517c00d02ee))) (q (q (w 0xb8c059858b13e2 0x1b9c26485a493e3 0x1b2c440868902e6 0x1344be82c912ee) (w 0x162c51781a50b92 0x27c417180b304fa 0x2c04626800c8993 0x162c4f884c91142)) (q (w 0x2cc51744c98166 0xf5c6d246e78b16 0xbe431a86189143 0xe8415285a3082e) (w 0x162c00680291552 0x25dc45f85a492ef 0x68c38581df11e2 0x2cc13e85c90b8a)))))) (q (q (q (w 0x162c26488a10dce 0x48c35b861892ef 0x12dc0ef86890346 0xe84152841711e2) (w 0x5dc2d285a30e82 0x2cc13e870b001a 0xf2c2c588a10dce 0x2ce264897707a2)) (q (w 0x132605985cf0f11 0x38f235bc4b711a5 0x1b9e0bb84170742 0x1dec3c682431a09) (w 0x512469c7750e17 0x31ec46941458926 0x3475084b90596 0x9f42c586b70dce))) (q (q (w 0xf5c05985c10ba6 0x1e2a469c4c907a2 0x169c4bbc5eb0d5a 0x1a240bb83a10d16) (w 0xb2407984e3001a 0x2cc2e0827d0b16 0x169a4bec8d307ae 0x169a4f8c1770742)) (q (w 0x1a9c4408173085a 0x3425c868905d2 0x9f42c5843313e2 0x25f4469841307ae) (w 0x234e1f5877c85d3 0x162c20b84b7112d 0xba617483d104fa 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,216055242866692),(9,31133049948873632766033936),(11,712789),(13,139103321989303),(17,1955562061586669551620),(19,98417364869254),(21,70427898945374174726889620),(36,1035941177416278159),(40,69823804943402543954854023),(56,4612140924325849178129),(57,76775645027646455489609894),(63,5111761501465224958596606862622853),(64,35737148137504),(69,1148555356684542047),(70,62126769553455),(71,33247747683392912806502438),(72,9335083949869669785764),(73,382836208453361669),(74,77076068480927015890034836),(83,16107151461),(86,8892375591354986004653),(89,1044962122512392373),(90,1736791),(91,968374535534575763),(102,99516339626118),(103,959353042293014660),(105,53332421566496),(109,98966516703367),(111,1013428127551529120),(112,572019280922140745),(116,17115575176317557277088818839498670084),(118,1787980734951661572),(126,2878034374362090676251),(128,772461571086615318675224158595885870416136884858881622020),(132,12483518610),(134,8389492787),(140,563003834994483255),(144,1139537714687090857),(145,8892375605650314879142),(146,9408924955616275120230),(147,6375874583),(148,1819489987813892140),(149,8389042212),(157,140204578554060),(159,436900845800923153),(160,9408852893623251181725),(162,68009641311112967805321352),(173,454917443333464069),(176,17531343052985563626119172),(199,17531416839961858464342022),(200,59926940893229),(201,30829600855720029130375172),(216,495452588557656105),(217,1148557008100139191),(223,126455716831369),(235,216057927548972),(244,98966516178965),(245,1031448572636569773),(249,4624854909797813294788254985568404),(258,1085497268072390852),(261,1085493417432424617),(263,77078356079876674463203382),(265,14315123785353289572356),(267,12819341489),(274,16040190086),(278,97315973308454),(280,222853690697250034379781447727),(284,10469777495),(286,139103724535895),(291,756683909819277361),(292,119687788433222472697184272),(293,1148555360108077246),(298,1085469776657350801),(317,235234904478833254124061311020),(324,837771247731761301),(326,391858251249393671),(329,454892702778163205),(331,1148538315999994054),(332,16845348972),(362,5111739217637233197269572685824133),(365,1148550411634647206),(366,1148555358832697527),(367,391853304319385607),(368,549473243359535130),(369,1753300),(372,8523427204579336839349),(373,124258908332187),(374,67626274054214),(377,1031427681043259561),(378,1013428127752904905),(389,1139511872942481555),(391,5172640919135089904472349430153372),(392,1135012671898681500),(393,77078282130749907755303060),(395,972895731307806868),(399,69826370871355),(413,1148524020670898357),(415,140200686117036),(421,105565935550637),(422,76773873924016205959708820),(426,47832917008403),(452,572024230469156911),(454,9408979020804250148929),(459,7969916788280344584325),(473,69822255308813961362661463),(476,12818325536),(478,140202632265839),(480,131406270963909),(494,8486479664990051819654),(497,12818325552),(498,79172421296160),(502,69823768094976232540733540),(505,954878033323925636),(518,16979828832),(519,224306412503116),(525,6510272577),(528,1148524019999645856),(529,222657480679500),(536,116561655931021),(546,38387453479846891496267846),(547,9664208929),(548,968384434159108228),(549,972895730300788883),(552,7637744768020833730696),(553,77078245336349749439611014),(557,77077913371533560258347208),(566,55528894382121),(573,101553901355192311743774736),(574,33853465129440271045066768),(581,123709689569481),(592,1080987069898621072),(593,70125667467947571359662214),(595,490934695480574020),(605,105561640116311),(610,722987209224468274106188791845),(612,1040457420286369904),(614,15302434965),(618,8892393616748611764393),(624,9408884439714182652111),(639,8560302678328783478967),(640,9408924967160810750004),(641,140204713058529),(643,631425893486010170043717460149),(645,972894630655205523),(646,328789163828887559),(653,140204712665269),(684,1013430327178879126),(691,123160269340877),(693,508963388110798895),(695,99515802632220),(708,69826572197929),(712,1148550411030290604),(714,486444291670548557),(716,1148541613930717359),(719,495452590436966473),(727,4095641109555126394930),(763,980486898678163469707078221865),(768,574473998380395573308752715798),(769,37480722248663321169739820),(779,9335065917328211648672),(790,572024780225306694),(792,38085258954455229361668140),(802,77077211818719932001542166),(803,76775645059170552631640265),(843,140203706269819),(844,9408979019704739569882),(856,1842034374364053553),(859,1139534965237276850),(876,213856219611140),(877,70126220757660545743331415),(878,213858904293420),(879,218254266122244),(880,71939609662750368669941926),(881,222652312633348),(882,224851335888900),(883,76473007717344430653874309),(886,3350793),(887,563001636575395866),(888,10773389486384832880644),(890,8254824484),(891,3350805),(892,106115288703030),(893,9408979010356273127603),(895,3252517),(896,906210194089666827543739220009),(897,3350821),(899,3252519),(900,58337681405931764137042065),(901,139650862555177),(902,213861052039244),(903,216060075294796),(904,217707194990636),(905,222105241501740),(906,224854020571180),(907,33852284393686771224117264),(908,1787975784867209222),(909,222657145061452),(910,77077913403060406514606263),(911,9408978994412817670304),(913,3252549),(914,1031448570488528965),(916,76473450452711899523522708),(918,3252551),(919,508967238280519717),(921,218259904036963),(922,224307217989731),(923,217709342736460),(924,77077507372001861825790112),(925,88859848194340627136561192),(926,454917444138770437),(927,3318097),(928,70126147164364328548991125),(929,1031448572636463229),(930,69218973125751843936706610),(931,47833118335029),(932,55529901039657),(933,1148524020670062645),(935,495452590436704303),(941,8449626711987856973988),(942,1955562061588078952454),(943,8892362091552025682056),(944,72846230253995843654844549),(945,463918595274448951),(947,85771571437601),(948,1148557009375207613),(952,8855337954475258486820),(972,1008892084880941089),(977,1144000075715584033),(978,247607655189279776114624053254),(979,8523260544995784310824),(982,1040432131384615062),(983,1148557008704381150),(984,105015239254048),(985,1031444175731146949),(986,508942495712141344),(987,382846105198592005),(992,508963389318815791),(993,37783101318059662709833774),(1010,139103254085719),(1025,8818367923833254756502),(1028,4362526752),(1029,4362526749),(1030,463922444504809545),(1031,855785096552554646),(1032,6936804533563372576901),(1033,69827377741886),(1034,69827377741879),(1035,123709689544861),(1036,6383316631413488566420),(1037,8255086660),(1038,68726725189700),(1039,69825297276990),(1040,9408839395470833492175),(1041,463909248217432086),(1042,463922444504735766),(1043,69827377766455),(1044,1071984270166614182),(1045,572024230469492798),(1046,140203706269907),(1047,67624126308374),(1048,69825297047574),(1049,105558955188277),(1050,34088551882774),(1051,47832917008437),(1052,15101182109),(1053,1040509),(1054,130298906689572),(1055,1013428127551529110),(1056,7969952822025367494789),(1057,60480052568134),(1058,454910296508104740),(1059,101709120978984),(1060,1040457421293019305),(1061,8338387735762541396008),(1062,8560329705974398525606),(1063,8523368657784919367830),(1064,69827377872990),(1065,30240126828564),(1066,463901001746030614),(1067,1022421581367271590),(1068,101716972797992),(1069,69827377872958),(1070,140204713017532),(1071,9408852905719019782279),(1072,4685981957011764920356),(1073,9334908288592877338778),(1074,569512871483514114816647397512),(1075,1040457421158686884),(1076,9334881264245931360420),(1077,137997232881726),(1078,3320765255823988736044),(1079,27203967239142594794635270),(1080,846777897163399315),(1081,959370087072440467),(1082,1017933924859789459),(1083,855786745819873430),(1084,71939609694265668510605484),(1085,100617327526020),(1086,8781695141206178586793),(1087,9334881264245931032604),(1088,140200551833772),(1089,125352715100269),(1090,252570296601175567708568535080),(1091,9335137999664684245200),(1092,950360688727212182),(1093,46733808001044),(1094,572019281996005438),(1095,1144045712428294318),(1096,8523538487),(1097,72845197092194933510815880),(1098,8389533797),(1100,53198639728292136364343429),(1101,1148548761763078334),(1102,571992890495352870),(1103,8560320698775009566884),(1104,8560329705974398378119),(1105,5704687636),(1106,108307264643142),(1107,69823350833181),(1108,140204713033950),(1109,109960826789897),(1110,3320765255821304053764),(1111,2089249138005804045390101610545156),(1112,76171182117838041390874820),(1113,139100905971886),(1114,623994323909329235074650570885),(1115,3691421732),(1116,30226466255621554296102916),(1117,563012083076866084),(1118,572010484829143110),(1119,1031423831544316038),(1120,9335097462319832735908),(1121,34088551882790),(1122,62871706505693199774892168),(1123,4612194980716322824212),(1124,68726255427661),(1125,1126024165750956215),(1126,454892702644117542),(1127,7121271975400315388054),(1128,8523849836),(1129,109956532060228),(1130,5704687645),(1131,463926291520200745),(1132,8892344059559383851165),(1133,8412616123095850721344),(1134,1085498367650955437),(1135,77078319244940828349309135),(1136,140204578291884),(1137,68727664943149),(1138,62128917299217),(1139,55531042127945),(1140,15905824890),(1141,5704671252),(1142,46732801245204),(1143,76171219038349435975631020),(1144,1017933926738911410),(1145,68916741648332942184980616),(1146,8412616117598292582454),(1147,68727664648261),(1148,846777897297813668),(1149,77077581330138582339649705),(1150,508960089106333704),(1151,8449437548707872874653),(1152,8389042196),(1153,508960089106333764),(1154,495452588020785190),(1155,1148555359906676799),(1156,68726725189652),(1157,68727060865092),(1158,106115557138606),(1159,103915996954781),(1160,1024083),(1161,8389304388),(1162,1148548759614873695),(1163,8560320698774472466596),(1164,382843355278901268),(1165,900812295524917382),(1166,828761849185280148),(1167,591772819648234395010685583436),(1168,69825297104947),(1169,14966071328),(1170,9224241334949502181530),(1171,62129655373872),(1172,140204713033918),(1173,1148557008704381135),(1174,30240126844950),(1175,8560320698775009263749),(1176,47833453846550),(1177,5091451855366102777275151107399836),(1178,68727664943205),(1179,62870636653085369849487502),(1180,68726255165481),(1181,1126024165952250003),(1182,85767611670581),(1183,35737819324454),(1184,6510329885),(1185,1013431976379195542),(1186,1085493418036633764),(1187,1085498367650930864),(1188,13825794191),(1189,60480052420678),(1190,495452589698629654),(1191,7121298997548305088657),(1192,9408708775686396182673),(1193,574473397053909698367259582633),(1194,572024230469492830),(1195,596759340850327303037004316812),(1196,106115691372716),(1197,14362534021),(1198,77077544414117043620905126),(1199,5172633491493489124119296555090064),(1200,8523409190731657134287),(1201,1013430327178879174),(1202,999917878961954963),(1203,972895730301067411),(1204,9408965501208202059959),(1205,106115557081245),(1206,950363987329343654),(1207,60480052568102),(1208,8412562077158187901096),(1209,8301904129064263073949),(1210,896317493198864519),(1211,16913375354),(1212,38387490413869084560539692),(1213,3800452665382795665449),(1215,69827377684535),(1216,9408924951217289207968),(1217,7121271975399375741073),(1218,67627347927110),(1219,68727664844845),(1220,8892344072205848141984),(1221,77077839584557265688633541),(1222,1080989818073448592),(1223,508946894631018513),(1224,631422266376491898638158921885),(1225,9335137994716411928752),(1226,8892199941622528925856),(1227,8523251547150365376687),(1228,463926292795432998),(1229,131398552535110),(1230,77077839584549018143350918),(1231,6328005190341552690588798599800251839134675065161369608568836),(1232,69827377684542),(1233,9408708773487305965734),(1234,846777897163235461),(1235,105014636109975),(1236,1139548160853319868),(1237,463918595878494230),(1238,1044962122310688903),(1239,572025879736934494),(1240,70126147164342885991891080),(1241,140203706310846),(1242,1022420481855627428),(1243,70126147105802138955186309),(1244,1148555356685082799),(1245,8892402626148500578480),(1246,9408852906269715513494),(1247,8302007728900404797575),(1248,72543998542330374161506321),(1249,1085473625350774944),(1250,508966136420106257),(1251,8523224525002509566087),(1252,869299744128032949),(1253,8892199939423304261792),(1254,495452589698654246),(1255,8449437547608159715461),(1256,1076461478293684399),(1257,9408978992213794414773),(1258,828762948898250902),(1259,70126220906302428157116551),(1260,9408852906269715611798),(1261,382835107867820037),(1262,572019282331623472),(1263,1148555358832672879),(1264,828762948696850495),(1265,56631627399206),(1266,69827377684545),(1267,131951059410985),(1268,1148524020133961878),(1269,1148550412104114353),(1270,116558702747783),(1271,131954818285649),(1273,139101174472878),(1274,1135011022027219100),(1275,8892402627798036652237),(1276,140203706007731),(1277,1085494519158989007),(1278,7342632904285098229892),(1279,1148550411030347948),(1280,1148539959025000470),(1281,309519165997544756919897989124),(1282,1130533264211607716),(1283,140202833862860),(1284,69824827285557),(1285,3691421716),(1286,9408668240540568223894),(1287,8523358240),(1288,1837530776884461658),(1289,72544257071514820376068260),(1290,33853944789819433645621292),(1291,8302007728900203085969),(1292,563012082606710825),(1293,846777897163571333),(1294,14315051745353585434628),(1295,68726725320740),(1296,3136320334185749331972),(1297,508960089106317320),(1298,62128917159968),(1299,6936804533558808584260),(1300,46733808017428),(1301,31131979875570177766735876),(1302,140204712902846),(1303,70126147164364877029589126),(1304,106115355779217),(1305,8523620384),(1306,69825498669118),(1307,1837530776884428881),(1308,495452590638030889),(1309,6510305312),(1310,62126769381408),(1311,1076477972109123721),(1312,138553499181212),(1313,224307956162592),(1314,69825498669088),(1315,869298094457921700),(1316,131957302001836),(1317,3800421132488084480022),(1318,62126769496081),(1319,463924642386993193),(1320,69826371133495),(1321,65289669037080275546341511),(1322,9408812373322977894601),(1323,16617114660564635238629881849370001412),(1324,62871559003799854209179781),(1325,869299193969549462),(1326,8523595835),(1327,8523620411),(1328,8560226109437797523465),(1329,563012082741321796),(1330,69827377897573),(1331,53331683303456),(1332,15053106181727964635217),(1333,250091091644622525645818544165),(1334,1024059),(1335,508963389318750249),(1336,69827176046639),(1337,999917878962077875),(1338,1040453574143418569),(1339,508967237542346769),(1340,869298094457921684),(1341,999917329072070806),(1342,9408924967160811806901),(1343,968374535333134468),(1344,118209782145156),(1345,247725470584791078),(1346,463924641380319239),(1347,572025878461669447),(1348,9408974517205159870566),(1349,463926289976598566),(1350,2576145827361901149871010155659296),(1351,1139516820879220884),(1352,463922444504588329),(1353,9408924972660920287408),(1354,486445391383535689),(1355,1139516820879220900),(1356,140202699579596),(1357,15053052120388346691657),(1358,2515296119950599907164331102814244),(1359,30225285519868054475153412),(1360,1148550411634589886),(1361,8781695141208057897161),(1362,9408924972111030313161),(1363,69823350923296),(1365,4362559520),(1366,68726255099940),(1367,76473450488747290592059524),(1368,22542538678277),(1369,8389009453),(1370,117110136283270),(1371,999917878962077719),(1372,972895727079120967),(1373,53330542067735),(1374,972895723387936791),(1375,69826370822199),(1376,623989487689483388551901184148),(1377,1148557009375469775),(1378,9408979020804250853557),(1379,68725181653069),(1380,33853944789827131569438764),(1381,626470504595802700874704461969),(1382,27204004132632391682940934),(1383,5172633490890096238072543470485671),(1384,1024091),(1385,1819489987478298665),(1387,77077913371529712034717846),(1388,67708037221178443036164246),(1389,1148548762098712766),(1390,7969961829224622252167),(1391,1148555358832615596),(1392,9408979020803646873781),(1393,6107603012),(1394,1148550411030372524),(1395,959372835784401053),(1396,14905473675745324285998),(1397,463926292258414633),(1398,9408924972109419585712),(1399,9408924972109419585729),(1400,70126220906306276918108296),(1401,72846304000439192561197192),(1402,68916741670855888258367620),(1403,1139543212245352635),(1404,76473265962750964663812252),(1405,65289853518002666210902024),(1406,1824027674583752780),(1407,906210194089666827543604756526),(1409,53331481591825),(1410,132504104681649),(1411,77077876437505318000713878),(1412,77077913376031111900635312),(1413,572019281996005441),(1414,999917328869679127),(1415,981902929958609095),(1416,72845455265533976401526924),(1417,968391031363379333),(1418,70125667467949770584162437),(1419,8389492827),(1420,8560262142083443769477),(1421,574473094970082798742581878982),(1422,70126220870269782511984775),(1423,9408965509455546138830),(1424,77078356133924276428005582),(1425,67103352950434537419497510),(1427,8191327264457543311495),(1428,7859141737249454276765),(1429,2056317),(1430,9408879935013768323241),(1431,53331616145440),(1432,4624924244112600568747583270477956),(1433,1035913683047817271),(1434,277331515718200808123054522372),(1435,463906499438460975),(1436,69826371133505),(1437,56630687965263),(1438,2555860939762476901350322098241609),(1439,68010120926460533521105029),(1440,69827176570927),(1441,68723033915437),(1442,9408839381171141664806),(1443,1076486768202145926),(1444,1076488417469587590),(1445,123709354000588),(1446,15101239502),(1447,6510272544),(1448,515044718053547161499015979150),(1449,53332622712861),(1450,3732416491514292774937048946237510),(1451,69822679785494),(1452,7969916788280345002120),(1453,1035950524204638342),(1454,122601385640006),(1455,9335137974922451017888),(1456,68726255427657),(1457,563012082606973001),(1458,1148550411634352305),(1459,454910296508121096),(1460,8892375604549394178224),(1461,8523620381),(1462,508960090515644448),(1463,508963389319012425),(1464,9408708775686396280992),(1465,131399223705680),(1466,14966595681),(1467,1085491219885859022),(1468,30225949719762040749342724),(1469,65289853518034010883276933),(1470,626465669888761023325329875090),(1471,8892375604550803300525),(1472,6936804533558808584265),(1473,62128917299273),(1474,53332153073696),(1475,454916893846347846),(1476,1085497268072390820),(1477,972895731307823254),(1478,69520245219352135872135336),(1479,77078355922233101225754797),(1480,9408839377876499710124),(1481,1035925232349929606),(1482,569509848836932696514374058118),(1483,8892393620598513279152),(1484,8449437547608159789189),(1485,68723839180832),(1486,8892344075504382976160),(1487,1126026915805282482),(1488,6510272541),(1489,35737819324438),(1491,9408884439714182586569),(1492,1148555360108077278),(1493,1148548761964372158),(1494,1148550411231813822),(1495,46732935602205),(1496,70126147096801536703266948),(1497,9408879933364501004454),(1498,8449478083853298245780),(1499,8449581680390569533588),(1500,5132046386948807711423298992128176),(1501,1148557008569901247),(1502,8707908163812835532964),(1503,100065692762245),(1504,972894631594926228),(1505,6510329921),(1506,292768063391268881),(1507,999917878962176135),(1508,53330676531248),(1509,53330676473904),(1510,9335137996365948010660),(1511,1044961022799544357),(1512,1130525566757953671),(1513,572025879736934462),(1514,8892402629995650343087),(1515,138554573168781),(1516,8449581680389965119635),(1517,60480052314163),(1518,572019279445549097),(1519,83017289097266),(1520,8781695141207319584934),(1521,571992890495352854),(1522,680113367083835445),(1523,508967235931873297),(1524,1135039063399170237),(1525,631418941461512557183219908808),(1526,508967236401635369),(1527,8191327264451435749459),(1528,9408924972659309617328),(1529,8892362086054467592393),(1530,1062977070777794597),(1531,619035913110468662295442718866),(1532,1049465172316979241),(1533,9408924972659376775344),(1534,569519521424225367597751271558),(1535,6510092350),(1536,999919528296767638),(1537,8892199942722308972713),(1538,309519165997378108338374590470),(1539,62126769381405),(1540,13503584177088541343783),(1541,140204712779966),(1542,8523358237),(1543,828762948898160788),(1544,569510755752680858218204119208),(1545,8338887690853832376467),(1546,65289853509024612403519621),(1547,586853704731496090487578239174),(1548,423386197419933718),(1549,1148540514956067020),(1550,9408924972660920205478),(1551,38386715538020300621275180),(1552,1080995317645164711),(1553,1842018980395655174),(1554,71636529450430094686429326),(1555,959366236768223379),(1556,9408681751339047633046),(1557,423386197889835030),(1558,1085494517682479270),(1559,131957436235919),(1560,9261134820897629528224),(1561,391858251249369095),(1562,9408979020804318355649),(1563,30225101070441715888963590),(1564,4362584093),(1565,851279296895164548),(1567,1031442526463664276),(1568,1148557009375518910),(1569,15089760920264280948740),(1570,1148542164492001458),(1571,1071983720276877513),(1572,490936345016475718),(1573,77076031227103613777657878),(1574,8560320698774204096645),(1575,1130525566690705558),(1576,77077802650529023699435670),(1577,1004372544080191591),(1578,572025879535558743),(1579,631425591254555267487008948396),(1580,9335137994714801250492),(1581,70124486732196270763475077),(1582,76171182117838041390915780),(1583,855786745887121574),(1584,1067459227310989472),(1585,1148557008704118973),(1586,1148557009173881015),(1587,116561655931045),(1588,9408979020804653899959),(1589,9335137996365679403184),(1590,140202632265851),(1591,55529028624425),(1592,1139543212245672124),(1593,8892393620597372477615),(1594,1126026365982359730),(1595,56628540219439),(1596,495452590638293065),(1598,139103322194126),(1599,16980385998),(1600,1148538315932745878),(1601,247613700408777254503784169476),(1602,30239120080915),(1603,47832447107091),(1604,563017029335531597),(1605,1918587496001439842308),(1606,88255274414892394825711620),(1607,53331213131793),(1608,3984951635166512840726),(1609,563012082741321764),(1610,139101174472756),(1611,9408852905719624155286),(1612,62127776063527),(1613,131400163139639),(1614,999917878961823879),(1615,999917878961578119),(1616,70126220825214540153888823),(1617,1040455223679312073),(1618,10469515297),(1619,572017630178107414),(1620,5172633491494854255243294378787000),(1621,38386900045993434027507756),(1622,1013429776953213073),(1623,4169401049959085973511),(1624,30829305680793252013326340),(1625,8523620417),(1626,18611017558423014092934938014148599854),(1627,8855513638300898812078),(1628,1071983720276615337),(1629,27203967239144242988359686),(1630,8892402627796626940069),(1631,2656412220204165152772),(1632,7121271975400583823526),(1633,508967237542551600),(1634,7969930299079227113481),(1635,16980230301),(1636,6936804533563036868742),(1637,9335137974922383892649),(1638,626470506366942365417737789616),(1639,8892199942722308776081),(1640,495452587550883862),(1641,495452587550908438),(1642,10469777502),(1643,16980287575),(1644,55528894382125),(1645,1139543212245393585),(1646,1040457422433755271),(1647,1918587497101152796676),(1649,9408979020254427988142),(1650,68725181423645),(1651,9408965508355497320620),(1652,4868293345967529398097962876371080),(1653,1071983720074371111),(1654,963883583378350217),(1655,9408884439714383716527),(1656,34156250045217882449068076),(1657,3800484190580187258921),(1658,463904850171043881),(1659,463901001410486280),(1660,6510215185),(1661,8523620432),(1662,29140413947945),(1663,4827785482278566801817606686490711),(1664,954875284611965077),(1665,51682885427219),(1666,12885942320),(1667,572008833883758630),(1668,427876053151957025),(1669,1148557008301646014),(1670,1040435979809628329),(1671,31131795439656287464644612),(1672,1085494519158907076),(1673,3800484189480675614761),(1674,161082346160172),(1675,4362412049),(1676,311994743623349224523654709292),(1677,1035941177416278183),(1678,3689691127350883926025),(1679,4612194981816908029993),(1680,77077802650515278864507046),(1681,14160666644),(1682,8302034750498370273430),(1683,3959857188),(1684,572024229798355023),(1685,55528894308372),(1686,2292127711867563191954186176897030),(1687,549493036112338963),(1688,14646962515047495122948),(1689,17531453724441157293981700),(1690,62126769553449),(1691,139102516789452),(1692,8389492795),(1693,1130507972356915350),(1694,25389471592473590640033798),(1695,140204712763580),(1696,4612194981816908292169),(1697,62126769553453),(1698,549473243359518746),(1699,8892393615649570152624),(1700,7674732831760427630725),(1701,30829748429675369062522886),(1702,68727664943181),(1703,52232104517700),(1704,572019281995808830),(1705,139102852391118),(1706,8892402629996791070865),(1707,4362584081),(1708,29140413980717),(1709,454910296507981865),(1710,67627347927078),(1711,572019281996005414),(1712,16980287694),(1713,53332152950839),(1714,2068966728402263082455494190874630),(1715,51682885427238),(1716,56630687752199),(1717,56631426015279),(1718,292768064330965033),(1719,495452588758982663),(1720,62128782958640),(1721,1148557007093506231),(1722,454889953395015685),(1723,37936372719621),(1724,9408965510005369086171),(1725,55531042127949),(1726,9334921797192467095585),(1727,727939572700690847966047551493),(1728,1148550411634647175),(1729,17046183968),(1730,51683154124822),(1731,495452590168531017),(1732,972894631259168916),(1733,1040457422299799716),(1734,508966136890007569),(1735,3959857172),(1736,15100780668),(1737,8322285596),(1738,72846304040972138493558980),(1739,1819484489450373164),(1740,1076482913400971337),(1741,9335083949870810767524),(1742,1044962122512515238),(1743,16980287584),(1744,106111328813108),(1745,69277554573364),(1747,7121271975400583823510),(1748,26391030702085),(1749,16980385876),(1750,69827377872983),(1751,2064511),(1752,1783486479226732583),(1753,77077544427643235665805481),(1754,490917101146767368),(1755,16980385820),(1756,1139534406487547925),(1757,1148550411634647238),(1758,3099179117818564100100),(1759,8560329707623531487365),(1760,9335083949869669654692),(1761,1040457421293019176),(1762,628946386445504106124769886382),(1763,139102852333725),(1764,571987392802971689),(1765,3763586205431351590988),(1766,1783487578738401321),(1767,122601385541654),(1768,900805693891395656),(1769,27203708975713964821717033),(1770,53331481927712),(1771,139100301344855),(1772,9408699766837807055016),(1773,14966071325),(1774,8855301950424768430248),(1775,1148557008570015937),(1776,1148524020133707828),(1777,8523251547150365376647),(1778,819740900598399009),(1779,4685981958111276490793),(1780,4685981958108659130390),(1781,69826371108911),(1782,97926681115946059326627910),(1783,4169369527510876299296),(1784,69218862422775455957721223),(1785,8449626716386238996644),(1786,8560262142083443753095),(1787,132505782591689),(1788,4058747614811174461495),(1789,554003234219024457),(1790,1004359347591594057),(1791,10470023233),(1792,8707894651364685815941),(1793,9408852905719624179910),(1794,9408970004807829496006),(1795,77077323003650213278130359),(1796,8449568153646822473861),(1797,1013431976379195590),(1798,999917328065019987),(1799,1062977070777532515),(1800,13429734148748914237484),(1801,563012083211083824),(1802,71939646596776408078729384),(1803,1753173),(1804,16979255380),(1805,7342659925882862485639),(1806,2072790),(1807,9408965501208470495415),(1808,1941629),(1809,6510092343),(1810,72844901930781155305906355),(1811,572017632728301606),(1812,572019281995743270),(1813,8892393607403165769904),(1814,4888630225235805235014556894691488),(1815,4612240023311276949550),(1816,8301904132363334828189),(1817,572013783632502857),(1818,8560320682276428357652),(1819,1139543212379906212),(1820,1148557009174143191),(1821,4612194985665198825513),(1823,1148557009375502524),(1824,28715308972093318854197292),(1825,5704417299),(1826,69521536649080877033783430),(1827,6510215231),(1828,569519521387309359252768997510),(1829,1035942826683719814),(1830,8389304340),(1831,6510215247),(1832,563012081533165641),(1833,572019281996030007),(1834,1148541614467752086),(1835,572013781216305193),(1836,15905841277),(1837,563012082606710829),(1838,8302021240249378291847),(1839,67625804152854),(1840,571997517086064444304044474523),(1841,55315034761450421757214855),(1842,70125261608051102956265608),(1843,37783433377467387991244846),(1844,1148524020133961863),(1845,4706086069875033720009534223843460),(1847,69827377872951),(1848,1076479072627450006),(1849,14295875741),(1850,6510215197),(1851,59927746158624),(1852,6936696433976968110220),(1853,8389533741),(1854,72846304040972139433107652),(1855,8855504620655411175605),(1856,29140346839060),(1857,1085491219684565152),(1858,628946386445513125418786996417),(1859,16624611785777595736539140),(1860,508966136889843753),(1861,58337533705856942135672968),(1862,572024230267854903),(1863,119989577323913041765015622),(1864,5132046386948807724935747141689520),(1865,1148557009174061263),(1866,1148557009375387855),(1867,46734747738185),(1868,807167736395659413863899660294),(1869,98531217821736868141146180),(1870,69825498570825),(1871,27203967257159742351622150),(1872,968375087236694163),(1873,29319956358351318570876972),(1874,123709689602254),(1875,1013432526336352460),(1876,9408920467961177399502),(1877,1144046262788145343),(1878,37783101291018821814255645),(1879,77077323008161509486805126),(1880,563012079385419817),(1882,72846562326909959033634824),(1883,124259512238227),(1885,100064081977431)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2c4ba80f90589 0xba470b489784fa 0x272416042e98efe 0x9f4165889710e6) (w 0x1ea44d087aa912f 0x220466b83570486 0x33fa3d4c1d90632 0x162c1ab835d023e)) (q (w 0x9f405985c10b7a 0x115c1138229023f 0x1ea4164804d07b2 0x16f42e985d104fa) (w 0x132405985c105d2 0x91c0fb809a844f 0x24ec173811f03be 0x113416a800d00de))) (q (q (w 0x1341ec841108ae 0x162c16082c90536 0x377426485d104fa 0x174c2e082e9112e) (w 0x2cc2e782271166 0x89e1218774823f 0x47c18c824786ae 0x47e26480b30ba6)) (q (w 0x132405985d3044d 0x1ea603e8ce8844f 0x13ec3b885210afe 0xb540a881731236) (w 0x104422682a50056 0x136c1ec8ab5094a 0xeac13e80e3009a 0x47c3ba8cd7112e)))) (q (q (q (w 0x174c2e785c105d2 0xb2208fc0b30ba2 0x89c13e811f07c6 0x1dec3c080b30b82) (w 0xba405985c1112e 0x14242198416823f 0x14ac08342279c02 0x304c73083d98a1e)) (q (w 0x89c00680f3184e 0xf5c1e884b10d12 0x9f42c582e9023e 0x1a9c2968106823f) (w 0x143c1ec84170aca 0x3cc6138c1309de 0x9f42588689023e 0x10cc5f442278b16))) (q (q (w 0x5dc70082a50d6a 0x11643648eaa85d3 0x69427785cd0592 0x36417443d981ea) (w 0xba4113800c85d3 0x162c258868907b2 0x47c05985cf04fa 0x5cc18482a4844f)) (q (w 0x21e40d1880285d3 0xf6608f827d03be 0x5cc1528307020d 0x309c609850f07b2) (w 0x162c49d80d104fa 0x1dec68b8764820f 0x274443c43e38eea 0x2474178890d0b83))))) (q (q (q (q (w 0x47c13e82cb14f2 0xb9c2e081de8d93 0x9f4439891d0ee3 0x162c49d80d1023e) (w 0x1dd438587888f57 0x47c15e895d0e17 0x174c08380d10d92 0x24ec17380b30b9e)) (q (w 0x53a401c7ab0b16 0x7dc04d80970b02 0x1bc401830703da 0xaf42e682250012) (w 0x2c08f858b0f56 0x41c06886c907c6 0x41e05985d10ba6 0x1474290857d0f51))) (q (q (w 0x5cc01584fb0afe 0x9f41f18107054a 0x1bc25a82270b9e 0x2cc2e8800b0ba6) (w 0xae06886c90012 0x192a037c6a312b9 0x262a083c6a7082a 0x6942e681070d42)) (q (w 0x7e44998e01001a 0x76c0b982a5060e 0x173c13e858b03b2 0x41e015811f0166) (w 0x2cc2e785d30e15 0x9f4344811f00de 0x22fc152414f8b16 0x16fc0d2887905ce)))) (q (q (q (w 0x47c0598107029e 0x162c13e86890056 0x77c3218d52820f 0x1a7434f82e910f2) (w 0x9f4344811f020e 0x1dc415041078b16 0x162c3448107123a 0x1e2a083c11f04fa)) (q (w 0x53e3bd832b10b6 0x190c3c684170a52 0x21e40ef861d0c82 0x7de08384b3023e) (w 0x1dd43c48c070ee5 0xbde0a882a505ee 0x2fb407183e709b5 0x1734440861d0592))) (q (q (w 0x6d44f2817f0f1a 0x335c121878b0376 0x1e043ba877d0f12 0x174413e858b05ee) (w 0x47c05985cf0ba6 0x7dc08384a5044e 0x5cc3ad41078ef6 0x162c1cf810705ef)) (q (w 0x90c32d41078d92 0xb0414d8bf687c7 0x77432586a31102 0x1e3214dc1a504fa) (w 0xb2c14e8d9b029e 0xa6c4ae81df13a2 0x340d285cd0c3a 0x9f408380d901ae)))))) (q (q (q (q (q (w 0xac08f80b30b9e 0xe7c17b84130822 0x220475541078b16 0x24340b98a46829f) (w 0x311420b429b92b2 0x36b43c5429d8c7e 0x89c3c0878d19ae 0x6942e6829d0c3a)) (q (w 0x162c13e8107023e 0x184c17c81f6844f 0x380416a86c9054a 0x89c00680d902ee) (w 0xac13e858b020e 0x378c4e8829a8057 0x6942e6827d0596 0xa6a083c11f0b16))) (q (q (w 0x7de165880f13aa 0xbc448682fb0b81 0x7dc055800d1436 0x9f416586c9020e) (w 0x3d44e34107823e 0x143c64b86a683ef 0x2dc34484fd05d6 0x9f43c084b912ce)) (q (w 0x3cc3c040b7802e 0x17442c58017016e 0x2de015811f0166 0x273c00680f51c2d) (w 0x3d43c0422784fa 0x8946a4898c853b 0x5dc2d38a3d025a 0x117c2f5829d001a)))) (q (q (q (w 0x173430e8bed0cb6 0x17442c58227057a 0x173c1218017023e 0x2dc05985d30992) (w 0x244c39286b2844f 0xb2214ec58b0f16 0x5fc02885cd029e 0x6ec0da800d00a6)) (q (w 0x162c0a8817702e6 0x47c05985cf04fa 0x90c05b8227053a 0x28341a640518992) (w 0x1dd205bc27d123a 0x1dfc05985d300a2 0x39343c540518056 0xac3bf814f8172))) (q (q (w 0x146083877b00a2 0x89e0d182bd10d1 0x169c309886303bd 0x33401482bb020a) (w 0x190c45982a5053e 0x5dc37382270b9a 0x162c35b80f5001a 0xb8c028811f04fa)) (q (w 0x3cc17140298056 0xbda014c02b0052 0x15741ec8417085a 0x1a2427784fd0d3e) (w 0xb8c35b84b912ce 0x174408f802b0052 0x162c13e80510166 0x173475582c8844f))))) (q (q (q (q (w 0x1adc373800d034a 0x47c015802905c6 0x9f402880b30b9e 0x370214ec2270b16) (w 0xf8c3e642d582e6 0x2e43ba84c30fce 0x1aec2f5859d054a 0x9f430e86431166)) (q (w 0x157427784a50cfe 0x14401482e3053a 0x47c2e7802b020e 0x2fda083c0b30ba6) (w 0xa9415c83d9019a 0x1aec0bb8a1b0c26 0x68c0d288b3001a 0x13bc33f81070b9a))) (q (q (w 0xa417186b70aba 0x9f4028811f0056 0x41e14e82270b16 0x14c40bb80cd0549) (w 0x68c0d288b3001a 0x41c27e8e710b9a 0xb8c35b829d0822 0x174408f802b0052)) (q (w 0x162c13e80510166 0x1b341644107844e 0x1b9c00681a50b9a 0xa417186b70aca) (w 0x9f4028811f0056 0xa7608382270b16 0x220437380dd05d1 0x13f4685892b0a4e)))) (q (q (q (w 0x89c083829d09da 0x14401482e30d6e 0x2cc2e8811f0056 0x242014c58b04fa) (w 0xae35d842d1876 0x484028c6110d36 0xa42c582c91102 0x4840154091834a)) (q (w 0x1a6c014858b1102 0x16f4494402b8c22 0x2ce308858b0b46 0x217461d81f11b65) (w 0xa42c5802b0166 0x2124028402b8c22 0x162c04882830056 0x13ea015c4170052))) (q (q (w 0x17242e884f90a3e 0x162c015804d01ea 0x147427d402b834a 0x174420b80f509f2) (w 0x1460d2858b0b92 0xdcc09685710f05 0x14dc36682c705ae 0x147427d84b109de)) (q (w 0x6942e685c90ba2 0x24642480290b16 0x2ce34486cb0591 0x242083c1330ed9) (w 0x169c61d817903d6 0x212420b80290f66 0x24600680510b16 0x1a1c27c8c9709f9))))))) (q (q (q (q (q (q (w 0x325a08fc3430592 0x13e427e82d71112 0xa40288091023e 0x162c2e485d11092) (w 0xfb2028c00d034a 0x12f456f857b0132 0x3d401f804509f6 0x1bc14188cb0592)) (q (w 0x185421481df1102 0x1744320805117ae 0x163c2e488490b9a 0xac20b81a50b16) (w 0x1ecc2d0402b801a 0x5ac61481de80a3 0x2462e9886719de 0xf5c1e7851d09f1))) (q (q (w 0x13ec006802b082e 0x3401583cf07ae 0x341eb82e28057 0x362429580da823f) (w 0xb246ec89fc8243 0x694014811f0242 0x34026802b082e 0x47e3d980908057)) (q (w 0xa0c2d1816b11f5 0x162c04880b3085e 0x47c25e8cb90ba6 0x6941eb804d0056) (w 0x2eca015c00d082e 0x36a048c1a507aa 0x2ce25984cf0a32 0x21b208fc4a90ddd)))) (q (q (q (w 0xd643598203083a 0x4865cd8a6d06ba 0x38da0bcc149142d 0x7ae302820518ce) (w 0x210a0f8c6731139 0x1b5a113c9e31812 0xa76345866f1336 0x1b8c468837f094d)) (q (w 0xae631589790e26 0xb5e1ab81e50d59 0x134c13b85af0231 0xd54525854b0572) (w 0x4666b483b11026 0x340c40684ad0571 0x35a408c832f0d7e 0x107462441198762))) (q (q (w 0x84442842b991a2 0x174c6df42eb9026 0xd361118cb685ef 0x26da1bfc04d07b9) (w 0x1a8470f43d581b2 0xf7625b8e5c87b3 0x39f21f1c5db16d1 0x159441043ed89ea)) (q (w 0xa6e1a0829a8853 0x141a037c67d00dd 0xe0442244a78bb6 0xc3e1878310896f) (w 0x2702118c2311969 0x8640434311835a 0x2a4a10cc0a10132 0x17ac5fa44bd892e))))) (q (q (q (q (w 0xde4264c6b30256 0x13e63a3877889a7 0x1a944b581031249 0x143e1ca8d108a0f) (w 0x199c2e382151c29 0x15ee3508d788a63 0x100a2c0c97f0f15 0x220462f459d873a)) (q (w 0x16f6584878c8b5f 0x171a2e0cb651525 0x184633e88e1042a 0x22da325cdcb0cf5) (w 0x399a352c8d103ce 0xe5420b46bf8d1a 0xfb61f689fb1946 0x339a364c485082d))) (q (q (w 0x1b2e0ed81dd0c92 0x1b9e00580f31c91 0x6d2385c2cb1981 0xe742d247259506) (w 0x174442647478ba2 0x28144d4475b8b16 0x157c5e3476d8c0a 0x5bc1f985308ee3)) (q (w 0x2e242c585c502ee 0x2f12102c5cf040a 0x127458843f38272 0x11062208a868a63) (w 0x1ea621f843d10a1 0x1eae10482110b75 0x2c6a3f3c64111c1 0x208a401c3ff085a)))) (q (q (q (w 0x14945874821830e 0x21360348c5a908b 0x3a2431c171039d 0xe5473240e9966e) (w 0x257c618826c90cf 0xd0c1ba837103da 0x9b60ab86e483db 0x21ba1b8c48b1631)) (q (w 0x131c26184a90956 0x21be13e82c490d3 0x2e3a43cc3c9080d 0xe0426343038606) (w 0x7ec21b861a9113 0x10de2fd88d083f7 0x33e244bc54105d5 0x22c32e48bf88f2))) (q (q (w 0x1c3450e408b8ada 0x17b458b8a3691f7 0x249649882b09237 0x952495c9d11719) (w 0x1a458a425584c2 0x2ec400f889e84c3 0x11842b949318d06 0x192447086d69267)) (q (w 0x103c2ff8b1692bb 0xc7c436495f8ea6 0x32625580c892eb 0x19fc2528b5d0dad) (w 0x77c47088ca92fb 0x13bc2e186d69197 0x7f621881fc8b87 0x15d2218cb3b081d)))))) (q (q (q (q (q (w 0x81c2dd41218242 0x16ee3d5835b0402 0x262e2b6841d0d55 0x123c4c6c07b0139) (w 0x218e0348862936f 0x5060a0898303d9 0x19d41598b0d0b71 0x1b720f6c679094a)) (q (w 0x11cc67d49838642 0x1a5419782e09383 0x271e2fa8e8885c3 0x4824e4c6070ccd) (w 0x1040d549cf827a 0x27c620a8ea893ab 0x2c12024c4570091 0x99417f8cdb12e2))) (q (q (w 0x1c960c0872488af 0x38524b8ccdb1325 0x285e319858b0b9e 0x1fc250ec90d0eed) (w 0x17542e047f19882 0x7c436145c1892e 0x1e2a0f8c325030e 0x26fc20b4a4799ae)) (q (w 0x173c5bf49bf87ba 0x9741b94a4b8b16 0x1a843694a7985f6 0xb9e17381de9507) (w 0x1dda316c62d12a9 0x9e474343138626 0xbfc22b837692ab 0x2aa62b189f0950f)))) (q (q (q (w 0x2cd256ac21d0355 0x1acc2c98adf883e 0x31c2608b430256 0x9c435789010ce2) (w 0x2c260718b569603 0xffa586c5631801 0x238417743c98792 0x1412588c1df067e)) (q (w 0xb2c3bb4b15895a 0x13c02084009637 0x2c960268400809f 0x218c130884d0c35) (w 0xb3c13285e1172e 0x1642130c4970036 0xb945c6484d8abe 0x3042172c9f5062a))) (q (q (w 0x10cc30d43159c4a 0x24ac13e82e490c7 0xda45cb86690baa 0x2c624fac4970036) (w 0x19aa59ac5d50796 0x2d5e24b84ff0c9a 0x2d762ae8e0b0a69 0x19344478411082a)) (q (w 0xf142ae845c911f 0x1e2c484877e96d3 0xfec288802d0172 0x2da420b896307ea) (w 0x17ac30781fb03ea 0x2145ab888f0cd2 0xd944ac83430682 0x1c4ca83150292))))) (q (q (q (q (w 0x125c59a801b11b2 0x19a2016c4f504c2 0xd041af81f9111e 0x21624b801b12b2) (w 0xd7e12983691c59 0x19a44fa81d9111d 0xda61ba84970036 0xfd600d81f910c5)) (q (w 0x2364042835f06d1 0x1b54340892a86bf 0xda61a1855f12d2 0x5dc3b0801d181d) (w 0xd7c0fc83f505ca 0xda446c801b062a 0x13d41308497166a 0x2d5c2ed802c85cb))) (q (q (w 0xcf41a08085160a 0x98446c836905ca 0xb624b84f5166a 0x51c28a8989102d) (w 0x1dcc672877e810b 0x20ec3c642e58f16 0x6c1afc78b062b 0x10541e28b5c86d3)) (q (w 0x7a414a43f58822 0x255c0a887770efe 0xd9c056851d086a 0x21345ce841704be) (w 0xd0c2af83d90daa 0xb2c04283f506d2 0xb600d84f5005a 0xb8a042c25f0159)))) (q (q (q (w 0x105a1b3c51d005a 0xfee1a183d9175a 0x2e521e3c3c71b29 0x1e321b2c36506d6) (w 0x19a42f5878b11a2 0x11542c1895b06ca 0xfec003849716b6 0x2d2c1e382610036)) (q (w 0x2c52130c4f70736 0xce42fc886d01fa 0x204c46889870662 0x1e143c685550d1a) (w 0x6c3c587810ee6 0x10e41308b190bb6 0x125c27b85211696 0xb41b382e307f6))) (q (q (w 0x5c3ca402d8f12 0x270c3bb40fd8f2e 0x10401f82c684c3 0x1e241fd836886cb) (w 0xb24216804e86cf 0x2b7434380f5092e 0x183c6e2436989ea 0xcf44ac8341160a)) (q (w 0x3d442f8369078f 0xf1a1b4c411092e 0x1a9c63a43c78822 0x6a45c981dd07c6) (w 0xf1c16484130036 0x125c25c84f513b2 0xda4006828501e6 0xf1c16182cf0b56)))))))) (q (q (q (q (q (q (q (w 0xa1407984b913b2 0x125c2d58369001a 0x17543c341dd89ea 0x200472c8e8486d3) (w 0x104424b801b0ffe 0xf8e1b48085109a 0x1a1c00680410591 0xf2c4278af312ce)) (q (w 0xda4042895907c6 0x77454084f5092e 0x77653e8776810b 0xd9c042851d05c5) (w 0xb63be8789005a 0xc04042c1090221 0xd9e57387768603 0xda646881e70529))) (q (q (w 0xdbc6018b651725 0x159c0338a7e87c7 0x176c0fd861b0136 0x53424d866b0cd2) (w 0xb2c4c08a7d13d2 0xbc458282fb05fa 0x2434110821f0342 0x1c3c2fe81d683f7)) (q (w 0x16e4221862f0eaa 0x29b4337868f0b6e 0x201c40086b30d5e 0x25640ff899703f6) (w 0x9f4165817f121a 0x9f417d870b05f6 0x39a41f189a283af 0x36bc0eb878d0686)))) (q (q (q (w 0xb2c3be802d0f12 0xf1a0ebc77704fa 0xd0c24680ad0baa 0x1004030800c83f7) (w 0x132c0a689fd0936 0x18340fd8af910e6 0xdbc08784cd02f6 0x2a1c22b8a1b18b2)) (q (w 0x332c17f8a97151e 0x1ddc165827d03ae 0x43e3be802d0f12 0x1e320ebc49b0299) (w 0x37dc334861d0d86 0xc6435d868b0d3a 0x2564306833d160a 0xd044f987890efa))) (q (q (w 0xdcc134876483f7 0x15242b8812d026a 0xb43c1878903f6 0x1f943f641fb8f1a) (w 0xb2e5b5877284d3 0xb43c182f18f1a 0x105a0fdc1fb060a 0x113c24f42ff90ea)) (q (w 0xf1e2ad8a82867b 0xcf21f1c9730f1d 0x434148433d8856 0x5060a3814087f7) (w 0xc0a209c349132d 0x4b45c243038686 0x10d62f688ba8857 0x110e31a83d10b95))))) (q (q (q (q (w 0xa9224fcac710d9 0x3612265c28101a2 0xf0420344cd8a72 0x22121e0c4050b96) (w 0x5437145398402 0xa4466c812901e2 0x230c1598c87051e 0x255415a40f184e2)) (q (w 0x18fc5d541298562 0x17f651387768acf 0xcee4a8833b129d 0x275a31ac3251ad9) (w 0x12c1e0469d935a 0x18fc74943c1807e 0x1d8614b84168d4f 0x1ab2143c28705fd))) (q (q (w 0x104429a41918322 0x21e217fc9f1163e 0x260a29ac4170916 0xbf43bb431b8636) (w 0x30dc2fc873685fb 0x2ec0608c330dbe 0x282c35986710d1e 0x2ee1388b430d5e)) (q (w 0x2ec357843b05d9 0x19a434588e88183 0x47441a42ed8d9e 0x1dda21dc5751c8e) (w 0x19fc26745f99436 0x1e5e2ea8be0899f 0x165a3f2c8590eed 0x392a2f8c5f10e5e)))) (q (q (q (w 0x1e449b80970086 0x175425e472f8092 0x2dec225800c897b 0x2d62403c4b11782) (w 0x2e2c1c98807007e 0x12c42798a55082e 0x23ca14bc4f3052e 0xf741e68c9f0916)) (q (w 0x35e06b877687bb 0x201e31d8bd50da1 0x204e20a856317d5 0x642140c2810eed) (w 0x29c432e48178cf2 0x4c43ca48598c4e 0x217e0f389dc8f2b 0xd7435681e30de9))) (q (q (w 0x174c4a946f59cee 0x192c05484da90eb 0xfa436f87ab1a5a 0x17dc6a68e1307ce) (w 0x189c538838910b2 0x15c02a80e10d1a 0x1c42054c0e10d7e 0xbac1f389c701da)) (q (w 0x2a4256854b09ae 0x2ac4ec40a980ae 0xc1c3bb40af815e 0x59e0b38776860f) (w 0x1dda14fc29f0eed 0x203c3bb42a38546 0xa8615087768713 0x1dda17dc2fb0eed)))))) (q (q (q (q (q (w 0xa9c3bb42a5854a 0x136e4088776854f 0x1dda068c0d10eed 0xb443bb40d981b2) (w 0x5b60b6877685a3 0x1dda166c2cd0eed 0x9fc3bb427d84fa 0xbe617c877684ff)) (q (w 0x1dda0b7c16f0eed 0x5dc3bb417382e6 0xb4e14582d282ef 0x1dda0bec28b02f9) (w 0x23e43bb43098612 0x192e48787768a97 0x1dda407c9cb0eed 0x24743bb4811934a))) (q (q (w 0x2216459877690f3 0x1dda447c9d30eed 0x296c3bb48b3936a 0x236654b87769177) (w 0x1dda479cae10eed 0x2ca43bb48419082 0x243655a877691f3 0x1dda0f9c1f30eed)) (q (w 0x23fc3bb490f9302 0x24765da877691ff 0x2ec2495cb990eed 0x2c4c3bb494f8516) (w 0x254e607877692a3 0x1dda4abccc90eed 0x1be43bb451b8a36 0x1bee37d87768df3)))) (q (q (q (w 0x7a239cc7390eed 0x15bc3bb41e98516 0x1eb63d687768adf 0x1dda179c2f30eed) (w 0x185c3bb44218842 0x25604a87768c2f 0x1dda438c8710eed 0x31343bb430b8616)) (q (w 0xc3e145830e92c7 0x1dda4b9cac50eed 0x21fc3bb44a7894e 0x2606601877690ff) (w 0x1dda11ec28b0479 0xa2c6eb49839a1a 0xf561ea8776932b 0x1dda432c8650eed))) (q (q (w 0x398c3bb49979cfe 0x142e2858776934b 0x2cc2439c8730eed 0x39a43bb49b58516) (w 0xa6e14d87769387 0x1dda05bc0b70eed 0xba43bb49cb945e 0x2ce14580b285d3)) (q (w 0x36a066c0cd0eed 0x38243bb40db8516 0xb5616a877693a7 0x1dda014c0290eed) (w 0x8143bb470b8e16 0x21be4378776840b 0x1dda498c28b1261 0x132c3bb49d794f2))))) (q (q (q (q (w 0x115e22b87768997 0x1dda145c28b1cd5 0x2e043bb49e99496 0xcee19d877693eb) (w 0xa4a3bbc8750eed 0x1d1a149c38b1116 0x35ec535438b8b16 0x189c312881f10c2)) (q (w 0x35dc50146278d8e 0xcb419987128e8f 0x276c14a48758dc6 0x193c18849db818e) (w 0x289e33a85b69437 0x181c33684250b51 0xcc419c86be884b 0x172a35fc54f0aae))) (q (q (w 0x21f433e8683159e 0xf442b284e10c7e 0x14fc060856c90fb 0x242c3c440bb8176) (w 0xc3c44240c18f0a 0xea42cd8ddf10ba 0x1c64f85350802 0x1044289855f1d5e)) (q (w 0x149c590845508fe 0x342c71c822309ea 0xea604a8982861f 0x2bc223fc9d10c91) (w 0x328c4f8453589ea 0x157c2c18b9d0916 0x272c3418bb68b37 0xffc2048043121a)))) (q (q (q (w 0x269c36b46498a16 0x2e9c31f85d90dc2 0x139c341867f09da 0x16fc58c46e18796) (w 0x32744d3800d0dae 0x139c25c867f09da 0x143437145bf8796 0x345437849a79a66)) (q (w 0x324a378c5ed0bea 0x13cc52a49d182ba 0x2c3c27549f18962 0x13d44df80f70ab2) (w 0x135613284d489d7 0x147420b84b105e9 0x148c58749bf8a22 0x180426e4a2f8a26))) (q (q (w 0x22443f146019832 0xabc33b8a4e8fc7 0x20fc25c8b7c9497 0x20b252dc4f512c2) (w 0x26f44ec83ab1336 0x5824cdc4f50abe 0x287c4858a6d0032 0x307c42d41618bda)) (q (w 0x1a842b186ce9217 0x6d40f288d094d7 0x340415241e582a6 0x31643b6842d0d02) (w 0x13aa3b6cc951352 0x311a275c6870502 0x16cc5914a798c8e 0x2a1443a4a7d8756))))))) (q (q (q (q (q (q (w 0x29fe33c84ab055e 0x6c2525c1871495 0xef65258319077a 0xac2180c1db0601) (w 0xaca08ac113022a 0x36d2543c18501d6 0x15c6ba4a8f82a6 0x181c2ed85a0952f)) (q (w 0x94c1b74ab5872a 0x176c6fb840884a7 0x22dc18d8212958b 0x1992109c0c717fe) (w 0x244a563c929042e 0x84446144d389a6 0x17b454f420d841a 0x1abc5a186b30d22))) (q (q (w 0x2a7e21385328423 0x294a2b5c22f0ad5 0x1d9c2ba4a538906 0x125c24d8acf8f06) (w 0x176c1cc83ff08be 0x2edc0138b9e87ff 0x143c29984b30a12 0x335c52083df1b16)) (q (w 0x9e2b483ff09a2 0x35821efc0b91201 0x30fc1ef878b17e6 0x9a2013c0270f02) (w 0x9c3c143df8a3e 0x744988bb687ff 0x38d2284c39900d2 0x2f643c589318172)))) (q (q (q (w 0xffc3af8509001a 0x9c2ed839907be 0xf7c4df878287bf 0x1d7c2994027804e) (w 0xa2c3418063156a 0x36c0598bb70e52 0x176c1cc8027000e 0x342408df0804f)) (q (w 0xe6425a8417129e 0x12041e440b38bb6 0x33c5db40db882e 0x14ac28c80db0166) (w 0x2ce1cc85db004e 0x146405985091589 0x9e2ed8399004e 0x1a0c06d89630019))) (q (q (w 0x35c2958bb70a32 0xe64013850b0bb6 0x9c285800c8167 0x12346fa40cf8732) (w 0x1a0c42040db81b6 0x36c067428b92c6 0x176c013828b0732 0x36e22f8ace819f)) (q (w 0x37d424d85110166 0x142c2ed828b001a 0x9e0678399004e 0x126c059c1350ec9) (w 0x33c5c28780819f 0x1e0c01384f308be 0x386a067c02709ee 0xa04344428b809a))))) (q (q (q (q (w 0x9c27b87828793 0x9c279878087bf 0x16e2240c89107ff 0x1e1c0c381b714c2) (w 0x33c2ed83990eea 0x16144bb85a0891b 0x176c1cc848d0cde 0x14c75a448d99ae)) (q (w 0x16dc1d5861d0806 0x1dd43c38187149e 0x12340a8889f0b0a 0x100e06785db0732) (w 0x285c16d82151525 0x33c2ed84030f1a 0x13cc3c082a90902 0x22dc0b740cf804e))) (q (q (w 0x358c3bd421582a2 0x123631c89b28807 0x33c105833f0805 0x12341ef83ff0732) (w 0x2e8428c87728417 0x82c20b83df07fe 0x1e340678215128a 0x85444f420b8902)) (q (w 0x33e2ed80cf0416 0x1e2c2ed83990991 0x9c279878119ae 0x856659878c8417) (w 0x13cc1ef841b0f01 0x82c087877b004e 0x33c3bc83e10c9e 0x33e6398884804f)))) (q (q (q (w 0x26ba105c06114a5 0x2c6c16343df8a82 0x2a0445d43ff8536 0x2544068800c8807) (w 0x19444c24481987e 0x135a246c6b30d5e 0x14fc31083b71296 0x132601a86e4896b)) (q (w 0x15d44e7843d16a5 0x2c3a26bc6af0d1e 0xa5e29482970a2e 0x8fc14781e70cb5) (w 0x63e01d818e847f 0x20d2284cad110d9 0x122c2df46838632 0x16fe651855f09ea))) (q (q (w 0x34ba394c4630cb1 0x32646ae475f8956 0xb5a420c61f10b2 0x155c20742d78656) (w 0x8046ae48598a9e 0xbc434489f94e2 0x12e407984ee9177 0x230c01b8834928b)) (q (w 0x9c45a18212806f 0x8cc6b842139202 0x1d4c23085ff0ada 0x1bf438186dd0e1a) (w 0x4ac74b86b302c6 0x1abc338868f0d22 0x252e48080c70b1e 0x1abc4a586731685)))))) (q (q (q (q (q (w 0x253e38c88689297 0x187c3388c5317dd 0x244c2c9812a92ef 0x2e415249858d66) (w 0x273e30f8a8c9367 0x1bac6a7813f00b5 0x2fc38c80050e6e 0xd42f78ae31452)) (q (w 0xa4a01ac47307d6 0xf0c5b3413f818e 0x1e1c52d8c7c8527 0x1de447582ae8787) (w 0x1a6418746eb8036 0x31f234cc9bf1c72 0x387428986991d2a 0x31f234cc2a90f1a))) (q (q (w 0x2ada06fc51301be 0x14dc33982b1145e 0x187c27a888d0d86 0x387434c8789066e) (w 0x9947488c1691d7 0x144c4df85e109aa 0x13564b8849709ea 0x1aec33f857909cd)) (q (w 0x2ac0bd82a4942f 0x2da402280f70012 0x105c2758661107e 0x285c306860b182e) (w 0x1dd467a8c95145e 0x23ac24b897109aa 0x13d428989bf0552 0x1a6470e80df066e)))) (q (q (q (w 0xaa470e85130786 0x260048bbe81bf 0xf0e3c383d109dd 0x222226acc6f0f09) (w 0x149c49e44eb9b72 0x1dfa306c51f0efe 0x144c753466183d2 0x2abc35d46998a46)) (q (w 0x38ac273483f9352 0xb441b5883f0d6a 0x12e464a82a1054a 0x2ac27446b58502) (w 0x121430684b90d6a 0x148c34c84171312 0xb4441f46b58a26 0xf4c53982a1054a))) (q (q (w 0x1ad406e800d17a2 0x36ac25f860d192a 0x148c34c84170a4e 0xdac22b40dd8a26) (w 0x204456a886486d7 0x1794168898102da 0xdac33586690c0a 0x242768e7107a2)) (q (w 0x12144c480dd000e 0x37c1548699082e 0x148c289860d192a 0x3761c08784800f) (w 0x1d944f783f10622 0x1dd4455877d0f12 0x105c0bc8dab01be 0x5e62918513000e))))) (q (q (q (q (w 0x1e1c05c89770985 0x27d43c28777123a 0xb443be87891b42 0x3254354800702f2) (w 0x37c6d5860d097e 0x18342bf8616800f 0x187422e4179800e 0x2d4404181de8623)) (q (w 0x7f416a436b8822 0x1a7c518836b02e6 0x7f664a86bb0cfa 0xf0a16ac8e70f09) (w 0xac415780e3030e 0xf0e16a8679094a 0x15dc3ba83190efa 0x37c6d58179000e))) (q (q (w 0x37606e84c688af 0x12da22ec9a70e25 0xcbc22e878502aa 0x3743c68da9066a) (w 0x1df416a83c30956 0x115c68583730452 0x1dd406f860d192a 0x15dc2bf8dab02f2)) (q (w 0xcdc3c642d5800e 0x3a7a197c2d51bbe 0x20c433c81850a9e 0x14121e1c2b1056a) (w 0x12a407f86930a9e 0x3ac3b986df0bee 0x336c3c483c38786 0x74c0bc87750872)))) (q (q (q (w 0x149c16a8ddf0f1a 0x88c1a744579b56 0x1e243028af70cd2 0x115c1b983c3069f) (w 0x1dd4154878d065e 0x1c2be857f02f2 0x149c16a8ddf0872 0x74c3068c951b56)) (q (w 0xf0e0c2850c865f 0x36ac43481850dd5 0xdca22bc1790eea 0xaa4114823b069e) (w 0x15f42bf81790eea 0x325416a8ddf000e 0x2f43b9434f8c1a 0xdaa255c00310d2))) (q (q (w 0x7f416c86131462 0x6ec0da88ab1a66 0x1bf41e186d883fb 0x12fc19781fd02ca) (w 0x163c003857d0afe 0x5e43ba84ab05aa 0x37c30685270872 0x28445541659b56)) (q (w 0x5dc0db807d00a6 0x9bc15282e902a2 0x383433d407d855e 0x1b9434a83d10e6a) (w 0x61469989550f0e 0x2e43c6807d030e 0x115c09480e30b1e 0x8a41a783730632))))))))) (q (q (q (q (q (q (q (q (w 0x15dc2bf852302ca 0xb546ef80070afa 0x5e43ba84ab192a 0x37c30685270872) (w 0x30c3b940079b56 0x149c003800110d2 0x37c3be8dab0872 0x385c2918513082e)) (q (w 0xec5b340079b56 0x2946b240338066 0x26aa001c2710006 0x1f607482ad095e) (w 0x20da06fc2710f49 0x292435d40e9865a 0x9f404a82c082cb 0xc7c1948caa82f3))) (q (q (w 0x187c5e989af1a9a 0x3a3a0fec68d11c6 0x1112156c73708fa 0xb563d486290aa2) (w 0x375457e8933081d 0xb663898715148a 0x1aea174c5890ef5 0xd044f9831910d6)) (q (w 0x1e3400d87830a92 0xca64ac86130686 0x35f400d8a330f05 0x6c3c1878d065f) (w 0x19bc41e86ba869f 0x211c0ac86c50d16 0xd44154834f1636 0x1e3400d87830a92)))) (q (q (q (w 0xc644f983290f0a 0xc52194c3410686 0xca6194878b0686 0x13c41a0c9611699) (w 0xdae5c1877c869f 0x4dc1e1c5210f05 0x115e44a8784888b 0x117c67289370ee5)) (q (w 0x8941d5805307de 0x21240b58cdd0392 0x212c0ce85d31972 0xd5c69a82290eea) (w 0xd6409681330eca 0x16ac15480170f02 0x250a029c0290b16 0xbdc3c1834d1502))) (q (q (w 0x1dd409b8cb9165a 0x1e3418c8d3506b2 0xca43bd864f1076 0x1e3444080530efe) (w 0xc64194877b1076 0x33b44d842f788ae 0x21240b58df3165a 0x34d43ba819d0ba6)) (q (w 0x162c029877f05ee 0xca43bd831908ae 0x14e41d878d1102 0x28dc21c88390f05) (w 0x1964119871510da 0x1dd217bccf10cb6 0xec2da42f385e6 0x1c443378d5d0e32))))) (q (q (q (q (w 0xd3653686af1202 0x58c1dd8bdb051d 0x58e37f80c70e32 0xd5c11986530699) (w 0xb34123434d8efe 0x1dec0f0834d11fe 0x2204029878708ae 0xc64194883b0f1a)) (q (w 0x11141ac40538d66 0xca43bd831900a6 0x91e61c877280a7 0xca43bd831900a6) (w 0x8942b082ec80a7 0x24dc050803d010e 0x1e0c3b2849d00f2 0x4b409b81330452))) (q (q (w 0x30e43b9835906ae 0x15c45978ea2807b 0x1dec18c803c810f 0x1e3444083490652) (w 0xfbe02987891076 0x11162ea849b1979 0xfc41f580110991 0x974470808a8023)) (q (w 0xdb43c1822904a2 0x50c3c483430282 0x1d944f38a768117 0x4b42ba42518f12) (w 0x11f64ca858087e3 0x3a32255c4e30591 0x5c3de44b79036 0x26742e444c98f7e)))) (q (q (q (w 0xf2c70144e38b8e 0x1c00d87be89db 0x11de23b8d8c8a47 0xa9a0e7c1cf0ee9) (w 0xa6c201455185fa 0x15de34282a08537 0x1c4a082c1051621 0x2f43718a6d1cf6)) (q (w 0x5be0b787748afb 0xbba2bfc2810545 0x1a0415042ef84fe 0x77c4dc836e8b03) (w 0x154c26c4589867e 0x108621087388bcb 0x17de30f83b116a9 0x1dd20e5c1cb0ee9))) (q (q (w 0x1134335460d9126 0x36ec319845b16ca 0x19f45d446178b9e 0x1a5620b856509c2) (w 0x230a34cc4270cc5 0x1ec44a345398a72 0x546de469f8da2 0x1bae41a80370d6b)) (q (w 0x9f416081950c95 0x124c4c646fd859a 0x1b542ad8561082e 0x2e4c0d48221043e) (w 0x1dcc1f7827d0592 0x2642438838843f 0x1bfe023804100f2 0x2eb424e88c5082d)))))) (q (q (q (q (q (w 0x514656809e8e6b 0xbbc081873504d6 0x192c37f88e103be 0xb2402080470342) (w 0xd4413e821f07de 0x148405a40478ee6 0x1dcc07a81038f02 0x364c0998765008e)) (q (w 0x4b409b8783025e 0x1e473c8084828b 0x339a0d0c1db060e 0x124c20b86a10ab6) (w 0x25c04c821b090e 0x87c24e826a843f 0x40a10fc0970132 0x1d4081c00d01e6))) (q (q (w 0x40c3c1426b843e 0x350450987848207 0x192c29887890c32 0x1dfc3be86a9054a) (w 0x19c00f80210a42 0x9ac08180750a4a 0x6843c1878704fa 0x238404184168207)) (q (w 0x9ae67380838d42 0x20c243ca0719cd 0x68408182250a4a 0x4b402381450ade) (w 0x4dc6c9878306a2 0x4cc3b2812f0ee6 0x3405882ee808f 0x68426d858103be)))) (q (q (q (w 0x5e41c486fd032a 0xb343b9856f012a 0x9640b389a48207 0x66c02f82c11102) (w 0x1d9402382cd0206 0x4b413e812f0266 0x87c03d8486808f 0x11402581a100de)) (q (w 0x1874223803f009a 0x5c3bf80d71c76 0x1e143c087891b26 0xa4096835101f2) (w 0x1dd40858569008e 0x5162928a068207 0x1342e6867d0d9e 0x40c31980f90096))) (q (q (w 0x24441c404d808e 0x192c06681671166 0x260c20980951102 0x11c13e804d059a) (w 0x192c40c82a6809b 0x24615d83491102 0x192c32081450da9 0x2c41d4809103e6)) (q (w 0x4b413e804d0156 0x13665280470052 0x1b5a048c27d1721 0x20e4084863f0d46) (w 0x105a04ac0750222 0x1b5c350806f07a2 0xaf404a864b0c82 0x14941f781a10122))))) (q (q (q (q (w 0x346c9856f0eca 0x15a4023812d0266 0x4bc07a80f30abe 0x1e0a026c04d194a) (w 0x136026806f826e 0x212048c1370f31 0x3404a8075068e 0x14346454085819a)) (q (w 0x90c46380a3152e 0x5fc3c28789010a 0x1e042df877d0abe 0x192c290877f002e) (w 0xfbc16481a50346 0x364c3ba802904fa 0x2a843d685690216 0x1dfc00b87810abe))) (q (q (w 0x4cc1f787650a42 0x13409685691b26 0x1bc652810b008e 0x13609b8106808f) (w 0x11c3c685271b5d 0x32023c06f194a 0x17843ba4085850e 0x28e2b286e0812b)) (q (w 0x94a055c4f50b35 0x9c25340b1868a 0x40e4df8e4481f3 0x1b9a083c27d0e15) (w 0xc3456541098972 0x5164df8bb8825f 0xf720bcc207113d 0x1ae406741f389ea)))) (q (q (q (w 0x87e1db82d4819f 0x1a0443c82e70b01 0x94e12b8774844b 0x1dd212bc2590ee9) (w 0x5a43ba425984b6 0x59e0b3877482d3 0x1dd2126c24d0ee9 0x9943ba425b84c6)) (q (w 0x9962ee877484c7 0x1dd2143c5d30ee9 0x175c3ba42bb8bbe 0xb562ec8774857b) (w 0x1dd2167c2cf0ee9 0x99c3ba42d185a2 0x93e127877484cf 0x1dd20dec1bd0ee9))) (q (q (w 0x1943ba406b80d6 0x17e02f877480cb 0x1dd2031c0630ee9 0xb343ba416d82da) (w 0x70e0e18774859b 0x1dd20cac1950ee9 0x6643ba4197832e 0x67e0cf87748333)) (q (w 0x1dd20cec19d0ee9 0x5c43ba416b82d6 0x1a6034877482e3 0x1dd20e0c1c10ee9) (w 0x71c3ba419b8336 0x7160e28774838f 0x1dd20e6c1cd0ee9 0x6b40d341c98392))))))) (q (q (q (q (q (q (w 0x6a60d681a8834f 0x17a20bdc1ad02f5 0x6b42f342e7835a 0x6b60d682d285df) (w 0x2342169c11b1575 0x5bc2d2430d951e 0xede13181cc8753 0xb021eec19d0b91)) (q (w 0x8343a7441393f2 0x4ac0a88742888f 0x124e10e81a6890f 0x16a2253c2650751) (w 0x2b4409044db9cb2 0x4862b88575087a 0x32286c16b0391 0x7e00f81c11d42))) (q (q (w 0x25620e0c2cf076d 0xb3c0e582c102d2 0x17340d382bc876f 0x2ea4319867d0b8a) (w 0x166e168836e8a63 0x93e12c824f03bd 0x1fe0b8839d00fd 0x16fe0ce82cf1345)) (q (w 0xe7e303839f0b51 0x171613182650cd9 0x1b4a2e4c6210e51 0x15422e9c6d50fce) (w 0x2a46bf455181ae 0xecc16340a98002 0x3b405482cf033a 0x1dec3bc877d0f0e)))) (q (q (q (w 0x238c18c87110e0e 0x27944d089af05d6 0x155452e8a090d1a 0xbae70c878a8153) (w 0x35fa054c0170152 0x1c1c076800100ae 0x175e49c87848767 0x17665e986bf135d)) (q (w 0x17760cd80f5058d 0x128a2efc01b0ef1 0x162c323844f0d3a 0x128e1e58c470ba2) (w 0x331a2f0c12d1011 0x67c2e545e79816 0x99c0e743cf879e 0x162c0b8892e8bd3))) (q (q (w 0xd0c2014607850e 0x191e14e89348807 0xeda325c3a3062d 0x9340be81df0506) (w 0x6740e681cb04a6 0x99c026417d85aa 0x223455c8d50809b 0xb1c0ca81de876f)) (q (w 0x1a7650688810506 0x1cda35cc259039d 0x155439d45c98b92 0x1b860b789528d7f) (w 0xd5459b85390f49 0x9c46b6803706ae 0xaf40e645398642 0x9b420746e7833a))))) (q (q (q (q (w 0x9b63e185f31a4e 0x18c64e386310cb1 0x416f87230721 0x17b42f9826d0e6e) (w 0x1f6155807c84db 0x49e4d581271019 0xaae1608217038d 0x390216fc0650bd1)) (q (w 0x1b0c42188511ad6 0xe46346858712f2 0x17a62fd815d0b2d 0x27ec028c51700a1) (w 0x162c62c81eb0b9e 0x38aa2fdcc950c0a 0x351c27746fd889a 0x214a244c6fd0912))) (q (q (w 0x33f443a81571562 0x3ac138818719ea 0x12c0d446fd81ca 0x2c1412f85af119e) (w 0xd0c1b780b104c6 0x28740ca81068353 0x109c403410785f6 0x1a6c3058d3f110a)) (q (w 0x105c31d8a6a8b5f 0x1bfe74a85af110a 0x145c383c8d50f99 0x1da474a8cc70f22) (w 0x1c1a385ce3f0dfe 0x1e4438584170a52 0x1bfc3b48e95198e 0x31447647079c7e)))) (q (q (q (w 0xb3c0d4470b82b2 0x2c341fb8c808353 0x1c2c15e869887ef 0x1f34297860b0f22) (w 0x16bc29486330fa6 0x1fec67a820e8d33 0x1ca60b3833e841f 0x1cd61a182cf0bb9)) (q (w 0xf3e04a8633079d 0x105a39cc5431acd 0x10a4335473b94d6 0x59c14f44298c72) (w 0x1b3c572868105f6 0x1d0e16886390aca 0x104e31d81950825 0xb442cd8729054d))) (q (q (w 0x333462c81ea8e9f 0x1dd666d85cf0c0a 0x48e15e81990245 0x35823bbcc950d75) (w 0x1bec4d947918d4e 0x35bc0b7888510d2 0x24123ccc351175e 0x6c3de47a5830e)) (q (w 0x1e9200dc7cd000e 0x1ea619b8a4b14fa 0x33c3d6cc711799 0x19b2067c26502de) (w 0x966132860904b2 0x1ec62af877117f9 0x18423dec5cf13ed 0x1f363198a9311ba)))))) (q (q (q (q (q (w 0xcea00ec01d00d9 0x5ac48b433b8292 0x1a8c20b864103be 0x162c3698a830daa) (w 0x1fee0a489d68fcf 0x18540ba83a11409 0x166411286ce82eb 0x1ec43b88455121a)) (q (w 0x157c25884f11c16 0x1b5422a87b0844b 0x157c25884f11c16 0x24345e08b4a8743) (w 0x159c1e384168b33 0x2eb409d86d28c2b 0x20b464b413b8abe 0xeac30e80e3100f))) (q (q (w 0x61c1de87a5056a 0x65c03648098abe 0x2a4c4a386c880db 0x18cc2bd82bd04c6) (w 0x17340258c968d93 0x19f4319882d0a62 0x19a2298c55f1752 0x206e24888198c1e)) (q (w 0x14c629883d1082e 0x20f62bd85671d49 0x325a41fc1e91c99 0x5d400680f50516) (w 0x2134307866d17f2 0x25a4084867f0d02 0x2eb420b84910abe 0x105a1ecc3d90686)))) (q (q (q (w 0x14442454849884a 0x147450384f70b06 0xf2c340847e90a3 0x381c16789690daa) (w 0x21e223fc55f0686 0x2f4434386d306c6 0x13d42af81f30ee2 0x156c75241f38156)) (q (w 0x25a1b1cbad0daa 0x1974114809f067a 0xd6204bc61d185e 0x4dc5b68537120e) (w 0x184c0b585a2867b 0x7bc0fa81ce8c27 0x21960b3854a8cbb 0x247a435c16d0545))) (q (q (w 0x375419e8b2f1476 0x4dc3be878908e6 0x2a5401a8a22867b 0x1df43c487870702) (w 0x1a6c354833c806b 0x4fc01a433d8b1e 0x1dfc19e80358f0a 0x3d4437433d8ef6)) (q (w 0x2192444c2cd0336 0xa42184c2cd0612 0x1c445b781630cee 0x5920b1ccf110da) (w 0x2196447830905e6 0x1e2c3be894b0069 0x1e0c19e877b0efe 0xb3434d8864806b))))) (q (q (q (q (w 0x2196090878a867b 0x1ac4207488f808e 0x1dec19e888e8d63 0xd63bc80350f06) (w 0x391a447c4730ae9 0x4742b6489388e6 0x223c2398893106a 0x84e4c282129127)) (q (w 0x7140e6816f0bc5 0x1dec7118034913f 0x2f445a384e6806b 0x231636986d50cfe) (w 0x1e3a01ac0350f05 0x14bc3b948cf998e 0x23ae297879291c7 0x204c471c8e3082d))) (q (q (w 0x235400b87811d2a 0x105a476c4fd006a 0x3a5440988ff8b5e 0xd44768781120b) (w 0x219201ac01709fa 0x1de201ac03500de 0xd43bf4865808e 0x23b62308e4e806b)) (q (w 0x15b208fc53d023d 0xd43bd443b8876 0xc8c0c680de806b 0xd43c140df927e) (w 0x282c05f80de806b 0x241e6c8803481bf 0x1e2c6858319048d 0x1e04483c035120e)))) (q (q (q (w 0x35ac0b14917802e 0xfec14885f50cee 0x58a48ecad11b1e 0xed4602491f863a) (w 0x35ac3d582f70cee 0x2fc73d891f03aa 0x7567288ad1123a 0x8cc0b1834d1a71)) (q (w 0x39440ea83571a86 0x3020eacad10f12 0x7560ea858f0702 0x79c48e808d02c5) (w 0xfec46382951ca2 0x33940f4879f1b1e 0x245c3c381d515a2 0xeec2da408d8ef6))) (q (q (w 0x236046877c82c7 0x1d940b28c250d75 0x22143cc812d0452 0x1de41ac835717ce) (w 0x18746178223089e 0x38e419e84390632 0x364c34d8b211a16 0x1e242af85690f16)) (q (w 0xd400b87810f0e 0x53c3704165811a 0x19bc5b7414f859a 0xd5c3578a6d0d62) (w 0x1e2472887870646 0x1e140a78ad10ef2 0x1e243c386a91a82 0x2cdc542857c83ab)))))))) (q (q (q (q (q (q (q (w 0x1abc06186730cde 0x2c5c17b42239c9a 0x59404681d485ef 0x2363bf877d0ef6) (w 0x12b43568b6f0f85 0x49c18e86710cea 0x167a0b2c3b10f56 0x19d41ab86ad0ca6)) (q (w 0x59609381650ce2 0x31fa0eac90705c5 0x149409d433d9d2a 0x23467283ef0ee6) (w 0x9221a6c03503aa 0xdc0f187191aae 0x149409d831906ae 0x22dc3c38773166e))) (q (q (w 0xd343bc82711416 0x339401a808d0c9e 0x4ee00b878103aa 0x23401a833d0f15) (w 0x105c2428bfa83ab 0x78e132816f084a 0x53c1a6cb610f09 0x4ec1ddc7790d52)) (q (w 0x19a21fdc77d03aa 0x105c24e861b0c72 0x1454292876503c6 0xd5c3b981330452) (w 0x27fc18c880b06b2 0xc8c01e41338abe 0x234354813303b2 0x7541fd813b006a)))) (q (q (q (w 0x121431c82ec806b 0xd43c0403d882e 0xd63bd877f002e 0x208a046c25316e1) (w 0x4ee1da80eb031a 0x2fc38c8c050b91 0x6361388ad11416 0x2d0c43480bf186d)) (q (w 0x9c43fc8b6111da 0x35cc1828ca883ab 0x1c7a1fdc3430d36 0x1e24239878b07e2) (w 0x25043ce43f1859e 0xfec29b8dd0884b 0x1e0c1f887df0366 0xfc601a8779059e))) (q (q (w 0x1e0c24ec8930f11 0x1df435e8da10afb 0x7121f8c03507e2 0x25ac0b88065032a) (w 0x259412d808b001a 0x11cc45f85370eca 0x1e243b9878506d6 0x339439a82cf16c2)) (q (w 0x1df43bc84fd0f06 0x33412981048117 0x6542f182a7039e 0xbcc079816d1022) (w 0x41c6f084031346 0x41639a82cf04fa 0x204c01a87790116 0x752045c3f109fa))))) (q (q (q (q (w 0x1df43c1813b1126 0x2e445d80cc83ab 0x4c43b982fd054e 0x1e14239816f0aea) (w 0x2d8447682d10f12 0x1e1c0ea877d0f06 0x22e01a83f10116 0x1e2c3bc87690351)) (q (w 0x105c297893c819b 0x1e2a0eac78b1d2a 0x33440981d5120a 0x6a4209896a83ab) (w 0x211c3bc87730686 0x1e120d4cce506a2 0xeea0a7c779029e 0x10644af436b8352))) (q (q (w 0x21a42148c23082e 0x1e14476813b04ca 0x2d841388b430c9e 0xdac40982630f0e) (w 0xd404584fd03aa 0x9940b7884886d7 0x204c13187850e86 0x13f40ea836b16c2)) (q (w 0x1e0c3be80350116 0x7562ef878a8117 0x211c3bc81410ee5 0x5060ea8ce506a2) (w 0xdda1b5c253067d 0xb440a382fd011a 0x1de45548104811b 0x1c3c541058282)))) (q (q (q (w 0x1e1c09d818c8283 0x325a09dc7891ca2 0x1d0436780f71692 0x1a04343828113da) (w 0x157c14f88b3054e 0x1abc19f8c6c831b 0x5bc0c683bb85f6 0x1e243c38d410f0a)) (q (w 0x4ec04682d10552 0x22c2af81050282 0x332082c77d006a 0xd408280cd8352) (w 0x149428a803c8277 0x98c3c58baf0ee6 0x41409d833d0abe 0x71201ec0350116))) (q (q (w 0x1d3c4f68ad5003a 0xbec0b3833b06de 0x98c16881dd011a 0x414572803d006a) (w 0x7601a808b0abe 0x93466188e113bd 0xd61b6822904a6 0x1dfc70b801d0efd)) (q (w 0xf674a8cc6803b 0x37bc045c46514cd 0x1e24082ca3b144a 0x1e0c3bd806f0277) (w 0x6a601e878a831b 0x235403787730242 0xdb60c687830ef6 0x348a09dc1370275)))))) (q (q (q (q (q (w 0x2c8429382f503d2 0x1fc1ce893083d3 0x1e1400682bb00d2 0x1e2c44a8b2712ca) (w 0x13d42af87890ef2 0x225406f407f83d2 0x7a43c387890f16 0x20e43b9407f80fe)) (q (w 0x1e2c27f8ce501bf 0x178419e80950ef2 0x157c03f84970b06 0x1dec00e836d09ea) (w 0x4dc082407f8efe 0x1dfc03f8e16820b 0x17e40ca888480ff 0x28344408a810582))) (q (q (w 0x7a613e82cd0612 0xc263c5807f0ef2 0x1de43c180470241 0x1ada090c07f0612) (w 0x105c2b183098df6 0x3a5407c85af0b1a 0xdb60b386b881f3 0x1e0c71181210ef5)) (q (w 0xe7635e8da28243 0x48670b81210ef5 0xfc600e81e9061d 0xeac30e889b1c05) (w 0xb040bf89e312de 0x1e1c13e82cd07de 0x1e2c2af814f0ef2 0x101c28a8844829f)))) (q (q (q (w 0x101e27a849900d6 0xaec2038a4d0ec9 0xc6434589de880f 0xbdc6a189870be2) (w 0x23242f685871a72 0x88c3b984070f0a 0x1e2c2af814f0f0e 0x48432783f1003a)) (q (w 0x127c32f414f80fe 0x1dea17bcb17124e 0x3e41f8414f829e 0x52a07cc07f003a) (w 0x200c4fe883905be 0x96424b809511be 0x2134166896502ce 0x125c3bc80ab04fa))) (q (q (w 0xb7e27a855f0f12 0x1aba099c2590265 0x161c4cd80e31402 0x125c3c581330f0a) (w 0xb7c3c487870abe 0x1dec00e807f01f2 0x186203fc121029e 0x168c1ca83fd0cba)) (q (w 0x3e60b782bb0752 0x1dfc00b807f0f01 0xafc10b81c480ff 0x93411081cc8243) (w 0x1a6c5dd8ce30da2 0x53e45f87648267 0x85e6ef8aa91b8d 0x30bc03d8c1b0dad))))) (q (q (q (q (w 0x1b5a110c09f0142 0x27c61782210aca 0x1e403d8083067e 0x10ec22f809f0142) (w 0x105a041c14f04b6 0x8866ef8aa91a7e 0x53c03581430105 0x115c3c540838f12)) (q (w 0x20e0418782857f 0x20c16fc8d50ee5 0x385c00e807f0ef2 0xff615d85a08107) (w 0x51c203c83f0f15 0x1e0418784138156 0x1fc00e8083002e 0x2de431081628107))) (q (q (w 0x1abc2f98a030cde 0x58e4898ad10d66 0x58a187c25b0e11 0x1e2c72680bf018e) (w 0x85c2c787890f0e 0x1ac0a6416387c2 0xaec167871f0266 0x1fc0418163080e)) (q (w 0xfec15f4133803a 0x35f44914163859e 0x58c3c184070366 0x1fc16787890266) (w 0xf1423f41338106 0x1fc00e81331c0e 0x882041ce170106 0x29543b04133992a)))) (q (q (q (w 0x3e434383950892 0x21c414f83a912c6 0xaec16882fd1166 0x1ac0e740f982de) (w 0x1d9c1f2406b84b6 0x3e4035878302c7 0x1e2415d816f0266 0x1fc04182d1003a)) (q (w 0x1af422b8da081f3 0x3e403f80830f12 0x1ffc42187fc81f3 0xd8436a861d0776) (w 0x3dc1fe80af0b02 0x2764219842d0756 0x2f4423f84171c06 0xbfc1fa867d0cfe))) (q (q (w 0x13d41f88aa90156 0x7407c808d0abe 0x385c03f808305a2 0x93471840838efe) (w 0x1e2a046c14706ea 0x1de416f8cc71602 0x98c5f8864f07c2 0x1fc041801d012a)) (q (w 0x71c03181aa81f3 0x98c04a80b1039e 0x20c15480cc8163 0x3363bf807f01f2) (w 0x98c2cd87290161 0xf84327810f05a2 0x19ac4dd81d68163 0x243c50e863b11de))))))) (q (q (q (q (w 0x3e617d82fd192a 0x25413182d10162 0x7403f8083019a 0x16c2318292803b) (w 0x32c439886e91932 0x20d407286e50db2 0x24fc1918a4d0066 0x4ec3c14033827e)) (q (w 0x232c34384aa80b7 0x33bc2c586131102 0x1fe0ce82871b3a 0x6343bc8baf01bd) (w 0x742c5828709c2 0x1de401987848107 0x1e2400b85ab0efa 0x385c3bd801d0106))) (q (q (w 0x1e2c1f787e68067 0xa1c43e807f0abe 0xce0c68033003a 0x115c3c284eb0f15) (w 0x634019877d0f12 0x32019c0170f02 0x26f41b884b90782 0x13d465183cb09da)) (q (w 0xcc16a878100ff 0xce0c68017003a 0xaf4269893f0f91 0x7ac16d819d02fe) (w 0x1a7a041c01d0066 0x29ac20b8947009a 0x1e2c026c69b1d2a 0x2c600e82bd0c66)))) (q (q (q (w 0x1fda066c8f51225 0x37e10987db16c2 0x20a456d84e50591 0x6741f78c1d0b8e) (w 0x20c05880df019a 0x7401982bd0c66 0x31a4563885c8107 0xb4c15740b18c66)) (q (w 0x1e9c138892d019b 0x7401982db02fe 0x3a5434c873a81bf 0x2d84099c6330fae) (w 0x1f2c3e880df0fa6 0x20e00e80330106 0xaf449f804d0f91 0x20c3cb819d02fe))) (q (q (w 0x13600e80330c66 0x193c0268b010ef1 0x18cc3cb819d07c2 0x1dec00e80330106) (w 0x13845bb404d9c2e 0x157c5d4867d0f9a 0x13470b80838af6 0xce00e8033057a)) (w 0x1e2c63183030b11 0xb3c2df86810506 0x136019801d0ef2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,252559415088166876883751968787),(2,216055242866692),(3,139103321989175),(4,12215050373),(8,15089796980401340850194),(9,31133049948873632766033936),(11,712789),(13,1139534415010627648),(14,140203169316904),(15,64986515060305552884154408),(17,1955562061586669551620),(19,132506520821961),(20,127008962437172),(21,42374010715946587046437488984683856004),(22,1013416031312281672),(25,9408794346271694823464),(26,347124904251215791694118660897373143244840),(27,34088551882759),(30,1148557009375387805),(35,100609676443681),(36,126457260597391),(38,77076842978412949399838760),(39,7969930299079092658311),(40,76473265998789109008212174),(41,105015642398833),(45,16107962433),(47,79723788034088),(49,110510113611816),(50,79723788017704),(52,110510113595432),(53,70125113998062017532010536),(54,60452748093337568881442856),(55,15032918049),(56,4612140924325849178129),(57,76775645027646455489609894),(62,2089303612808252278287980057387012),(63,9408884439714115543241),(64,35737148137504),(65,9408924972660920426711),(66,8338856175002692141188),(67,29319255359548623061090336),(69,62128917176352),(70,8301904132363334688808),(71,33247747683392912806502438),(72,123155771826209),(73,382836208453361669),(74,132506789158952),(75,39881687938962874232937166036769054800),(81,9408879927867479810249),(83,16107151461),(84,900789752046477365),(85,1148541614467653792),(86,8892375591354986004653),(87,9408852906269715112083),(88,9408979020804318355639),(89,9664471073),(90,1736791),(91,7084378487251285475380),(93,37782510923150869070675997),(96,131956697178180),(100,83419017873729301931794436),(102,436879403780456471),(103,76473450452707501073137704),(104,117107988783156),(105,53332421566496),(107,117108525670452),(108,117107988668468),(109,123159329341584),(110,125350030417940),(112,572019280922140745),(116,47832715681845),(118,1787980734951661572),(120,3726634151794729984038),(124,5172611206155225509463818109321268),(126,117661972529180),(128,772461571086615318675224158595885870416136884858881622020),(129,8486515704233505497222),(130,7584096321),(131,869298644212678696),(132,69521425950597087592112275),(134,8389492787),(135,869295340913229876),(138,30239925477403),(140,314474553005990649944881946668),(143,563003285842862106),(144,472950223541218124266982146088),(145,1085494518957334568),(146,9408924955616275120230),(147,463918595878494273),(148,2287643987311497232388),(149,8389042212),(151,76473450213997476484194449),(153,631422266339598422585568624704),(160,123708011151415),(162,626470506219336878835113705648),(167,9664602209),(173,454917443333464069),(176,37783101282009972822343720),(177,85771571568737),(178,4612194981815968669761),(179,95118829191208),(180,95118829854760),(181,125905692565544),(182,90718635196456),(183,125905154768936),(184,125905155432488),(185,125905692565556),(186,1130529414310109317),(187,125905155432500),(188,69825900978223),(189,1026915284114505769),(190,4685801179857093708947682840977448),(198,16107962560),(199,21460573363691889757585447),(200,563017027187785773),(201,30829600855720029130375172),(202,100617059360808),(203,96218475716648),(204,127005338427432),(205,100616522227752),(206,127005875298344),(207,127004801294376),(208,52291945363584463420923956),(211,819750800901324841),(212,1148550410560315516),(214,101717039816745),(216,495452588557656105),(217,1148557008100139191),(222,101716705206312),(223,126455716831369),(224,72846340790326953545629736),(225,128105520898088),(226,6789194543930004275240),(227,8560118009300832780328),(228,8560081975006121230376),(229,8560118003803140194344),(230,8560118009300832550952),(231,8560118009300698333224),(234,123708011151414),(238,9408924967160811806772),(241,631422266265797937140041416744),(242,4686035973815725793318),(244,9408979006507377393704),(245,9335137995816192082120),(246,8191322699277344890918),(248,4685968447310448222249),(249,5172579017599100450116128847487028),(251,8523364137141049639047),(253,9372085506265330876488),(254,4686036006804967317569),(258,596759038729724023150413791284),(261,7969925795479465107591),(262,61026586763311),(263,42374274384795252355223832895877980201),(264,309519163931329259084999598084),(266,17046446145),(267,631425893449107674697244876957),(268,62871743399174749788635270),(271,572025879065714767),(273,37783101291035315294101533),(274,5172583969359257645684273605705780),(275,110621361578704934185582662),(278,97315973308454),(280,2271852729299684337516471925555249),(284,10469777495),(286,139103723774005),(287,4169459592355054501933),(291,10469515326),(292,119687788433222472697184272),(293,1148555360108077246),(294,106114751782952),(295,132503634845736),(296,1080943082788888617),(297,106114751766568),(298,132503634845841),(299,97318390079528),(300,1085493418237730856),(301,106114751537192),(304,1085473625350602804),(305,132504104607784),(306,132506789388328),(307,132503030603816),(308,139103255052384),(309,631421359313084214302330724495),(310,1393950400650569285392232411904550659040813074),(317,235234904478833254124061311020),(318,12282388532),(319,12550823988),(320,12013690932),(323,128108608659496),(324,837771247731761301),(325,896320791733747847),(326,391858251249393671),(331,1148557007630541001),(332,16845348972),(333,8449577165794013380660),(334,9408839381171007447110),(335,846777896962129972),(336,846777896961998900),(337,828760198978109492),(338,846774597487591476),(339,846777896022474804),(341,574461306762619314506298589224),(342,18611220419660878860834362446597111824),(348,572025877320769606),(349,128108474212392),(350,132506789404712),(351,16913301617),(357,10470023265),(358,101717106917416),(359,106115288719400),(360,106115287646248),(361,6510075927),(362,128108608430120),(363,572025880340602925),(364,38386973769909437672554528),(365,1148550411634647206),(366,1148555358832697527),(367,10469679157),(368,69822948237338),(369,1753300),(370,138552693456949),(371,1080992018976014377),(372,105561640017961),(373,8322211924),(374,77077913403054908956344445),(375,1080992019110232105),(376,17046929505),(377,1031427681042202664),(378,1013428127752904905),(379,309519165960628739777614954540),(380,139100906020916),(381,106115557072948),(382,106115556941876),(384,58337054090517623159799948),(387,103915459944500),(388,631425892932562806338800320564),(389,1139511871331786804),(390,4686035973815725793288),(391,58337681405931762861875240),(392,8191291231262276173935),(393,77078282130749906077515828),(394,2080893),(395,972895731307806868),(397,1751935993403334700),(399,69826370871355),(404,12953575607),(407,9334921797192467341409),(413,9408852893623250985012),(414,1148557009375469783),(415,140200686117036),(416,8523409190731657158866),(421,105565935550637),(422,125352714870857),(423,1040455223410860242),(426,47832917008403),(431,2081020),(433,9408924975959052558526),(434,855785096552194183),(435,959372835784204340),(436,572025875709927444),(437,1148524020670799912),(438,72846340749789057327202344),(447,1035947224730230935),(452,855785096552300596),(453,1040457421494190213),(454,9408979020804250148929),(456,314474552710833739215743172652),(459,7969916788280344584325),(462,140196054564916),(463,8892375604549931081892),(464,77077507516134644235436222),(468,8560320698773867495464),(473,982955222269371850474635305001),(475,65289927034751441219412030),(476,12818325536),(477,9408839382824704254004),(478,9408839333338694475817),(481,14295474272),(483,140202833830078),(484,1126024165750628404),(487,9408924972109150609448),(490,8560320691626237272116),(492,42374030995879101583010048414406017065),(494,8560329705973257527336),(495,4686036006804967399511),(497,557131355138439100588282527772),(502,8892371100951109099721),(503,12819292285),(505,292768063391244305),(506,9298172441277165543580),(507,9408825884121792848022),(511,8449478081103512387636),(513,9408807857626910064692),(515,138548934778933),(518,16979828832),(519,224306412503116),(521,631425590664182879439614025781),(525,6510272577),(528,9408875411621320851508),(529,222657480679500),(530,1035913683048079454),(532,77077913376030013127254192),(533,88517196308560),(536,15053007084392475664460),(538,68727060865060),(539,69827377799213),(541,53331683106869),(544,69827377619015),(545,8892375605649576943782),(546,72846562322402519974977681),(547,463924641380343855),(548,968384434159108228),(549,972895730300788883),(552,7637744768020833730696),(553,77078245336349749439611014),(555,15301845105),(557,77077913371533560258347208),(558,1480759518735630159382039777918980),(566,55528894382121),(571,508966136420245521),(573,101553901355192311743774736),(574,572013233607991349),(576,8449577176790337634356),(579,1031448572636143669),(580,596758433491956377050806403217),(581,123709689569481),(582,563012082741157958),(585,860287595594170409),(590,1080917241782263861),(592,1080987069898621072),(593,628946084029577262529404018834),(595,8892362092100639424552),(602,508963389251969103),(603,4685968437415044980791),(605,105561640116311),(606,9408924972110761762992),(610,722987209224468274106188791845),(612,117661972742198),(613,959370085729984564),(614,53332421566486),(615,1130522268021588116),(618,125348016988201),(619,563003284097597469),(621,8560320682279046209661),(624,9408884439714182652111),(625,631419546256495281921452195974),(630,9408879932815282159817),(636,100061397131317),(639,8560302678328783478967),(640,9408924967160810750004),(641,140204713058529),(643,8080543201829485658269),(644,4612037340983657349164),(645,972894630654926900),(646,70126146939162904421793832),(647,1085494519158907081),(653,140204712665140),(657,1139534415145738326),(664,347128062080515735300681835467559419625645),(666,70126220946838673564442760),(668,391848905400557615),(677,846777897297674292),(680,7859182271294428389428),(684,1013430327178879126),(691,1148544913673674942),(693,508963388110790697),(695,81922609283100),(699,1022420481855356980),(701,1148550411634614491),(702,1080987060770627637),(703,828752501322965044),(704,1130506872912248884),(712,1148550411030290604),(714,486444291670548557),(716,68010047306144916779876404),(717,7121298999746991915048),(718,70126147083293487807922309),(727,1148557009375305780),(733,463909248888594464),(734,72846340902928491451121790),(735,9408879915220948369448),(736,9408924972110761763009),(737,5172633488774476053746941877870742),(738,8892393618948104921128),(745,1148544913472209068),(747,125352714608681),(748,69827377897575),(750,7932955736791659372584),(754,47834259382294),(755,140204712640669),(756,563005485335617581),(763,455617247499303317252587839561),(764,846777896961876020),(765,76473450461726245737996340),(766,6936804489577269592116),(768,70126220505419381507285014),(769,37480722248663321169739820),(771,1040457422299242536),(774,72845197092194933309243432),(776,77078282337941882249027756),(777,9335097462319832473640),(778,1148544913673650366),(779,77077913371533560258298049),(787,2576145824641485978309372041183285),(790,572019281996005446),(792,20937876514619975096159613612529664041),(794,571992890495377449),(802,77077211818719932001542166),(803,631416522428858312210120482886),(804,574473397201542205999301558324),(805,8449581681490282053765),(816,116558701961237),(833,105007051874326),(842,77077913376038259665854668),(843,140203706269819),(846,9408668240540165390376),(850,572025875844210733),(851,1148557008704299215),(856,34155475169369098644045873),(858,3099219652964123844614),(859,1139534965237276850),(863,88860733678588561841373224),(868,9408924972110761697320),(869,631424986754742959876469121207),(877,70126220757660545743331415),(878,213858904293420),(879,218254266122244),(880,8449437548705657290792),(881,222652312633348),(882,224851335888900),(883,72846303856306410151280680),(885,25389729855899471700000789),(886,3350793),(887,563001636575395866),(888,309519165997400627436425879556),(890,562985691106353184),(891,3350805),(892,106115287662644),(894,463901001746030615),(895,9408979020803177160756),(896,906210194089666827543739220009),(897,3350821),(899,9408979020804116897856),(901,454910295165706269),(902,213861052039244),(903,216060075294796),(904,217707194990636),(905,222105241501740),(906,224854020571180),(907,33852284393686771224117264),(908,1787975784867209222),(909,222657145061452),(910,77077913403060406514606263),(913,3252549),(914,247725470450524196),(918,3252551),(919,569512871704852527901645709457),(921,218259904036963),(922,9408807857626910089256),(923,217709342736460),(924,53332152868902),(925,1148548761293275340),(926,454917444138770437),(927,3318097),(928,70126147164364328548991125),(929,77077913299463870181965864),(930,69218973125751843936706610),(931,2535581007851886648687804327264297),(932,55529901039657),(933,1148524020670062645),(935,77076142290418558675877928),(941,1040457422434017446),(942,1955562061588078952454),(943,549493036313665555),(945,463918595274448951),(950,76473450452709699157786676),(952,9408852906269715611783),(954,9335137995816192082113),(955,1139548160517480500),(968,1148557008704299221),(970,954848889419759649),(971,8892402627247341117606),(977,1144000075715584033),(978,495452588020785193),(980,67103352950395507508174889),(981,56629546967087),(982,9335137996365947699364),(983,1148557008704381150),(984,631418941572179510276503748808),(985,1031444175731146949),(986,508942495712141344),(987,382846105198592005),(990,8892402627248280838349),(992,508963389318815791),(993,37783101318059662709833774),(998,9408970013605063614672),(1009,963886877013344311),(1010,101709120962600),(1011,631419546256508797118783668264),(1016,77078356138419077612617814),(1021,8301904132362596393012),(1027,77077802664043672013160598),(1028,77077323003596328080433193),(1029,4362526749),(1030,463922444504809545),(1031,8892199939422767284276),(1034,69827377741879),(1035,563017029201076269),(1036,8892402614602286104749),(1037,8892402623948134940845),(1038,68726725189700),(1039,69825297276990),(1040,463909248217456662),(1041,463909248217432086),(1042,463922444504735766),(1043,69827377766455),(1044,1071984270166614182),(1045,572024230469492798),(1046,140203706269907),(1047,67624126308374),(1048,69825297047574),(1049,105558955188277),(1050,34088551882774),(1051,47832917008437),(1052,15101182109),(1053,1040509),(1054,9408924972110761861310),(1056,572019281995890735),(1059,101709120978984),(1061,8338387735762541396008),(1063,8523368657784919367830),(1064,1148541614333436064),(1065,30240126828564),(1066,463901001746030614),(1067,1022421581367271590),(1068,224308895670348),(1069,69827377872958),(1071,4685981958108189401125),(1072,4685981957011764920356),(1073,138554371768492),(1074,35737752207393),(1075,70126147069782688925884552),(1076,382848854179086342),(1077,6789203541231573303336),(1078,3320765255823988736044),(1079,828762947891413044),(1081,959370087072161844),(1082,2324537475457372700676),(1083,855786745819873430),(1084,828760199582089268),(1085,100617327526020),(1086,9408884439713444389047),(1087,9334881264242776244252),(1088,140200551833772),(1089,125352715100269),(1090,139100905914420),(1091,9335137999664684245200),(1092,968374534258720808),(1093,46733808001044),(1094,572019281996005438),(1095,62128917127200),(1096,8523538487),(1097,508960089106210869),(1098,8389533797),(1099,572025878663061551),(1100,53198639728292136364343429),(1102,571992890495352870),(1103,4868347817747552351949180765634600),(1104,8560329705974398378119),(1105,5704687636),(1106,108307264643142),(1107,69823350833181),(1108,140204713033950),(1109,109960826789897),(1110,3320765255821304053764),(1111,2089249138005804045390101610545156),(1112,76171182117838041390874820),(1113,1022420481855488052),(1114,623994323909329235074650570885),(1115,3691421732),(1116,30226466255621554296102916),(1118,572010484829143110),(1119,7584096273),(1120,9335097462319832735908),(1121,34088551882790),(1122,77077507502624395243356350),(1124,68726255427661),(1125,9408857406568660320428),(1126,454892702644117542),(1127,1139523967636652060),(1128,8523849836),(1129,109956532060228),(1130,5704687645),(1131,463926291520200745),(1132,1139516820879081524),(1133,8412616123095850721344),(1134,1085498367650955437),(1135,77078319244940828349309135),(1136,140204578291884),(1137,139102852333596),(1138,62128917299217),(1139,55531042127945),(1140,15905824890),(1141,1139523419088945180),(1142,6510207049),(1144,1017933926738911410),(1145,9408979020803646873652),(1147,68727664648261),(1148,7859141735599918260276),(1149,27203930345656096844718084),(1150,508960089106333704),(1151,9408979020803378626612),(1152,8389042196),(1153,508960089106333764),(1156,68726725189652),(1157,314474552969038610054706028588),(1158,117107988676660),(1160,1024083),(1161,8389304388),(1162,1148548759614873695),(1164,382843355278901268),(1165,15053106176229601189969),(1168,69825297104947),(1169,14966071328),(1170,391851654649405462),(1172,140204713033918),(1173,8449437545957482864692),(1174,30240126844950),(1178,68727664943205),(1180,68726255165481),(1181,1126024165952250003),(1182,85767611670581),(1184,6510329885),(1185,1013431976379195542),(1186,999917328065290387),(1187,1085498367650930864),(1188,13825794191),(1190,495452589698629654),(1191,14647097643379563339782),(1192,968391031362986036),(1195,6936804524215376068660),(1197,14362534021),(1198,631421964071223004235155488940),(1199,123315045791168742289932332),(1200,8523409190731657134287),(1201,8560320698774203703348),(1202,999917878961954963),(1203,972895730301067411),(1204,9408965501208202059959),(1205,106115557081245),(1206,950363987329343654),(1207,60480052568102),(1209,9408979020804250853428),(1210,314470018759291247951140470828),(1212,38387490413869084560539692),(1213,3800452665382795665449),(1214,9408911450314413629510),(1215,69827377684535),(1219,68727664844845),(1221,563017030140936269),(1223,508946894631018513),(1224,631422266376491898638158921885),(1225,9335137994716411928752),(1226,139095066730549),(1227,8855504620655411175476),(1228,463926292795432998),(1231,6328005190341552690588798599800251839134675065161369608568836),(1232,69827377684542),(1237,463918595878494230),(1238,1044962122310688903),(1242,4624924244112600568734388795244597),(1243,61964864639088882328150158),(1247,123709488275657),(1248,69826572460105),(1249,1148524020133584948),(1250,508966136420106257),(1251,563012081197359145),(1252,72846562326921515114274992),(1253,70126147164364874680680500),(1254,495452589698654246),(1255,314470925933361388378298843168),(1256,4612194981816908029997),(1257,8449568153646620778548),(1258,1035927981531652233),(1261,5704687621),(1262,572019282331623472),(1264,828762948696850495),(1265,56631627399206),(1266,69827377684545),(1267,131951059410985),(1268,1085494519158644788),(1269,1148550412104114353),(1271,131954818285649),(1272,1148536116775346377),(1273,139101174472878),(1275,8892402627798036652237),(1277,1085494519158989007),(1279,1148550411030347948),(1282,1130533264211607716),(1285,3691421716),(1287,8523358240),(1288,1837530776884461658),(1290,33853944789819433645621292),(1292,563012082606710825),(1293,1031386441974095889),(1295,68726725320740),(1296,3136320334185749331972),(1298,62128917159968),(1299,60480052420646),(1300,46733808017428),(1301,31131979875570177766735876),(1302,140204712902846),(1304,106115355779217),(1306,69825498669118),(1307,1837530776884428881),(1308,495452590638030889),(1309,6510305312),(1310,62126769381408),(1311,1076477972109123721),(1312,138553499181212),(1313,224307956162592),(1315,14295203927),(1317,463909248687333417),(1319,463924642386993193),(1320,69826371133495),(1323,16617114660564635238629881849370001412),(1324,62871559003799854209179781),(1326,8523595835),(1327,8523620411),(1329,563012082741321796),(1330,69827377897573),(1332,15053106181727964635217),(1333,140203706245335),(1334,1024059),(1335,508963389318750249),(1338,1040453574143418569),(1340,76775645023141755612676297),(1341,999917329072070806),(1343,255045269911689216583218282500),(1344,118209782145156),(1347,30239925542919),(1348,9408974517205159870566),(1349,463926289976598566),(1352,463922444504588329),(1353,9408924972660920287408),(1356,140202699579596),(1357,15053052120388346691657),(1358,2515296119950599907164331102814244),(1359,1135030266031120540),(1360,1148550411634589886),(1361,8781695141208057897161),(1362,9408924972111030313161),(1363,69823350923296),(1364,1148549861811642583),(1365,4362559520),(1366,68726255099940),(1368,22542538678277),(1369,8389009453),(1374,972895723387936791),(1375,69826370822199),(1376,623989487689483388551901184148),(1377,1148557009375469775),(1380,33853944789827131569438764),(1382,27204004132632391682940934),(1384,1024091),(1385,1819489987478298665),(1387,77077913371529712034717846),(1388,67708037221178443036164246),(1389,1148548762098712766),(1391,33853944789817235360546820),(1393,6107603012),(1394,1148550411030372524),(1396,14905473675745324285998),(1397,463926292258414633),(1398,9408924972109419585712),(1399,9408924972109419585729),(1402,68916741670855888258367620),(1403,1139543212245352635),(1405,65289853518002666210902024),(1407,906210194089666827543604756526),(1409,53331481591825),(1411,77077876437505318000713878),(1412,83021651173429),(1413,572019281996005441),(1414,1148538315999994006),(1415,981902929958609095),(1419,8389492827),(1421,106115288719412),(1422,70126220870269782511984775),(1423,9408965509455546138830),(1426,65289669010055925983150215),(1429,2056317),(1431,53331616145440),(1433,1035913683047817271),(1435,463906499438460975),(1436,69826371133505),(1437,56630687965263),(1438,2555860939762476901350322098241609),(1439,68010120926460533521105029),(1440,69827176570927),(1441,68723033915437),(1442,9408839381171141664806),(1446,15101239502),(1447,6510272544),(1449,53332622712861),(1455,9335137974922451017888),(1456,68726255427657),(1457,563012082606973001),(1458,1148550411634352305),(1461,8523620381),(1465,131399223705680),(1466,14966595681),(1468,30225949719762040749342724),(1473,62128917299273),(1475,454916893846347846),(1480,9408839377876499710124),(1489,35737819324438),(1491,9408884439714182586569),(1492,1148555360108077278),(1494,1148550411231813822),(1495,46732935602205),(1502,8707908163812835532964),(1504,972894631594926228),(1505,6510329921),(1507,999917878962176135),(1508,53330676531248),(1509,53330676473904),(1511,1044961022799544357),(1513,572025879736934462),(1516,8449581680389965119635),(1518,572019279445549097),(1519,83017289097266),(1520,8781695141207319584934),(1521,571992890495352854),(1522,680113367083835445),(1523,508967235931873297),(1524,1135039063399170237),(1526,508967236401635369),(1535,6510092350),(1542,8523358237),(1546,65289853509024612403519621),(1549,1148540514956067020),(1550,9408924972660920205478),(1551,38386715538020300621275180),(1552,1080995317645164711),(1557,423386197889835030),(1558,1085494517682479270),(1559,131957436235919),(1562,9408979020804318355649),(1563,30225101070441715888963590),(1567,1031442526463664276),(1568,1148557009375518910),(1569,15089760920264280948740),(1571,1071983720276877513),(1573,77076031227103613777657878),(1575,1130525566690705558),(1576,77077802650529023699435670),(1578,572025879535558743),(1579,631425591254555267487008948396),(1580,9335137994714801250492),(1582,76171182117838041390915780),(1584,1067459227310989472),(1586,1148557009173881015),(1589,9335137996365679403184),(1591,55529028624425),(1595,56628540219439),(1596,495452590638293065),(1599,16980385998),(1600,1148538315932745878),(1601,247613700408777254503784169476),(1602,30239120080915),(1604,563017029335531597),(1605,1918587496001439842308),(1606,88255274414892394825711620),(1607,53331213131793),(1608,3984951635166512840726),(1610,139101174472756),(1612,62127776063527),(1613,131400163139639),(1616,70126220825214540153888823),(1617,1040455223679312073),(1618,10469515297),(1619,572017630178107414),(1623,4169401049959085973511),(1625,8523620417),(1629,27203967239144242988359686),(1631,2656412220204165152772),(1633,508967237542551600),(1634,7969930299079227113481),(1635,16980230301),(1639,8892199942722308776081),(1640,495452587550883862),(1641,495452587550908438),(1642,10469777502),(1643,16980287575),(1644,55528894382125),(1647,1918587497101152796676),(1649,9408979020254427988142),(1650,68725181423645),(1653,1071983720074371111),(1654,963883583378350217),(1655,9408884439714383716527),(1656,34156250045217882449068076),(1657,3800484190580187258921),(1658,463904850171043881),(1659,463901001410486280),(1662,29140413947945),(1663,4827785482278566801817606686490711),(1666,12885942320),(1667,572008833883758630),(1668,427876053151957025),(1669,1148557008301646014),(1671,31131795439656287464644612),(1673,3800484189480675614761),(1676,311994743623349224523654709292),(1677,1035941177416278183),(1678,3689691127350883926025),(1679,4612194981816908029993),(1680,77077802650515278864507046),(1682,8302034750498370273430),(1683,3959857188),(1684,572024229798355023),(1685,55528894308372),(1688,14646962515047495122948),(1689,17531453724441157293981700),(1690,62126769553449),(1691,139102516789452),(1692,8389492795),(1693,1130507972356915350),(1694,25389471592473590640033798),(1696,4612194981816908292169),(1697,62126769553453),(1698,549473243359518746),(1701,30829748429675369062522886),(1702,68727664943181),(1704,572019281995808830),(1706,8892402629996791070865),(1708,29140413980717),(1709,454910296507981865),(1710,67627347927078),(1711,572019281996005414),(1712,16980287694),(1713,53332152950839),(1716,56630687752199),(1718,292768064330965033),(1719,495452588758982663),(1723,37936372719621),(1725,55531042127949),(1726,9334921797192467095585),(1728,1148550411634647175),(1729,17046183968),(1731,495452590168531017),(1735,3959857172),(1736,15100780668),(1737,8322285596),(1739,1819484489450373164),(1740,1076482913400971337),(1743,16980287584),(1744,106111328813108),(1745,69277554573364),(1747,7121271975400583823510),(1748,26391030702085),(1751,2064511),(1752,1783486479226732583),(1755,16980385820),(1757,1148550411634647238),(1761,1040457421293019176),(1764,571987392802971689),(1766,1783487578738401321),(1767,122601385541654),(1769,27203708975713964821717033),(1770,53331481927712),(1773,14966071325),(1776,1148524020133707828),(1778,819740900598399009),(1779,4685981958111276490793),(1780,4685981958108659130390),(1781,69826371108911),(1782,97926681115946059326627910),(1788,4058747614811174461495),(1789,554003234219024457),(1790,1004359347591594057),(1791,10470023233),(1794,9408970004807829496006),(1797,1013431976379195590),(1799,1062977070777532515),(1800,13429734148748914237484),(1803,1753173),(1808,1941629),(1809,6510092343),(1811,572017632728301606),(1812,572019281995743270),(1815,4612240023311276949550),(1817,572013783632502857),(1818,8560320682276428357652),(1823,1148557009375502524),(1825,5704417299),(1827,6510215231),(1829,1035942826683719814),(1830,8389304340),(1832,563012081533165641),(1833,572019281996030007),(1834,1148541614467752086),(1835,572013781216305193),(1837,563012082606710829),(1839,67625804152854),(1847,69827377872951),(1849,14295875741),(1850,6510215197),(1853,8389533741),(1856,29140346839060),(1857,1085491219684565152),(1861,58337533705856942135672968),(1862,572024230267854903),(1866,1148557009375387855),(1867,46734747738185),(1868,807167736395659413863899660294),(1869,98531217821736868141146180),(1870,69825498570825),(1872,968375087236694163),(1874,123709689602254),(1878,37783101291018821814255645),(1879,77077323008161509486805126),(1880,563012079385419817),(1883,124259512238227),(1885,100064081977431)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2406fcb630f09 0x4fe143813b8efa 0x232c1298169038d 0x3409f88290c82) (w 0x1cd4750896d0d0a 0xd0c167819d0b7e 0x134019801d0ef2 0x1363c1877d093a)) (q (w 0x1de42df868507b9 0x1340b4c2d50796 0x331a0d5c01d0066 0x1e2c49e81d78d4e) (w 0xca0d5c01d0356 0xaca0b4c01d02d2 0x9c43ad817f019a 0x6ac3548169057e))) (q (q (w 0x1e0c00e804d0f12 0x29ac34a404d9c2e 0x14dc5d440cd8c66 0x1e2c355856d0d16) (w 0x199461a845f0bd6 0x18cc15e87831526 0xcc00e804d04c6 0x16fc3408968809b)) (q (w 0xcc0268e170ef2 0xb5403f4169803a 0x1c09f878a8357 0x385c0d586c902d2) (w 0x4fe00e8033009a 0x20d40f080e5186d 0x1f9c18c833f006e 0x4ec5b1858b09c2)))) (q (q (q (w 0x1e2c13887890efa 0x5a4364855f000e 0xcc0268e170356 0x1e2a019c13f003a) (w 0x136019877903d2 0x4fe0ce83ef0581 0x743bc827d059a 0x2072026c04d0066)) (q (w 0x168c2d285eb06f2 0x1cea0b4c58b02de 0xa8a0f4ce950b5e 0x48c3a081df04fe) (w 0xaf42c589e902de 0x1af47118da28427 0x886019804d0f06 0xa0e03180690019))) (q (q (w 0x1e220b4c28702d1 0xcc00e816908ae 0x7a43c542218442 0x15d217fc6330527) (w 0x28ec5e585470462 0xd343be42319786 0x1bc118430382d2 0xc0c1f087851192)) (q (w 0xbfc327816914da 0x88402680330ef6 0x5a670b8783003a 0x48c5d3808503bd) (w 0x27a40b7850f0716 0x2161e782bd0b16 0x1d042178997054d 0xa1c0b785a30b4a))))) (q (q (q (q (w 0x332118c2d10b16 0x98c31982bd128e 0x740b482210607 0x157c3d741699c2e) (w 0x740b4878b0443 0xc6407185c2869b 0x1a1c0bf82af0566 0xa940e4826f0d02)) (q (w 0x7bc0fc83a50042 0x16943a0842f0c32 0x162c143816f0b46 0x6ac09d41f9803a) (w 0x8841a6804d03f2 0xcc00e855f0356 0x23fa026ce1702d2 0x6f410941ab9586))) (q (q (w 0x15ec16d81e3010a 0x23744318662810b 0x21446f84170922 0x18cc15e857b0356) (w 0x5a4019801d009a 0x4dc447401d8efe 0x1bac18d86f28067 0x13600180150196)) (q (w 0x34e4338828d1a95 0x17b472d893501e2 0x32e2178be8810b 0x38c1d58c4f0da5) (w 0x33d442a83bd0632 0x5a61da8cae81e3 0x344c3b982170f09 0x6cc29b89410efa)))) (q (q (q (w 0x7402d87790ef6 0x6f60d987788357 0x1dcc3b28143136d 0x31946718c2f0436) (w 0x239420b87790686 0x6f429b85651282 0x16c0d5877b1552 0x28ec566405b8f0e)) (q (w 0xe4449811b0116 0x105c30e84190362 0x3c418c85651252 0x1e045548cf510aa) (w 0x1e0402d8787002e 0x16e3c4801d002e 0x23b429e894f0e6d 0x1e2c5c18e5102d2))) (q (q (w 0x46e02d877d003a 0xfdc64083f9013d 0x19c44c409f961a 0x28c4617809f1502) (w 0xd0c35086cb0dae 0xfe44b2409f8286 0x19c030800d128a 0x86407a8b0682d3)) (q (w 0x27c20b807b091e 0x2c1a04fc1430686 0x30bc13541ab8686 0x1d452c809904ba) (w 0x104424181ab1502 0x27e0a18169013e 0x2844a488771461 0x6fc04e40998132)))))) (q (q (q (q (q (w 0x3414282c91292 0xd0c04c806700c2 0x139426f839680c3 0x117c03d80611502) (w 0x15942b1856d082e 0x1d940a1809f0a6e 0x46c3bc88bf05ca 0x1e1c70b818d00b6)) (q (w 0x33d4169885480b7 0x16e02d801d0f0e 0x1e22030c0bf1c85 0x329202dc78300b6) (w 0x342c18c835b0a4e 0x74033c2430f16 0x20e204cc05b0ef6 0x329417b87c30872))) (q (q (w 0x28f4121831d064e 0x2767588d3515a2 0x16c00e80990ef6 0x27e0ea805a8133) (w 0x1e143be8a1b0ec9 0x5245188b3e8143 0x46c20980a08237 0x2c1c36a8a81185e)) (q (w 0x157c4b483430d46 0x347c354805b1552 0x1de400e8099013e 0x27e37e88548133) (w 0x16c2af80f10131 0x385c3c38789003a 0x1f0c7178d4480b7 0x23f401d81b9045e)))) (q (q (q (w 0x1d5c4a7870100aa 0x14f408b871b0e6e 0x2e0c72888ed1c8e 0x8a04cc4730aea) (w 0x11cc5bc40238e32 0x18421d8a2502ae 0x4c43858853098e 0x2861388a87018a)) (q (w 0x1194237891b1905 0x2a1c449843b0dca 0x316030809304e2 0x8341178333011d) (w 0x1c42047c2710302 0x23c03086df14da 0x9c467e8093150e 0x25042f38772822f))) (q (q (w 0x1de40d983430a6e 0x46e082878b0ef6 0x105c03a85071d15 0x5a44a28867001a) (w 0x8b4433418d8286 0x6342b1841706e6 0x5fc0d2894912d6 0x1d6c2e8863f0c82)) (q (w 0xafc0a183cb188e 0x1dec3b9877d07de 0x4143bc8099029e 0x1aa402d85ab0d7a) (w 0x1e0c08d801d19ca 0x1e2c0eb87728133 0x26402d80a1018a 0x35b204cc783003a))))) (q (q (q (q (w 0x2643c440a18646 0x25a400387788133 0x342c18c8d350ef6 0x1e2c00e80990d36) (w 0x7404e8098818b 0x5d409d409d818a 0x13b4540864111c2 0x19fc58386d50c2a)) (q (w 0x1de43bd89690686 0x31404c855f00b6 0x740628117013a 0x28f202dce170f12) (w 0xe7204cc01d00de 0x1f0a04cc09900b6 0x1a2c3558a3b064e 0xc6429b843d0da6))) (q (q (w 0x90c1ad85710aea 0x337c261409d94da 0x7409b809c818b 0x337c642409d8132) (w 0x22e448941059916 0x100c44a800f1476 0x11bc23284730ef2 0x1a44678400f8aea)) (q (w 0x22e449a896f1516 0x29401c8cbe822f 0x195c66981b119ee 0x2ac408b8b170ca2) (w 0x61c0f684c30982 0x46e23c846f08e6 0x15c42ba843d0f0e 0x1dca007c77b001e)))) (q (q (q (w 0x22543c281311256 0x1de437c827d0806 0x2743bd800f0277 0x50e00e805b0132) (w 0x5d62b68e471a11 0x61c0ba84650235 0x7400781430f0e 0x3e04e809900b6)) (q (w 0x24242618651144d 0x1bdc06484c08237 0x3ec08f8a37022e 0x46c05c8ab10222) (w 0x61c3b982fd00f6 0x10640a7813b0262 0x2e0c2b68465025a 0x2a642b8877b0f0e))) (q (q (w 0x16c04e800f0a6e 0x115a007c099003a 0x26400787790052 0x195c3a3407b80b6) (w 0x2762398909098e 0x2ac4017805d1919 0x1d6c320817f034e 0x27422b858f188e)) (q (w 0x14f452187030dda 0x11e42b8843d0552 0x1ec2ba84730efa 0x7402d8099001e) (w 0x130c254809c8193 0x1f0c086409d88ca 0x47464c82b104ee 0x5d4723853d0a8e))))))) (q (q (q (q (q (q (w 0xde426040fb8ada 0x69c0178b1d1442 0x17440bf86411562 0x115c154875b188e) (w 0x1194237809d0efa 0x53c07d845f08e6 0x32403d801d0132 0x3812007c783001e)) (q (w 0x11c1ae402f8756 0x1ee3bd82430ef2 0x1de204cc05b003a 0x26602d80990842) (w 0x157c31f83d1100d 0x32619f85d2813b 0x149465180a3082d 0x19c6d140a389ea))) (q (q (w 0x37a033c01d0d7a 0x1de43c5877d0052 0x16c00780990442 0x34d204cc00f0156) (w 0x28c43b240df8646 0x1b4c1b98a1b0d46 0x20246a083190f0a 0x157c3c3878b0efa)) (q (w 0x1dec17e8111803a 0x7404c805b01be 0x3c055800f0a4e 0x19c111877a822f) (w 0x44208dc7870ee6 0x1c2af80670776 0x3c04c805b0236 0x19e00780ab022e)))) (q (q (q (w 0x26204ec09d1071 0x4463bd801d01be 0x220a08bc27f11e1 0x46e12289c51436) (w 0xac405c83831115 0x27407181a10252 0x1d943fd831903c2 0x15a43be8d930236)) (q (w 0x157c08880c90216 0x3c033801d0132 0x19c00780a300b6 0x2f4061845c813b) (w 0x90c69a8e4d0642 0x1a22051ce7b14da 0x12942f58379140a 0xa242618909098e))) (q (q (w 0x15c3db40c38172 0x13bc0728d330756 0x9bc34382b1055e 0x5cc06182a48223) (w 0x442061c1db0b16 0x1e14061826f17be 0xcec3fd831916c6 0x28c3bd80c90776)) (q (w 0x46c5368e7b0eca 0x157c3be87730f16 0x264110801d0552 0x27402d800f00ce) (w 0x1dea033c00f0156 0x74033812d147a 0x326400c86f08133 0x6e40dd898f0cbe))))) (q (q (q (q (w 0x279c3b289ef14da 0x524455877d1b42 0x3c02d86bd0132 0x17e200cc067003a) (w 0x9f42018b9105f6 0x2762af87790df2 0x1e1c58f802f0779 0x17440f9402f8abe)) (q (w 0xf2c03f80c91d5e 0xfd404e82a9005e 0x157c00e805b0a36 0x2640a3801909ea) (w 0x1e043c4800f00ce 0x3754043400f802e 0x3e007877e8033 0x3bc49681af116d))) (q (q (w 0x31c6bb8918805f 0x1fc43c5405b82ae 0x28b46ed877280cf 0x1e040d487830f16) (w 0x1fe00b8319001e 0x14dc2b1894111c5 0x3c3c08a2d1d2a 0x2663c1878b002e)) (q (w 0x2763c1813706b9 0x2b22051cb2b0495 0x107c0a98adf11da 0x244c56886b30256) (w 0x7449c80ab93b6 0x982061c00f0c9e 0x1dec00781dd16ea 0x27406180c98ef2)))) (q (q (q (w 0x306a03fc78300fe 0x2765168e950b5e 0x1aca061c41f1429 0x402088c9131c22) (w 0x161c4f18a8b0e7a 0x4060c38a3915d6 0xcb454380230e21 0x7404982710666)) (q (w 0x22da08dc07f0047 0x7408d811f82a6 0x2743c5411b80fe 0x5c3c0811b0277) (w 0x21d208dc319001e 0x33f403080930062 0x34cc49681b904e2 0x9c4536806119fa))) (q (q (w 0x131439241438126 0x1d4c56f86dd0e06 0x36a433986910e9a 0x244c08886b31222) (w 0x131a0a7ce4d0d5e 0x1720abcd771b52 0x61472386e908ce 0x6d40dd86dd0a12)) (q (w 0x1a441c085930e4a 0x1abc48986b30ce6 0xaca02ec8c902ae 0x53a0b9c279014a) (w 0x310a02ec14300ba 0xe3c45c872708ce 0x6ec0c28e4707d2 0x1acc20f81e7036a)))))) (q (q (q (q (q (w 0x50e0ab891315a2 0x1740a181551559 0x1fc00e800f0c9e 0x1e2a02ec7830236) (w 0x1e0402e83191a16 0x2cac369407f802e 0x1740a1c55f0237 0x17670b807f0632)) (q (w 0xb412f83e107b1 0x193c00e87c90fae 0x1494172407f801e 0x105c007877b0a02) (w 0x157c5d686d30d42 0x50c3c0414f9a16 0x157c4ff4143802e 0x5d65e4878282ab))) (q (q (w 0x2334055418580ba 0x18402d8a6d1456 0x74007864f0f0e 0x1e0c064800f0146) (w 0x31202dc1850132 0x33dc0c3803103da 0x38c62840c582ae 0x292c15a861d0756)) (q (w 0x1b520c6c1870f4a 0x69e516818d1512 0x6ae3ff852f0849 0x6ac0d7cc410f15) (w 0x14dc007801d19ea 0x4ec2b18565082e 0x740078783034e 0x29b40308d32837b)))) (q (q (q (w 0x2a843c341bf9186 0x16c00e800f031a 0x24c0df418d80ba 0x16b41f3899e83af) (w 0x61c3d28a4b087e 0x1e1a0edc01719ee 0x55c2b681db0146 0x174007864f0d7a)) (q (w 0x105c20c8537003a 0x6343c185630aca 0x16e02e805b037a 0x1dec3858343119d) (w 0x3a543838ba9041e 0xe74007801d0d36 0x1f241a187d68147 0x14bc4a0878e831b))) (q (q (w 0x158c20b877b0686 0x63474a80a30a6e 0x76e3c180a3801e 0x79e02d805d030a) (w 0x1de20f9c3ef0f71 0x79c1ab81f30686 0x124a0f3c05b00ba 0x83a0f9c2db1b02)) (q (w 0x3c3ff870718de 0x1e2a0fcc01d19ea 0x3c0fc86331152 0x22a430e87a483f3) (w 0x1af46d0878b0faa 0x3c0fc82ff003a 0x183c213866883f3 0x7cc099833f13d6))))) (q (q (q (q (w 0x741548cf50356 0x1b3420b8293001e 0x7e429b85650ac6 0x164c68e4133801e) (w 0x19cc0868c890982 0x6d40f684c3017a 0x61c52580c5055e 0x232445640bd99ee)) (q (w 0x3940758ae311da 0x31646d87cb0fa6 0x18cc56b882d15b1 0x4cc00780bd0f0e) (w 0x2f6071801d00ba 0xcfc4f5845f1031 0x1b343bd856d082e 0x2f429b85650ac6))) (q (q (w 0x4cc0eb81570252 0x7402d805d001e 0x1e043c1818503ce 0x28c04c405b802e) (w 0x54c09580170f02 0x1e0c02e80c9003a 0x6f2051c05b030a 0x4a600b87810266)) (q (w 0x4ce007824b0f0d 0x1b340f987970189 0x4cc05e8787067e 0x20bc157817f030e) (w 0x47c35786730d16 0x78402e812902ae 0x3c0c2878100b6 0x28c00e82a9002e)))) (q (q (q (w 0x1741ab405b8f06 0x1b54319807e8147 0x157c0078a2d02aa 0x1fe007833d031a) (w 0x3c00b814f0f01 0xf8a05ec05b0146 0xcfc1a2825f035a 0x74007877b0686)) (q (w 0x1dea03fc07f19ca 0x157c28080c58146 0x3c3c080bd00fe 0x1fe02d80a3002e) (w 0x1e042af8143034d 0x28e007801d002e 0xcfc5b283450a61 0x1e1c319857b018a))) (q (q (w 0x1fc15488090146 0x7400b805b0f02 0x1efa02dc05d001e 0x17600b878b12e6) (w 0x1fe0868c891429 0x1e82051c9231459 0x23541a980a30352 0x1e2c09b80a2817b)) (q (w 0x29b406140a38f06 0x193c061c6b31226 0x31611b822b0b1e 0x1e0c051831917fd) (w 0x7402d800f018a 0x1b743a681108147 0x26418c81da818b 0x3c32780c48133)))))))) (q (q (q (q (q (q (q (w 0x316536805b1566 0x81c3578d5d0f0d 0x31602d80c50402 0x312055c64f0155) (w 0x28e05180990b1e 0xf63fe803d0f35 0x19dc13983871539 0x4360ac846d0e92)) (q (w 0x74115800f0c9e 0x3c46a803d00b6 0x105c3668308807b 0x3a5404e85af03d2) (w 0x3c01e809d8f16 0xf61a880a30b1a 0x2b4c39f813708f5 0x30c53688c916c2))) (q (q (w 0x28e11b822b0482 0x193c00e803d0f06 0x31201ec05b001e 0x1e0c064801d1272) (w 0x23ca01ec03d0132 0x3c46a8b530a6e 0x5c01e87808187 0x286050801c807b)) (q (w 0x2843c586ff1c7d 0x28404e40c5801e 0xd4400780c50b1a 0x8a04ec03d1c2e) (w 0xf4138805b1ab2 0xf409483190276 0x5c007809d0f02 0xb4c49640238f06)))) (q (q (q (w 0x29b403081bf1a66 0x16a04ecab30126 0x74007864f0146 0x11c4233895e8143) (w 0xcb472387170e2a 0x9dc03f40c59566 0xaba03fc6730cf2 0x61c63b807f018a)) (q (w 0x29fc473407f9566 0x23242c381010e7a 0x1e1c0c38c7700fe 0x193c35e8ab30142) (w 0x1e0c00e805b001e 0x2f2011c03d0046 0x1f240148bff0632 0x16c0078aa503d6))) (q (q (w 0x2c43c5403d8046 0x3c2e7803d0992 0x356c3b7403d8046 0x2bb433488eb092a) (w 0x3a5453584170c16 0x18cc02d8229003a 0x4343fe407f801e 0x8c12088d500fe)) (q (w 0x8ac007864f007a 0x18cc149805b003a 0x1f6203fc00f0046 0x3f46ad812f088a) (w 0x1dac3f788810186 0x1324033878b00ba 0x74120803d00fe 0x18cc2d5805b0452))))) (q (q (q (q (w 0xf600b800f0046 0x17600b80990f01 0xf602e803d0f05 0x8c007838d0f15) (w 0x4a418c81ae80bb 0xf4007802300ba 0x117c4e4403d8f06 0x14dc2b1856d082e)) (q (w 0x19942ea877c80bb 0x2d840ac8a1f0bd6 0x8c31982290156 0x3c00e805b007a) (w 0x193c00e80a30192 0x19e01e805b001e 0x1742f582990da5 0x173c4fd81f3040a))) (q (q (w 0xaa401186330452 0xf4033809d0f02 0x5c007801d00b6 0x2bbc2ea80cc80bb) (w 0x1e145b0877b0efa 0x74051878100ba 0x8c02d800f0c9e 0x8e3c1803d002e)) (q (w 0x1e2c0118503001d 0x18cc2bd8530807b 0xfbc08d405d83b2 0x8c01e87790abe) (w 0x202418c8b4480cf 0xf42af8787030e 0x76011801d00ce 0x105c24888e90cd1)))) (q (q (q (w 0x238410e85cd07a2 0x17436a867d0d16 0x74319857b1752 0x16c01e800f0452) (w 0x19c15480230abe 0x80c00c400f9c2e 0x2ffc18e835d0dea 0x1dfa011c137003b)) (q (w 0x8ac00c400f801e 0x4dc5e58aab0102 0x15ec3de8416807b 0x38c341405b8c66) (w 0x3c25888c509d2 0x1dec711878280bb 0x18c20040678ef2 0x39cc54f8449001a))) (q (q (w 0xe4c27989510a16 0xcc3be407f882e 0x1dec3c180338f12 0x2e4480878a8133) (w 0xe4c2798b1f099e 0x27c414b8aa9082e 0x1bc2b8409d801e 0x27429b877b0f06)) (q (w 0x27c414b8aa900fe 0x34da04ec00f0132 0x1f22050c5291d2a 0x12c27740a39746) (w 0x2cac36b40ab9a36 0x1de441a83190163 0x382c22a8e5501c6 0x395407180a3001e)))))) (q (q (q (q (q (w 0x3c70584551152 0x14c14e86ae8147 0x28c3c387890f16 0x382c22a88a90756) (w 0x12c43d8877b001e 0xfaa051c00f09e2 0x1f1c3e287bb091a 0x234c2468788817b)) (q (w 0x1dc4486831706f2 0x2ccc00784b109e2 0x1e2c05e800f0a42 0x1dc4486831706f2) (w 0x2f600784f10962 0x2a0413e82cd10d5 0x30c05e877a8187 0xeac45480a3121a))) (q (q (w 0x1ec43b88e0b08aa 0x12c404e8e5509e2 0x15f43be40a3801e 0x1743bc40bd8ef2) (w 0x17600780bd09e2 0x25c4b581951a41 0x1d9401a877300ca 0x15d445f812d0262)) (q (w 0xb3c1a18109001a 0x1e0c23980a30e6a 0xd602e877d0f12 0x2a0426780d50a65) (w 0xde434082c306fe 0xeac22a89030dae 0x114204bc4150822 0x1dcc12d806500ea)))) (q (q (q (w 0x22fc09681310eca 0x25c4a2800d0aea 0xd0c3c18473006a 0x1e243be8735059e) (w 0x3c02e80a30366 0x3c02e83430742 0xcfc4ae40358146 0x227a02ec253049a)) (q (w 0x10e1ed8d1b0086 0x13bc055803f113d 0x10d43c240758086 0xa04151815102de) (w 0x1d448680f7012f 0x12c402e804309de 0xb4435e8da1001e 0x128418840438f12))) (q (q (w 0x227c114825b1986 0x13bc0258045007e 0xb4400784b107a6 0x5b42a88a40808b) (w 0x1144868097001a 0x146c00787830086 0x36843c4877d05a2 0x10e35e80a3006a)) (q (w 0x9f408385f90805 0xd416882250086 0x1e2a01ac00f0146 0x3c01a8043852e) (w 0x12e2958416808b 0x1d600789f11ce5 0x1de43c38ead0ee5 0xd402280750f12))))) (q (q (q (q (w 0x1e1415d81cc808b 0x1e1c5a2864702fe 0xeac02e82970f16 0xb3c1a184b109ce) (w 0x26fc04e878900d2 0x27c453d80451502 0x116007803509e6 0x1124350858d0791)) (q (w 0x1144a8807f0902 0x27c414b8bc709ce 0x12c401a89bf09e6 0xfbc0584035801e) (w 0x4f426b40458f16 0x1d6711877a80bb 0x29d403fc8930ef9 0x1de43c48035001e))) (q (q (w 0x147430a40978f06 0x1de441a8319013b 0x25c72a80e3006a 0x29d40194097801e) (w 0x21ea019c00f006a 0x2a0427782c907ae 0xcc3c140a3833a 0xafc3c440338ef6)) (q (w 0xd0c3c880a30c0e 0x25c01a84b10066 0x2d340074033801e 0xd401984f112c2) (w 0x1dca019c00f0962 0x25e3c484731cea 0x3c01a8a750efa 0x18fc19f86d68147)))) (q (q (q (w 0x35c73981670b02 0x1e0c051855105fa 0x3c01a806705a2 0x36406140a38066) (w 0x2224750886f001a 0x1662058c19d059a 0x12c4278877112c2 0xd401980b10146)) (q (w 0x14ac5874033801e 0x117c12c40358a32 0x1c8c11387851bda 0x2b4438d87370eae) (w 0x12fc35e8dd5165e 0x1d92051c64f001e 0x28c09681350e5e 0x2c613183ab0f0e))) (q (q (w 0x1b5435086390095 0x38c41a83190da6 0x1de43be80b109de 0x3c05084b10f16) (w 0x28a025c03315ca 0x21a051c7730262 0x10643b98131065a 0x1b543508639082e)) (q (w 0x24b418c82090da6 0xeac27780e3106a 0x1de43be87870146 0x284258804b0f16) (w 0xcc57281e1001e 0xc6441a87788097 0x38c58786a10da6 0x13cc53d80ad09ce))))))) (q (q (q (q (q (q (w 0x2b943c1804b012a 0xcc258806704c6 0x388c3eb404b801e 0x8c3dc40a38f92) (w 0x28405180750f76 0x3c53a80330606 0x282a011c04b0f06 0x1dec45b805d009a)) (q (w 0x136050878a8097 0x2b02051c00f0066 0xd414080ad9d6e 0x139c2c68449121a) (w 0x13cc0138951178e 0x712058c0a10962 0x1b3c02f86390156 0x53406c8681001a))) (q (q (w 0x21cc3a78551053e 0xb4417d8167101e 0x12c4033826315ca 0x3c01180330162) (w 0x2b6c09188e080cf 0x2ae1dc86330da6 0xc1c15286810da5 0x35c05581670696)) (q (w 0x1ee4432805d0f1e 0x8c05083030f16 0x8e00780670066 0x8c019830300e9) (w 0x1df2011c78300ce 0x76051806f003a 0x1dec033cb2b05b9 0x74c5648d3880eb)))) (q (q (q (w 0x28c00e80748157 0x36a00ec7830046 0xe6c03484090936 0x139c4b2800d006a) (w 0x7404a84f3178e 0x8c00780330962 0xa8c0b68a80803b 0xb3413e890d016e)) (q (w 0x8c00e81dd1112 0x26d200ec033001e 0x93c21482650012 0x18e436785210d46) (w 0x39544df84b10f62 0xaf4041400989e2 0x1dc032809a8047 0x93c12c814b136a))) (q (q (w 0x241a388810686 0x1241d08e831caa 0x148470587711c96 0x13c44df84b10046) (w 0xe9c012809a8013 0x52c0f184290386 0x24341278313062e 0x148400487430d46)) (q (w 0x392c20886390d9e 0x8c3d881030092 0x13c43b88e0b1d06 0x12c4019801d137e) (w 0x27c3c34009801e 0x1de200ec0090ef2 0x740078a7500fe 0x5d200ec7830f12))))) (q (q (q (q (w 0x2fb430e86d70632 0x1dec34d84730486 0x8e004878b0efa 0x7401181b30f15) (w 0x10c00740238f12 0x940118782804b 0x17ac707867a8047 0x9cc69c81511222)) (q (w 0x3532012cd270d22 0x3c25f8ded053a 0x1f0c5b98ada8067 0x1dcc295853d116a) (w 0x11cc35480190262 0xebc2778a810ada 0x1c5439380330756 0x347c2b58785004a))) (q (q (w 0x271c25882ef0f0e 0x24007877d08e6 0x1e142c584868033 0x3a6c38083790bda) (w 0x1cdc387872d0eaa 0x11cc5128ad10116 0xf4473940258b56 0x175a019c4b109de)) (q (w 0xe8c24340438c96 0x21f473940498b16 0xcc540804905ce 0x1af401281310ee6) (w 0x3c3be800909a2 0x8c04c83430032 0x10a00cc789003a 0x29ec54089010172)))) (q (q (q (w 0x3c004801909e6 0x663c18023003a 0x2ea200ec00f009a 0x1de407887871656) (w 0x8e00e80190012 0x2aac1ae8dd51ba5 0x1bc012cb2f15a2 0x2400e877b0067)) (q (w 0x8c00e80670efa 0x8e02e8772803b 0x175c3c540438ef6 0x284004801d004e) (w 0x663c1800f0032 0x368c29680911479 0x6435e878b0f12 0x3c0268009001e))) (q (q (w 0x223c23980fa803b 0x1df400e87890ef2 0x1de401e877a8093 0x1e943c3403d8012) (w 0xccc176861d0c66 0x29b42ba808708be 0x2b9412f81e11baa 0x1222026c0090a02)) (q (w 0x1464265841703ea 0x35c18081a10a56 0x4c43b2877300f2 0x12c4026812d026a) (w 0x2b9417d825f001e 0x12400e8019007a 0x1634056403d8efa 0x120401a890d0502)))))) (q (q (q (q (q (w 0x25445e384e70892 0xd625884f314ea 0x243bd80470049 0x643548035007a) (w 0x25a012c01d001e 0xaa4012850106ce 0x743548035007a 0xd43be800f0032)) (q (w 0x64007801d0d52 0x2bc07b40198f06 0xf1c2b384171782 0x1de441a83190742) (w 0x13c42588771137e 0x3c00c8e5501c6 0x1de44108786803b 0x25841d58e5501c6))) (q (q (w 0x24342888bc1082e 0x13c47058771003a 0x2400c800f0962 0x12c41a087868013) (w 0x1154022401d89e2 0x26fc00e85ab0f62 0x13c4258851f1c16 0x2600780090032)) (q (w 0x3c00485651ce5 0x1e0c004853719aa 0x1de2004c0090abe 0x4dc3bd40199416) (w 0x960ce8c1c803b 0x152401ac0090f19 0x294148403d8ae2 0xc1466740458dbe)))) (q (q (q (w 0x13609b803c8093 0x19619a820d0d8d 0x282c51a80371975 0x1a62348067866e) (w 0x2ca037c5490ada 0x211c3bc8329061e 0xc146d740758ef6 0x1dc037807480ef)) (q (w 0xd4026877b1d3a 0x1de3bf877d007a 0x152403cc0090f45 0x1e2203fc03d00ee) (w 0x4b400e840716be 0x1fc6f2856d08e6 0xf403b8137108e 0x1184034401d8efa))) (q (q (w 0x1fc5d7856d0f26 0xf403b801d00f2 0x7601e80770f2a 0x1df43c489c10069) (w 0x1a62a48860807b 0x21b203bc1530375 0x6da03cc9791bd6 0x12203fc0550312)) (q (w 0x1e2c3bd87650652 0x152441d856d08ea 0xf401a87791966 0x1ba01ec2df0efa) (w 0x12601e80351d3a 0x11bc528862500cd 0x243f087dd0876 0x33d421f8ae880cf))))) (q (q (q (q (w 0x294419b843b0dc6 0x193c6e48271150e 0x1243f0806100ce 0x7401e80930012) (w 0x12614385a2807b 0x1861928be5076d 0xb1c3408c210da1 0x2c3c0a240678586)) (q (w 0x1b7a037c51318d6 0x6e2041c0eb01ca 0x3a92043c18302f2 0x27540e7408b8aba) (w 0x19846954091838e 0xb3c141817c8127 0x284204bc5bf050a 0x162c0244099899a))) (q (q (w 0x171a04dc5eb0093 0x27e2c5819d050e 0x67415e885707b9 0x261c4bc40a1859e) (w 0x28e3468c5514be 0x20a4145867d08a5 0x3fc37740ad8b8e 0x94c30c40af8a9a)) (q (w 0x2f4a058c1cf0b46 0x105a059c61f1bf2 0x105a05bc5170416 0x18e438e40bd8906) (w 0x9c469e40c3975a 0x117c45285a8818b 0xec412c816b0c12 0x33632289248193)))) (q (q (q (w 0x3563be80270f09 0x19dc2c28bcf051d 0x26e04d88d081b7 0x1dfa072c0371a95) (w 0x27043c6403d807a 0x1de2078c7890f06 0x4439840f7904e 0x312c41240119d36)) (q (w 0x150c5c140fd8762 0x1e24004878101ff 0x1f3a078c0f10f06 0x217c14a41018a46) (w 0x6c3f441039d02 0x16d40c785b68037 0x4360ca82c08213 0x1432080c1010fe9))) (q (q (w 0xac25988cb04ae 0x33bc31f8ced0016 0xa1c04f8dc309c6 0x2e0ce858b0c0e) (w 0x25e443687ab10b5 0x87c71982b906d2 0x752015cd8f0762 0x2418a41118282)) (q (w 0x444094c7810237 0x2a43c4412f81e2 0x272098c3e1025e 0x1dfc098878d0e96) (w 0x1e1c078812f002e 0x1ed408e8064825f 0xb8408a835880cb 0x350c01b80651a96))))))))) (q (q (q (q (q (q (q (q (w 0x9c444e832517c6 0x1cc321841680cb 0xa1c04f86b71182 0x37fa08ac19d0b16) (w 0x243c6811d8a5a 0x9bc0a881148263 0x1e2c0048291052a 0x4c43bf80dd0f0e)) (q (w 0x376097877b0f16 0x21b4235837b07d5 0x1b0c36386930aae 0x7fc18f832b1a86) (w 0x370c039861d0756 0x1e242c58287013e 0x1dfc0ce80090f1a 0x1e1c097877b0262))) (q (q (w 0x11ac32a897480e7 0x8cc2a785570022 0x1b1434986268023 0xd5a08ac32b14ba) (w 0xcac6a181150022 0x2fc03987850702 0x1de4098877f01ba 0x4bc3bd878b00ca)) (q (w 0x1e04004878d0f12 0x1e04004878d1076 0x444ca8dae8023 0x7840018a5680cb) (w 0x17ac2178d390c32 0x162c14380490b4a 0x54400a80850f0a 0x9c450588b70a72)))) (q (q (q (w 0x26543c587870f12 0x18745f387648007 0x1e241f0809f0016 0x196c23186b08017) (w 0x187436840738cb2 0x34e4345868f00e6 0x3042f6893506fa 0x1de41f7800b0f0a)) (q (w 0x1dfc032878d0006 0x13444ca80170f16 0x1e1c097877b0022 0x31c26140038f12) (w 0x13c4338877f008a 0x35bc746823f0e22 0x9c459b8be300c2 0x3c4088877b063e))) (q (q (w 0x1e04004878d0c3e 0x422005c0030f12 0x187c33986771682 0x1dec18f81030522) (w 0x243c6861f0222 0x2a6c42040118f12 0x155c01d818f0dca 0x350c7148d510a9e)) (q (w 0x2fc063832b1616 0x2c28f877f0022 0x4443bd831f0f16 0x243c6861f01e2) (w 0x17643c480030f02 0x1e243c080090f1a 0x211c2fb400b8006 0xec405981fd0ef2))))) (q (q (q (q (w 0xc3c4801705d6 0x3bc07e40118016 0xc419803b8e96 0x116008878d0016) (w 0x19c340856105b9 0x211c07e80e30586 0xfbc2d580f10ef6 0x2c001801705d6)) (q (w 0x594008878d0ef2 0x1e2400b82eb008a 0xba2001c00b0006 0xc3c480f10222) (w 0x1e3441d80090f1a 0x3b2005c7810012 0xbc20c8da90846 0x1c4c18c86151416))) (q (q (w 0x3a404788370e22 0x1e340788779023e 0xc3c383e10152 0x1dfa008c00b0f12) (w 0x1e340788017013a 0x1e243c383e10152 0x26543c5801107de 0x60c38a40118016)) (q (w 0xcac42c8d431c52 0x2fb418f846b1616 0x1e04004878d0c3e 0x1dec00880030f12) (w 0xbaa017c0f10222 0xbe0178045802e 0xc527866f0d5d 0x4400583b1005e)))) (q (q (q (w 0x1eac052826c80c3 0x187c5e988d1129a 0x5c0708e330056 0x9b4356402b8762) (w 0x15342a9829d00cb 0x19e1d880170a6e 0x19c4256862100c9 0x5c033880d1b0e)) (q (w 0x188c0c189cc80cb 0x1e3407e80e700ca 0x1843bc83ef0056 0x1e24008802f0016) (w 0x1a140fb40038006 0x7040e3801f1142 0x67415e8263059e 0x460ce86da8017))) (q (q (w 0x358200fc0ad0049 0x1814332866d089e 0x9943d6402584ca 0x5fc22184168057) (w 0xcd415785290a2e 0x1dec0058018805f 0x6600187870f02 0x7ac3c283811451)) (q (w 0xc1f0851f0efe 0x196026878280c3 0x1e1c08d878b00c2 0x14200cc7810032) (w 0xaf44fd858b0c0a 0xcdc07282ae80a3 0xf40178a5f04e2 0xf843c581110f06)))))) (q (q (q (q (q (w 0x1e343bc8271057a 0xc3c3800b0012 0xbe3c0877b0236 0x22da028c0510ee9) (w 0x1e2c028878502ba 0x1de4004878d0d4a 0x1dec01780030016 0x1e02005c7810f0e)) (q (w 0x1982005c00b0262 0xf84005801d081a 0x1e346d787810032 0x20a2005c7810012) (w 0x1b9c16080a1147e 0x1de4423819d0652 0x11f43bd8263057a 0xf84001878709a2))) (q (q (w 0x10ac3c140198016 0x315c364845f18c2 0x185c549874b0cca 0x98c4ca82bd0c66) (w 0xc3c384d10ef6 0x1e32017c00b07c2 0x1e2a00cc02f0032 0x2c00c899513ca)) (q (w 0x6741f7801e805f 0x1e3427c8633057a 0x26543c58019005e 0xf843c3800b09a2) (w 0x943c2400b8006 0x2e1c03c40198006 0x230c51a86290b66 0x297c19b8a510a92)))) (q (q (q (w 0xc3c582630032 0x2c1f08783007a 0x243c6877b0222 0x7fc16c40198f02) (w 0x35f41b789f314be 0x643bc88470652 0x1e343c581110f06 0x1dec13187810012)) (q (w 0x663c0811b0006 0x36da00fc1310f15 0x743c1802591aa 0x1e2c00f801d8efe) (w 0x20ec00c878107c2 0x663c080090f1a 0x19944f9863d1a6d 0x994302802b073e))) (q (q (w 0x98c0a8815d0f0a 0x211c197401f8006 0xf400f88b70ef2 0xf843c581110f06) (w 0x643c080090f1a 0xa146d3401f8ef6 0x161c2f4402b81e6 0x73c01084da805f)) (q (w 0xbc3c2826502e2 0xca42ee802b001a 0x7c3528779108e 0x2c001877b04c6) (w 0x7843c080090f1a 0x1e3408e801f8032 0xf8400e87810012 0x1a3416b401d8f02))))) (q (q (q (q (w 0x6400f801d0f16 0x663c080090f1a 0xae410f81191215 0x1c1435f8e330762) (w 0x87c15c8e330e1e 0x6400b82eb0762 0xec00c401d8016 0x18744e6401f8016)) (q (w 0xb1c340817f0da2 0xca407e80e30586 0x1e3400f8779108e 0x1dec0058019003a) (w 0x37b422f85c4803b 0x1c343c285eb0e42 0x10dc15c8e3311a2 0x1dec1d88003043e))) (q (q (w 0x2c00b82eb003a 0x9c45a1401f8032 0x1de4423869c8043 0xcfc07e80e30042) (w 0x740f0801f0f1a 0x2c00b82eb0ef6 0x4e4124401d8032 0xd641ab80c50dbe)) (q (w 0x54457807d06aa 0x35a459b8a0b116e 0x26aa00fc01704e2 0x1ad4095403b9222) (w 0x14601d8901002e 0x1444be803115f5 0x14ac28c84170c72 0xec1d889010172)))) (q (q (q (w 0x7c3bc83ef0efe 0xc327883b0f1a 0x13ec02e83510086 0x7426883e10ad2) (w 0x2c00c801705d6 0x105c30e89f68063 0x164429b855b1b0e 0x1b42028c2650192)) (q (w 0x266430e817f1a76 0x38c028878518f2 0xc43c18bad01fa 0x1de41f7883b0f1a) (w 0xbac001864f003e 0x740058019002e 0x1a3440b88bc803f 0x7c09b86f48063))) (q (q (w 0x7400c801705d6 0x1e143388986803b 0x2eb429b8051101a 0x843bc83ef0b22) (w 0x743c1883b0f1a 0x5c175801f03c2 0x2e001800b0032 0x243c6852d0595)) (q (w 0x761f0803d0033 0x1e0200fc9fb18fd 0x1e2c0888783003a 0x147c012877e803b) (w 0x743bd804d0f06 0x1e3441d87810f16 0x1c4200ec7810012 0x25fc19c83310766))))))) (q (q (q (q (q (q (w 0x5c17589a10aaa 0xbaa010c00b003a 0x74012c0171272 0xf8430b87850016) (w 0xf600e84d10006 0x9d402a80570325 0x744186811f03ca 0x1e3434680210322)) (q (w 0x5c175877b007a 0x863c3800b003a 0x84019c5690065 0x74005801705d6) (w 0x159c06181f28043 0xf622d85cf090a 0xf8401087830bae 0xbac3c384d10006))) (q (q (w 0xc5400e800b002e 0x8600e801705d6 0x13644b8a6d0e25 0x2ac02c808710d9) (w 0xe42028c2b9055a 0x13402881591a4e 0x38cc10f82b90e36 0x10c2026c3b1002e)) (q (w 0x5c50a8ded162e 0x14638a87270762 0x187433a8dfd0da9 0x1561d889cd0b72) (w 0x34ec16e8d990da1 0x1540bf81870ef2 0x743a580fd01c6 0xab202ec0210016)))) (q (q (q (w 0xbc186803100b2 0x38cc10f82b9009a 0xd5a017c3b1002e 0x37ea018c22b0f56) (w 0x102c3ac86af0c5e 0xbc53680510e2a 0x11b41c28d0e809b 0x13602688d71332)) (q (w 0x13467e8679024d 0x1e3402e877b0062 0xbac01083b1005e 0x193c005801d002e) (w 0x15246f540038006 0x7616a8be08017 0x1962010c1010fd9 0x2012017c5ef0b2a))) (q (q (w 0x128a018c7f30012 0x30b4739404d92ce 0x123c05e4051833a 0x5c66b801a80b3) (w 0x389a00dc2690042 0x17631581830672 0x169a030c1030eb9 0x3c3f5406782a2)) (q (w 0x54415d8bbc80e7 0x14fc59d857280f3 0x9c46f8b4c80fb 0xf2c0264085812a) (w 0x24682878c809b 0x254088806f0452 0x1be3c580030efa 0x21e3bf86611145))))) (q (q (q (q (w 0x1e24094806f00c9 0x2417840658f02 0x1c640ae8db0811f 0x282c45b8a5f14a2) (w 0x14b43bf8d07006e 0x23c1828c590f0a 0x7ec3bc8549066e 0x243c680650ef6)) (q (w 0x1e0c3c580030efa 0x1e043c4812900de 0x444606877a806f 0x1dcc004878d0252) (w 0x2dac3c140658f02 0x1dcc004878d00ca 0x2c243bc40658f02 0xa0c25c8967109e))) (q (q (w 0x328c1e5848b0a6a 0x13d4004878d05aa 0x1be3c080030efa 0x1bc3c385d91b21) (w 0xdc3c080090f1a 0x211c4f0406f80ca 0x172c30e8b390d8e 0x1de4425819d0d0a)) (q (w 0x1e3403787830a92 0xf2c16a85ab0012 0x23e001877d0f02 0x328204ecc9b188d) (w 0x23c19b8d0702fe 0xc3be82d50796 0x1e3403787830a92 0x273a047c7810012)))) (q (q (q (w 0xc1431680750b62 0xcac19b877b1abe 0x1e1c2ec888d0f16 0x1bc3c18549011e) (w 0x1e04004878d0006 0x2d3201bc065006e 0x25fc3bc819d185a 0xc3be878305c6)) (q (w 0xdc11e878b09a2 0x1de4077860080cb 0x25403285410022 0x4601b80030efa) (w 0x2144133852b0295 0x170425e88df082e 0x19601380950af6 0x1e2c04b80510085))) (q (q (w 0x3c0328783004e 0xdc001877d047a 0x9c466c804a8087 0x92c35085bc8097) (w 0x12c131874b15de 0x1943c180430ef2 0x1e3400784bf01aa 0x16ac11e878b0022)) (q (w 0xc3be8095006e 0xc01684ba8023 0x193c75d801705d6 0xb63c1801705d6) (w 0x335c01680850f19 0xdc268878305c6 0x28a016c0030efa 0xbac346898b15a2)))))) (q (q (q (q (q (w 0x1e1c00184bf01aa 0xb401b85410022 0x10e01b80170efe 0xdc016841b0ef5) (w 0x117c710866c8097 0x98c16783750856 0xb404a83ef0096 0x12fc17580030efa)) (q (w 0xdc021878d001e 0x2c0c03e886c80a3 0x1d9409680e915a2 0x1d2c4c88ccf06e6) (w 0x111c3b9804b04c6 0x17a402887790176 0x35401382eb0b0e 0x10c3c6800f097e))) (q (q (w 0x2540088787005a 0x4601b80030efa 0x2e42048bd90505 0xe642888e350916) (w 0x443c488950f0a 0x1df426882e309ee 0xdc00b82eb0006 0xb415d8456805b)) (q (w 0xc3be80110f12 0x1e0c01b801705d6 0x168421988b0805b 0x12e2c583990087) (w 0x1df416a86a90022 0x4405340518006 0xc52028c0510f0a 0x1460288065801e)))) (q (q (q (w 0x23dc2b6861d1229 0x57c47d846f005e 0x17b45318597162e 0xbe02980030b0e) (w 0x1acc09585eb00f1 0xf7c3c6802f0f0a 0x5c3bf802d096a 0x1e2401b80510f0e)) (q (w 0xbe001877d0022 0x21b4512846f01f5 0x17b43e08d39162e 0x1e2425a858713a2) (w 0x543e0821080a7 0x9c450588b701b6 0xc3be83990576 0xbc3bc80530f0a))) (q (q (w 0x1e1c00b877f005a 0x443c4803700a2 0x24a008c037008a 0x26fc00ac0110a4e) (w 0x1932016c0030efa 0x176c44384ff0436 0xb43c2801f1326 0x1e2424b811b0f16)) (q (w 0x7e00480030efa 0x134016c5d90f0d 0xc3be8a650f0a 0xbe004878d0c9e) (w 0x7c01780150f15 0xc3be84f5137e 0xcac6a18602802b 0x27745f6831f083a))))) (q (q (q (q (w 0x1343c3861f00ba 0x1dec12180150f0a 0x7c327802f0222 0x1df43c184f50022) (w 0x56004878d0006 0x1e1a00fc4d50021 0x7c1f6802f9cae 0x1e3400880030efa)) (q (w 0x18d43bd401f8012 0xde0088a650222 0x29e425184b905e9 0x2af40d8404d89ea) (w 0x1e1c30f8de710aa 0x1e2401b8785009a 0x1e3400a8779003e 0xc3be800909ea))) (q (q (w 0x11200ac7830022 0x19cc00a87810d5e 0x24e43c283990e8a 0x1e04022801109ee) (w 0x1df43c1801505c6 0x32cc3bd40158006 0x5401bc1fb003f 0x14600180090f1a)) (q (w 0x243c68003006d 0x1de201bc0150f16 0x5640948037116e 0xde3c080110f0a) (w 0x4a43c580510f01 0x1e3431a801080a3 0xc1404340538012 0x1de4029877b18b2)))) (q (q (q (w 0x9c094878b00a2 0xc3be8781006e 0x4401280278f12 0x9406a80b4804b) (w 0x960018789004e 0x25140b4859d0019 0x113c0d2845904a2 0x311c3ad8a790c3a)) (q (w 0xc3be83cb0ba2 0x94004864f002a 0x1e1401680278022 0x1e3400880251432) (w 0x1e3400a80f70012 0x194472340378012 0x19cc33b86c10b2e 0x542a4886108da))) (q (q (w 0x1e34008802502b2 0x32028c7850012 0x2c3c2258059182a 0x30fc1cc8517016e) (w 0x1da029c4f30a52 0x1c6465f8a2b1b9a 0x62403080bf018e 0x152452f800b1abe)) (q (w 0x94404480530efe 0x14401387870c3e 0x193c00a80030efa 0x4401280090f1a) (w 0x2e3c080370f16 0x540ac833700d1 0x943c080090f1a 0x9e00587790022)))))))) (q (q (q (q (q (w 0x1df4013809d0f09 0x243c680150006 0xbc00587790f02 0x243c6800b0ef2) (w 0x112005c0110f02 0x44012800b1432 0x1e142e8804a804f 0x193c001877d004e)) (q (w 0x9400b877f0d52 0x112013c00b008a 0x1412017c00b14da 0x21b404c84ad0226) (w 0xde2a185710e2a 0x8bc2378b1710d9 0x12d4758865b0cb2 0x114012802f002a))) (q (q (w 0x15b2025c0110016 0x188c38a86ab14d2 0x1e1c0178eb10096 0x440228025004e) (w 0x12e00a800b0a86 0xde2f98e2f006d 0x60c2c280670369 0x17ac01b822f14de)) (q (w 0x1e141cc802f0096 0x9c3c38d1f096a 0x1dfc00a80030efa 0x1140128eb1002e) (w 0x2ea2001c0110016 0x16c24285610f9a 0x77c00181168017 0x27ec09184a70f66)))) (q (q (q (w 0x46001858b13d2 0x13dc2e88c5d0c91 0x56001858b0732 0x32012c57f0019) (w 0x2fa40588873135a 0x12430383a9085e 0xb440b7858b050e 0x18c20240278006)) (q (w 0x120427982bb079a 0xeda017c0030732 0x187c1928ca701c6 0x222448686e0806f) (w 0xaaa025c003059a 0xb3413e816f0576 0x1e1a028c00305e6 0x643c540539ca6))) (q (q (w 0x335c3c0878b1b3e 0x36432540198f16 0x23640bb829a80b3 0xbe457b405b8006) (w 0x1484123405d8006 0x1dec1928cb30f06 0x73c0a4806c80c3 0x3a0c1ea81c70122)) (q (w 0x5bc008826504c6 0x4600182d1005e 0x443c480270059 0x15443b98b6b0f06) (w 0x1aa43c0806105a2 0xc0b782a90032 0x122c32440119122 0xe6415d851109ee))))) (q (q (w 0x26b44ab40278006 0xea421789970162 0xb62c582870092 0x292a017c8270031) (w 0x209c3c140618632 0x2f1c2cc40678032 0x14dc3d4878713f6 0x6403384f1102a)) (w 0x19e00187810962 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,53),(2,216055242866692),(3,139103321989175),(4,2089175),(5,9408924972660920459489),(7,2089172),(8,1031441421179478056),(9,31133049948873632766033936),(10,76171182113334441696469193),(11,712789),(12,1745020),(13,1139528361791193152),(14,8781690628810659381288),(15,12885942369),(16,963838496421363776),(17,85770296369217),(18,6789140490836857880628),(19,1031448024021803048),(20,127008962437172),(21,7932969247590541787283),(22,5111761501162993490193146876166184),(23,117106511978551),(24,131949851967574),(25,563003284634738729),(26,1761406),(27,65289926931160952537096247),(29,563006584109211670),(30,631422266339602931684231151657),(33,9298240004618901536964),(34,1015895),(35,100609676443681),(36,1062976521021718568),(37,1031442526463516712),(38,76775645023141756283838665),(39,7969930299079092658311),(40,1031434827868717096),(41,1035897740867674167),(42,9408695218151759618086),(44,8449581681490281930804),(45,1139536614236102839),(46,139104396026043),(47,79723788034088),(48,860244158374666281),(49,110510113611816),(50,1736829),(51,72846230199903712140779561),(53,70125113998062017532010536),(56,4612140924325849178129),(57,14228111444),(61,864753254486409257),(63,463910896545333255),(64,35737148137504),(65,218256749289476),(66,77078319244936979051782184),(69,1013432526336352469),(70,8301904132363334688808),(74,132506789158952),(77,8523427176536958017576),(78,69823915659915023140790327),(87,562999987039518749),(90,1736791),(101,1135039063399112893),(102,77077211818719932001476630),(103,76473450452707501073137704),(104,117107988783156),(105,53332421566496),(106,132505446154312),(107,117108525670452),(108,117107988668468),(111,62126769496105),(124,5172611206155225509463818109321268),(127,62128917241929),(130,16624648652236997357780996),(131,869298644212678696),(134,7010591510958326538280),(135,869295340913229876),(136,15101075580),(144,472950223541218124266982146088),(146,9408924955616275120230),(159,8523224525002509361192),(173,454917443333464069),(176,37783101282009972822343720),(177,85771571568737),(179,95118829191208),(182,90718635196456),(183,125905154768936),(185,30239120072723),(189,1026915284114505769),(202,100617059360808),(203,96218475716648),(204,127005338427432),(205,100616522227752),(206,127005875298344),(207,127004801294376),(216,495452588557656105),(227,8560118009300832780328),(228,8560081975006121230376),(229,8560118003803140194344),(231,8560118009300698333224),(248,4685968447310448222249),(249,77077913371533558714646569),(258,596759038729724023150413791284),(266,17046446145),(271,572025879065714767),(280,594281042772628935630511308840),(284,10469777495),(293,1148555360108077246),(298,132503634845841),(305,132504104607784),(306,132506789388328),(317,235234904478833254124061311020),(318,12282388532),(319,12550823988),(320,12013690932),(321,110510717607976),(323,128108608659496),(335,846777896962129972),(336,846777896961998900),(337,828760198978109492),(338,846774597487591476),(339,846777896022474804),(348,572025877320769606),(349,128108474212392),(357,10470023265),(358,101717106917416),(360,106115287646248),(362,128108608430120),(373,8322211924),(382,106115556941876),(389,1139511871331786804),(393,77078282130749906077515828),(394,2080893),(404,12953575607),(413,9408852893623250985012),(415,140200686117036),(423,1040455223410860242),(431,2081020),(433,9408924975959052558526),(434,855785096552194183),(435,959372835784204340),(437,1148524020670799912),(438,72846340749789057327202344),(452,855785096552300596),(468,8560320698773867495464),(481,14295474272),(490,8560320691626237272116),(503,12819292285),(505,292768063391244305),(511,8449478081103512387636),(518,16979828832),(519,224306412503116),(544,69827377619015),(553,77078245336349749439611014),(557,77077913371533560258347208),(571,508966136420245521),(581,123709689569481),(603,4685968437415044980791),(613,959370085729984564),(641,140204713058529),(645,972894630654926900),(677,846777897297674292),(680,7859182271294428389428),(684,1013430327178879126),(695,81922609283100),(699,1022420481855356980),(701,1148550411634614491),(717,7121298999746991915048),(733,463909248888594464),(736,9408924972110761763009),(754,47834259382294),(765,76473450461726245737996340),(766,6936804489577269592116),(774,72845197092194933309243432),(776,77078282337941882249027756),(777,9335097462319832473640),(792,20937876514619975096159613612529664041),(843,140203706269819),(868,9408924972110761697320),(880,8449437548705657290792),(892,106115287662644),(903,216060075294796),(906,224854020571180),(909,222657145061452),(918,3252551),(921,218259904036963),(923,217709342736460),(924,53332152868902),(926,454917444138770437),(928,70126147164364328548991125),(943,549493036313665555),(945,463918595274448951),(950,76473450452709699157786676),(955,1139548160517480500),(992,508963389318815791),(1009,963886877013344311),(1010,101709120962600),(1029,4362526749),(1030,463922444504809545),(1034,69827377741879),(1037,8892402623948134940845),(1039,69825297276990),(1040,463909248217456662),(1041,463909248217432086),(1042,463922444504735766),(1043,69827377766455),(1045,572024230469492798),(1047,67624126308374),(1048,69825297047574),(1053,1040509),(1054,9408924972110761861310),(1064,1148541614333436064),(1074,35737752207393),(1076,382848854179086342),(1078,3320765255823988736044),(1081,959370087072161844),(1084,828760199582089268),(1087,9334881264242776244252),(1088,140200551833772),(1090,139100905914420),(1092,968374534258720808),(1098,8389533797),(1102,571992890495352870),(1107,69823350833181),(1109,109960826789897),(1113,1022420481855488052),(1128,8523849836),(1132,1139516820879081524),(1140,15905824890),(1147,68727664648261),(1148,7859141735599918260276),(1158,117107988676660),(1160,1024083),(1168,69825297104947),(1170,391851654649405462),(1178,68727664943205),(1181,1126024165952250003),(1184,6510329885),(1185,1013431976379195542),(1197,14362534021),(1201,8560320698774203703348),(1213,3800452665382795665449),(1215,69827377684535),(1228,463926292795432998),(1247,123709488275657),(1248,69826572460105),(1249,1148524020133584948),(1250,508966136420106257),(1251,563012081197359145),(1253,70126147164364874680680500),(1257,8449568153646620778548),(1265,56631627399206),(1267,131951059410985),(1268,1085494519158644788),(1287,8523358240),(1301,31131979875570177766735876),(1306,69825498669118),(1310,62126769381408),(1315,14295203927),(1320,69826371133495),(1334,1024059),(1344,118209782145156),(1352,463922444504588329),(1361,8781695141208057897161),(1363,69823350923296),(1365,4362559520),(1368,22542538678277),(1375,69826370822199),(1382,27204004132632391682940934),(1402,68916741670855888258367620),(1407,906210194089666827543604756526),(1421,106115288719412),(1426,65289669010055925983150215),(1438,2555860939762476901350322098241609),(1446,15101239502),(1447,6510272544),(1461,8523620381),(1492,1148555360108077278),(1494,1148550411231813822),(1513,572025879736934462),(1518,572019279445549097),(1551,38386715538020300621275180),(1557,423386197889835030),(1580,9335137994714801250492),(1599,16980385998),(1607,53331213131793),(1608,3984951635166512840726),(1610,139101174472756),(1634,7969930299079227113481),(1640,495452587550883862),(1642,10469777502),(1643,16980287575),(1647,1918587497101152796676),(1653,1071983720074371111),(1657,3800484190580187258921),(1659,463901001410486280),(1663,4827785482278566801817606686490711),(1676,311994743623349224523654709292),(1682,8302034750498370273430),(1684,572024229798355023),(1688,14646962515047495122948),(1692,8389492795),(1697,62126769553453),(1702,68727664943181),(1704,572019281995808830),(1706,8892402629996791070865),(1713,53332152950839),(1725,55531042127949),(1728,1148550411634647175),(1729,17046183968),(1739,1819484489450373164),(1751,2064511),(1757,1148550411634647238),(1767,122601385541654),(1770,53331481927712),(1776,1148524020133707828),(1779,4685981958111276490793),(1780,4685981958108659130390),(1803,1753173),(1812,572019281995743270),(1817,572013783632502857),(1832,563012081533165641),(1839,67625804152854),(1847,69827377872951),(1853,8389533741),(1867,46734747738185),(1868,807167736395659413863899660294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x14ec0718d250f05 0x110433b8c1f0566 0x16dc29b85f50756 0x379c46881b11a9a) (w 0x1a340c38bd30c3e 0xbc1a7878280d3 0x19c3c480690f0e 0x25fc00c87810962)) (q (w 0x1692008c0190022 0x1aa414380490196 0xbe001816f0032 0x73c020890d0049) (w 0x99413183d5038e 0xb2012c00302de 0x940b780190d52 0x23a4333402d8006))) (q (q (w 0x1134229868b0c22 0x36ec6c081f30c66 0xc2e789e908b6 0x19e2a1897a8083) (w 0x1a632f822f0c61 0xad2036c3b11041 0x58a037c92519d6 0x1dec3f2855100d6)) (q (w 0x35415d87891ac6 0xc0b7858f0efa 0x1e046b1878280d7 0x1d6008878d0012) (w 0x1dcc2398c8f0025 0xb42a887890f0e 0x1d43bd87e5004a 0x243c0878300d6)))) (q (q (q (w 0xc0b780110f1a 0x96013877c8027 0x99400587630f0d 0x9e0048781004a) (w 0x1e3400487630f01 0x67c02f81c880d7 0x11dc0f789cb0eca 0x17ac21786190996)) (q (w 0xa1c024802f0752 0x1e2403587870b16 0x940b786a9004e 0x9e00180190f1a) (w 0x3bc1d88dcf0199 0x1dec3f2802d0f0e 0x1e040098025004e 0xc008878d0012))) (q (q (w 0x1e040c387388027 0x10a012c78d0012 0x943c3858b0ba2 0x163c3be80d50732) (w 0x443c180130d52 0x1043c340258032 0x243c082a900ce 0x1e22013c3e10f1a)) (q (w 0x1e0c012802701fe 0x1e3400487810032 0x33da012c0130022 0x208c4f383ab198a) (w 0x1dec42880ef0292 0x1e1c245818701be 0x5428884f70f12 0x163c3be80d50732))))) (q (q (q (q (w 0x243c080190d52 0x18402a40158f1a 0xf43c381870762 0x1b2013c3e10f02) (w 0xb6004878101de 0xccc47b855304f5 0x24941f58e5f09ba 0x29b4034402f81de)) (q (w 0x6046cb403d8be6 0x1c52020c2b50562 0x1c6c020832d0666 0x12b40574041881e) (w 0xeb401e80408087 0xbe07789c7005e 0x74411d85f515fd 0x118c38780410eaa))) (q (q (w 0x3bc021802f08d6 0x1e2401685210ee6 0x4c0128015004e 0x643c680090f02) (w 0x8e43c040118022 0x34415140138012 0xb442a840158502 0xc02c40258006)) (q (w 0x560018014804f 0x13c44a185590115 0xbe001833a805b 0x14201ec04b0ef1) (w 0x1b843be890d0336 0x1060018779059a 0xfbc163819b1219 0x643bc82cd0dc2)))) (q (q (q (w 0xec3c340498006 0x1de4024802901c6 0xf43c080410032 0x7c3c1403b8006) (w 0x2437c878d003f 0xe2201ec0030f02 0xf44e983ef1502 0x1e0400c877904fa)) (q (w 0x2a04016403d8006 0xf427880270ef2 0x1de2013c0110f02 0x2c941ff402d8022) (w 0x274c006804f06ca 0x1ea01ec07b0df2 0x8e4001803b06ce 0x1062c780d50f12))) (q (q (w 0x1d4469c8a3d0bfd 0x16ec069871b10da 0x219421c8dd50102 0x14ac28c877b082e) (w 0xec400c858f06ce 0x104014803b0f0e 0xb43c182390006 0xf2020c0270022)) (q (w 0x13dc3c4850b0916 0x3541f783990a22 0xec00c858f0efa 0x21b201ec00304fa) (w 0x87c71982b9154e 0x152024c3b10b76 0x1243c682c902fe 0xfbc13e80470102)))))) (q (q (q (q (q (w 0x155440640498006 0x1e340bf85b90cea 0x1243bd8de107fe 0xc01487870762) (w 0x38c72f86ae8097 0xf43c383b10096 0x6401680290082 0xc01380110076)) (q (w 0x4400782148023 0x36bc3b6877a804f 0x1e34001816f0022 0xd7a014c011001e) (w 0x3162016c011001e 0xc016877b192a 0x21a402b8104805b 0xc0c3807f036e))) (q (q (w 0x1e1c3458d2916d6 0x1db42fd81510eee 0x18143bf877d0ef6 0x3c3c6802d1b5e) (w 0xc3bc80290022 0xb6413878a8053 0x340ef81970395 0x9fc30989630506)) (q (w 0x325414f88b30502 0xc0b782bb005a 0xec11880528077 0x3c3c687790fca) (w 0x1dec3c080290f12 0xee0018011004e 0x1201ec09d0f0d 0x130c3958ab102e6)))) (q (q (q (w 0x151401c8675077e 0x379c6f481b10b6e 0xf8401e861f030e 0x1e0401487890f1a) (w 0x443bf800f0ef2 0x144e0877c800b 0x1e3401487890076 0x9c3c08011001e)) (q (w 0x9e00880b4800b 0x443bf4005800a 0x31fc24280ce8053 0xe600180050f06) (w 0xa8a01dc003053d 0xc150403d8006 0x12e0018b1a8083 0xa9a027c0030549))) (q (q (w 0xc06b40518006 0x15600180d880a7 0x9fa02cc00304f9 0xc64a405f8006) (w 0x19e001854a80c3 0x21e2034c0031bc1 0xc442406b8006 0x1d600185fc80db)) (q (w 0x236203bc0030625 0xc47c40798006 0x1f60018cde80f7 0x15ba03fc0030df1) (w 0xc18540878006 0x22e001887e8113 0x270a047c00310e5 0xc48640918006))))) (q (q (q (q (w 0x25e00182048127 0x27a204cc003021d 0xc1b3409d8006 0x28600182fc813f) (w 0xea2051c00302c1 0xc0b740a58006 0x2a600182d0814f 0x5b2055c0030aed)) (q (w 0xc02340ad8006 0x2be00182cc808f 0x166a058c00302cd 0xc07c40b38006) (w 0x2e6001836c816f 0x41a05dc0031111 0xc43240bd8006 0x1e2c01c87888007))) (q (q (w 0x1e2c002840c8073 0x1d941148d54817f 0x7c430e83f3114e 0x1dcc088877b064a) (w 0x1430280bf0f06 0xe63c480390f16 0x143c185030f19 0xe401880390f16)) (q (w 0x192018c029002e 0x1e0a018c0310022 0x18dc0ef4005800a 0x1e1c008809d012e) (w 0xe63c5860500ba 0x1e1c2e7800b0629 0x1e2400280310072 0x284020400b8ef2)))) (q (q (q (w 0x20bc03e84c28063 0x1e1a01cc10b0ce2 0x2c3bd84f5006e 0x21b201bc005000e) (w 0x1a4c1d7818b1d2e 0x20ac6a88e290ce2 0x187c55f83251a86 0x14003877d0ef6)) (q (w 0xa4005878b006e 0x9bc02740378f0e 0x5fc0cc889d00da 0x1dec25b861d0b8e) (w 0xa1c052874106f2 0x4401b858b009a 0x29c35e800b0c9e 0xa4002878b000e))) (q (q (w 0x1e1c30f8e6f006f 0x29c01b809b0016 0x106026877c806f 0x13601b8bdd0015) (w 0x20bc15a875f1a61 0x1dea027c7330106 0x134002878b000e 0xcdc5e98786800f)) (q (w 0x104026c0070016 0x2c32780050d7a 0x15c1c18e98800b 0x1cdc396804f0002) (w 0xcdc40a85570a9e 0x16ac00280291ca2 0xdc268858f009a 0x1f8a000c00b000e))))))) (q (q (q (q (q (q (w 0x60008e170022 0x44002c00f0f19 0xdda000c001000f 0x2840a3808d06d6) (w 0x600087788017 0x11c008800f1b05 0x11c50740118002 0x1dec41d81108053)) (q (w 0x1dec02d8dae806f 0x1c3c080010022 0x2b401e4001804e 0xb43bc400780aa) (w 0x1832008c09f0a5a 0x4416540278152 0x3405680508023 0x1060478093005b))) (q (q (w 0x1360318197004d 0xb2008c0110efd 0xac006402d811e 0x2ec05480b1015a) (w 0x46008801e8057 0x1e0a018c0530061 0x743c340118022 0x187401387890c3e)) (q (w 0x18a456689e2803b 0x2a8c04380aa804f 0x9c3c3819f05aa 0x740bf82b701d6) (w 0x248440f861d1af6 0x1e140548a51146a 0x2841f083370a92 0x22414180010ee6)))) (q (q (q (w 0x25046d787730152 0x18403a401d8a92 0x1df441d83810f16 0x43c280a9003a) (w 0x36ba00ec01f0022 0x743bc802b00f2 0xe200ec783003e 0x1b14075866f0e7a)) (q (w 0x1e142a483371062 0x22a013c2cb0002 0x20ec07a878b16d6 0x1de402c83290586) (w 0x743c1802700fe 0x463c0801f0022 0x2c402f804d03bd 0x940508031005a))) (q (q (w 0x4200ec0a900a6 0x1ac0bd401f948e 0x2b43438af4804f 0x2a401280530062) (w 0x20ec00f402b8002 0x1e12008c011016a 0x202c3b9401f8002 0x443c58527005b)) (q (w 0xc401487788063 0xdc00840299076 0x6c3c540118052 0xa626885690037) (w 0x9e00080270079 0x1dfc3bd809f0ee5 0xde05e80408063 0xd600880350f01))))) (q (q (q (q (w 0x1201cc0110f19 0xf0a002c0110032 0xd400b80731ac6 0x663bc802d0022) (w 0x24c00680771275 0x6540cd807b005b 0x1c1f7878d0582 0xf60088059015e)) (q (w 0xd401e801700e5 0x16ac2c68351000a 0x5e00880010032 0x2bc02c83490219) (w 0x2c40908066809b 0xb14160803f1102 0x1c03d802d0336 0xb602680af00b2))) (q (q (w 0x13600785210ee5 0x1634400803d001d 0x1409f80010022 0xd4400b80af00b2) (w 0xfc09040058032 0x16400a803b001a 0x143bd400d815e 0x18c05c833e802b)) (q (w 0x25405b80410166 0x5e13180a90efa 0x6600e84fb0055 0x1cc01c80170029) (w 0x324200ec0110f12 0x9407781510a86 0x1e143bc85ed0026 0xd40008cd70f16)))) (q (q (q (w 0x740398039002a 0xac009401d8022 0xe4004801509f6 0x1cc00e83e10ad2) (w 0x2143e540138022 0x1e2400b80050fa2 0x243c08cd70026 0x5e00880730072)) (q (w 0x7659e85531049 0xe400580190ff1 0x1c400e400b8152 0x1d943c380ef0086) (w 0x443c287790ee6 0x1e0c01786c90002 0xe405480090f02 0x543c5800b0f12))) (q (q (w 0x243c08cd7002e 0x4400980730072 0x5e73d80a28017 0x8200cc0130f05) (w 0x1f0400b401d8052 0x18fc34b40218b0e 0x1e1c5a68579126a 0x7c3be88510042)) (q (w 0x1400c801d0ef2 0x24005801300e6 0x5a00cc0110072 0xbc3b289c5046a) (w 0x2a400f85ed0f06 0x2400c80150036 0x2c0098039000a 0x2204058800c800b)))))) (q (q (q (q (w 0x1c0ce82c1058a 0xda003c0af00b2 0x1c2c6802d0122 0xe40398005015e) (w 0x3a002c0110002 0x1601c8005097e 0x492003c01100e5 0x1374548817f0756)) (q (w 0xd407785430e72 0xe43c4877d000a 0x2d3a005c7790f06 0xd404c877b0006) (w 0xe00582a90f06 0xad430e831906c5 0x1e1c077818719a2 0x1dcc405877b0b82))) (q (q (w 0x26fc3c087790a42 0x2eb45a6400b800a 0x1e04022800b07de 0xe43be8789137e) (w 0x1e2a001c0070006 0x143c1852d0066 0xd401182ea8017 0x2e00187830016)) (q (w 0x3bc2a1891109b1 0x1e0c3c08cd70f16 0x3601c87790012 0x150c66a810b0061) (w 0xe400487830f02 0x9a005c00b001a 0x1a4048895b0126 0x440058072801b)))) (q (q (q (w 0x1de4405804c8017 0x1792009c00b0072 0x346451580e3095e 0xec44cc804902b6) (w 0x1e1402380810b0e 0x40088005006a 0x95445581b8802b 0x68c0ef881b0452)) (q (w 0x1a8c29b8cff02fe 0x92c36a84170cfa 0x2eb402c86330af6 0x2aac00a4017800a) (w 0xfbc01a80170f0e 0xe4003851f0f16 0xc1f08013008e 0xc6403740078016))) (q (q (w 0x18cc5d486d50cfa 0xc640778c2b0a6e 0x146798787107a 0xe43c28779006a) (w 0x12c00640138002 0x4c02c877b0012 0xc003877f0072 0xe3c480050016)) (q (w 0x1cc66b88950f15 0x243c087850006 0x12fc00880010072 0x400780388003) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h30 h44 h52 h58 h59 h60 h64 h76 h110 h122 h123 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4153,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1130 21),Z1866,(R Z2777 u53 53)⟩,⟨(R Z323 u5 5),(R u121 Z1271 121),Z2043,(R u121 Z2941 121)⟩,⟨(R Z643 u5 5),Z1540,(R u37 Z2290 37),Z3495⟩,⟨Z941,Z1726,(R u110 Z2476 110),(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1168 85),(R u37 Z1912 37),Z2812⟩,⟨Z405,(R Z1337 u122 122),Z2062,(R u121 Z3143 121)⟩,⟨(R u15 Z735 15),Z1558,(R u110 Z2368 110),Z3632⟩,⟨Z979,Z1757,(R Z2588 u122 122),Z3959⟩⟩,⟨⟨(R u65 Z117 65),Z1199,(R u37 Z1969 37),Z2850⟩,⟨Z476,(R Z1389 u123 123),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z803 u12 12),Z1584,Z2388,Z3696⟩,⟨Z1029,(R Z1788 u33 33),Z2630,Z4056⟩⟩,⟨⟨Z174,Z1224,Z2016,Z2886⟩,⟨(R Z511 u76 76),(R (R Z1470 u30 30) u157 157),Z2205,Z3322⟩,⟨(R Z904 u17 17),Z1635,Z2416,Z3871⟩,⟨Z1076,Z1818,Z2692,Z4113⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1140 21),Z1870,Z2792⟩,⟨Z353,(R Z1282 u81 81),Z2047,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R (R Z670 u69 69) u79 79),Z1544,(R u110 (R u101 Z2310 101) 110),Z3505⟩,⟨Z946,Z1730,(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z3936 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z70 65),Z1182,(R u101 Z1934 101),Z2823⟩,⟨(R u1 Z420 1),Z1341,(R u57 Z2070 57),Z3158⟩,⟨(R u15 Z744 15),Z1562,(R u110 Z2372 110),Z3642⟩,⟨(R Z985 u81 81),(R Z1763 u97 97),(R Z2593 u122 122),Z4032⟩⟩,⟨⟨(R u65 Z127 65),Z1205,(R u37 Z1974 37),(R Z2855 u117 117)⟩,⟨(R Z480 u12 12),(R Z1393 u123 123),Z2152,Z3251⟩,⟨Z823,Z1597,(R u15 Z2392 15),Z3773⟩,⟨Z1038,Z1798,(R Z2644 u123 123),Z4063⟩⟩,⟨⟨Z183,Z1228,Z2022,(R Z2909 u128 128)⟩,⟨Z528,(R u85 Z1488 85),(R Z2219 u123 123),Z3351⟩,⟨Z921,Z1646,Z2435,Z3900⟩,⟨(R (R Z1102 u30 30) u150 150),Z1831,(R Z2699 u124 124),Z4122⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1144 21),(R u101 Z1889 101),Z2796⟩,⟨(R Z376 u136 136),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2051,(R u57 Z3112 57)⟩,⟨Z718,Z1549,(R u110 Z2356 110),Z3521⟩,⟨(R Z959 u17 17),(R Z1737 u33 33),Z2547,Z3946⟩⟩,⟨⟨(R u1 Z90 1),Z1190,(R u101 Z1938 101),(R Z2832 u53 53)⟩,⟨(R u65 Z443 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z2093 121),(R (R (R (R Z3183 u30 30) u46 46) u58 58) u190 190)⟩,⟨(R u15 Z781 15),(R u15 Z1569 15),(R u110 Z2377 110),Z3651⟩,⟨Z992,Z1773,Z2610,Z4041⟩⟩,⟨⟨Z139,Z1216,(R u101 Z1988 101),Z2862⟩,⟨Z495,Z1431,Z2170,(R (R Z3259 u123 123) u128 128)⟩,⟨Z883,Z1606,Z2399,Z3816⟩,⟨(R u21 Z1044 21),Z1808,Z2676,Z4070⟩⟩,⟨⟨Z262,(R u57 Z1239 57),Z2026,(R u57 Z2924 57)⟩,⟨Z532,Z1527,Z2250,Z3385⟩,⟨Z925,(R Z1655 u128 128),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3914⟩,⟨(R u85 Z1107 85),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2766,Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1158 85),Z1905,(R Z2803 u117 117)⟩,⟨Z401,Z1325,Z2055,(R Z3129 u53 53)⟩,⟨(R u15 Z729 15),Z1553,(R u110 Z2362 110),Z3547⟩,⟨Z969,Z1752,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3952⟩⟩,⟨⟨(R u1 Z103 1),Z1194,Z1958,Z2840⟩,⟨Z459,Z1372,(R u121 Z2106 121),(R u110 Z3204 110)⟩,⟨Z791,(R u15 Z1573 15),Z2383,Z3668⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1783,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4050⟩⟩,⟨⟨Z160,Z1220,(R u101 Z1998 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z505,Z1447,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3317⟩,⟨Z898,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2409,Z3825⟩,⟨(R u85 Z1060 85),(R Z1813 u97 97),Z2683,Z4104⟩⟩,⟨⟨Z287,(R u57 Z1251 57),Z2031,(R u57 Z2928 57)⟩,⟨(R (R Z560 u76 76) u79 79),Z1533,(R (R Z2273 u76 76) u124 124),Z3445⟩,⟨(R Z930 u81 81),Z1712,(R u110 Z2465 110),(R (R Z3924 u12 12) u76 76)⟩,⟨(R u85 Z1111 85),Z1853,Z2770,Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4163,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1131 21),Z1867,(R Z2778 u53 53)⟩,⟨Z336,(R u121 Z1274 121),Z2044,(R u121 Z2942 121)⟩,⟨Z654,Z1541,(R u37 Z2296 37),Z3496⟩,⟨Z943,Z1727,(R Z2486 u128 128),(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1170 85),(R (R Z1931 u46 46) u166 166),Z2813⟩,⟨Z406,(R Z1338 u122 122),Z2063,(R u121 Z3144 121)⟩,⟨(R u15 Z736 15),(R u15 Z1559 15),(R u110 Z2369 110),Z3635⟩,⟨Z980,Z1758,(R Z2589 u122 122),Z3960⟩⟩,⟨⟨(R u65 Z118 65),Z1200,(R u37 Z1970 37),Z2851⟩,⟨Z477,(R Z1390 u123 123),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z817,Z1586,(R u15 Z2389 15),Z3756⟩,⟨Z1035,(R Z1791 u33 33),Z2639,Z4057⟩⟩,⟨⟨Z177,Z1225,Z2017,(R Z2906 u128 128)⟩,⟨Z512,(R u85 Z1475 85),Z2211,Z3325⟩,⟨(R Z906 u17 17),Z1638,Z2420,Z3872⟩,⟨(R u21 Z1077 21),Z1819,(R Z2694 u124 124),Z4114⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1141 21),(R u37 Z1873 37),Z2793⟩,⟨Z370,Z1288,Z2048,Z3105⟩,⟨Z671,Z1545,(R u110 (R u101 Z2311 101) 110),Z3506⟩,⟨Z954,Z1732,(R u121 Z2516 121),(R (R Z3938 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z71 65),Z1187,(R u101 Z1935 101),Z2824⟩,⟨(R u65 Z434 65),Z1352,(R u57 Z2074 57),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R (R u15 Z748 15) u143 143),(R u15 Z1563 15),(R u110 Z2373 110),Z3644⟩,⟨(R Z988 u81 81),Z1765,Z2594,Z4033⟩⟩,⟨⟨(R u65 Z128 65),Z1206,(R Z1983 u167 167),(R Z2856 u117 117)⟩,⟨(R Z481 u12 12),Z1421,(R u110 Z2156 110),Z3252⟩,⟨(R (R Z824 u76 76) u79 79),(R Z1600 u79 79),Z2394,Z3774⟩,⟨Z1039,Z1799,(R Z2645 u123 123),Z4067⟩⟩,⟨⟨Z186,Z1230,Z2023,(R Z2910 u128 128)⟩,⟨(R u15 Z529 15),(R u85 Z1490 85),(R Z2220 u123 123),Z3352⟩,⟨Z922,Z1649,Z2444,Z3908⟩,⟨(R u85 Z1103 85),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2753,Z4123⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1154 u151 151),(R u101 Z1891 101),Z2797⟩,⟨(R Z377 u136 136),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2052,(R u57 Z3117 57)⟩,⟨(R u15 Z725 15),Z1550,(R u110 Z2358 110),Z3524⟩,⟨(R Z962 u17 17),Z1749,Z2560,Z3949⟩⟩,⟨⟨(R u1 Z91 1),Z1191,(R u110 (R u101 Z1939 101) 110),Z2837⟩,⟨(R u65 Z447 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2096 121),(R (R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u15 Z785 15),(R u15 Z1570 15),(R u110 Z2379 110),Z3661⟩,⟨Z1001,Z1774,Z2613,Z4046⟩⟩,⟨⟨Z141,Z1217,(R u101 Z1995 101),Z2863⟩,⟨Z502,(R (R Z1444 u76 76) u124 124),Z2183,(R (R Z3260 u123 123) u128 128)⟩,⟨Z894,Z1614,(R u15 Z2400 15),Z3817⟩,⟨(R u21 Z1046 21),Z1809,Z2677,Z4071⟩⟩,⟨⟨(R Z272 u5 5),(R u57 Z1242 57),Z2028,(R u57 Z2925 57)⟩,⟨Z554,Z1529,Z2251,Z3412⟩,⟨Z927,(R Z1656 u128 128),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z3918 u12 12) u76 76)⟩,⟨(R u85 Z1108 85),Z1845,Z2767,Z4129⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1159 85),(R u37 Z1906 37),(R Z2804 u117 117)⟩,⟨Z402,Z1326,Z2056,(R u121 Z3132 121)⟩,⟨(R u15 Z730 15),Z1554,(R u110 Z2365 110),Z3560⟩,⟨Z970,Z1753,Z2579,Z3953⟩⟩,⟨⟨(R u1 Z104 1),Z1195,(R u37 Z1959 37),Z2841⟩,⟨Z465,Z1373,(R u121 Z2109 121),(R (R Z3206 u122 122) u128 128)⟩,⟨Z792,Z1575,Z2385,Z3670⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1784,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4053⟩⟩,⟨⟨(R Z162 u12 12),Z1221,(R u101 Z2000 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R Z506 u76 76),(R u21 Z1461 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3318⟩,⟨Z899,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2411,Z3854⟩,⟨(R u85 Z1062 85),(R Z1814 u97 97),Z2685,Z4105⟩⟩,⟨⟨Z288,(R Z1256 u17 17),Z2034,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z618,Z1537,(R (R Z2274 u76 76) u124 124),Z3471⟩,⟨(R Z932 u81 81),Z1723,Z2468,(R (R Z3925 u12 12) u76 76)⟩,⟨(R u85 Z1112 85),Z1854,Z2771,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4164,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1132 21),Z1868,Z2790⟩,⟨(R (R Z347 u69 69) u79 79),(R u121 Z1277 121),Z2045,(R u121 Z2943 121)⟩,⟨(R (R Z666 u69 69) u79 79),Z1542,(R (R Z2299 u46 46) u173 173),Z3500⟩,⟨Z944,Z1728,Z2488,(R (R Z3932 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1171 85),(R u101 Z1932 101),Z2814⟩,⟨(R u1 Z408 1),(R Z1339 u122 122),Z2064,(R u121 Z3150 121)⟩,⟨(R u15 Z741 15),Z1560,(R u110 Z2370 110),Z3639⟩,⟨Z982,(R Z1760 u97 97),(R Z2591 u122 122),Z4018⟩⟩,⟨⟨(R u65 Z125 65),Z1201,(R u37 Z1971 37),Z2852⟩,⟨Z478,(R Z1391 u123 123),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z818,Z1588,Z2390,Z3765⟩,⟨Z1036,Z1796,(R Z2641 u123 123),Z4058⟩⟩,⟨⟨Z179,Z1226,Z2019,(R Z2907 u128 128)⟩,⟨(R u15 Z524 15),(R u85 Z1478 85),Z2214,Z3327⟩,⟨(R Z908 u17 17),Z1640,Z2425,(R (R Z3895 u12 12) u76 76)⟩,⟨(R u21 Z1080 21),Z1822,(R Z2697 u124 124),Z4115⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1142 21),(R u37 Z1875 37),Z2794⟩,⟨Z372,Z1296,Z2049,(R u57 Z3106 57)⟩,⟨(R (R (R Z695 u30 30) u46 46) u142 142),Z1546,(R u101 Z2320 101),Z3517⟩,⟨Z956,(R Z1734 u33 33),(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R Z3939 u12 12) u76 76)⟩⟩,⟨⟨Z87,Z1188,(R u110 (R u101 Z1936 101) 110),(R Z2829 u53 53)⟩,⟨(R u65 Z440 65),Z1358,(R u57 Z2076 57),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z777,(R u15 Z1565 15),(R u110 Z2374 110),Z3645⟩,⟨Z989,Z1770,Z2606,Z4034⟩⟩,⟨⟨(R u65 Z129 65),Z1213,(R u101 Z1985 101),(R Z2858 u117 117)⟩,⟨Z491,Z1422,(R u110 Z2161 110),Z3257⟩,⟨(R (R Z825 u76 76) u79 79),(R Z1603 u79 79),(R u15 Z2395 15),Z3810⟩,⟨Z1040,Z1800,(R Z2646 u123 123),Z4068⟩⟩,⟨⟨(R Z189 u76 76),Z1231,Z2024,(R Z2911 u128 128)⟩,⟨(R u15 Z530 15),(R u85 Z1493 85),(R Z2221 u123 123),Z3359⟩,⟨Z923,Z1653,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3909⟩,⟨(R u85 Z1104 85),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2764,Z4124⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1156 85),(R u101 Z1895 101),Z2798⟩,⟨(R Z379 u136 136),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2053,(R u57 Z3118 57)⟩,⟨(R u15 Z727 15),Z1551,(R u110 Z2359 110),Z3525⟩,⟨Z967,Z1750,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3950⟩⟩,⟨⟨(R u1 Z92 1),Z1192,(R u110 (R u101 Z1940 101) 110),Z2838⟩,⟨(R u65 Z450 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2100 121),(R u110 Z3192 110)⟩,⟨(R u15 Z786 15),Z1571,(R u110 Z2380 110),Z3663⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1775,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4048⟩⟩,⟨⟨Z151,Z1218,(R u101 Z1996 101),Z2869⟩,⟨Z503,(R (R Z1445 u76 76) u124 124),Z2188,(R (R Z3262 u123 123) u128 128)⟩,⟨Z896,(R (R (R Z1627 u28 28) u30 30) u160 160),(R u15 Z2401 15),Z3820⟩,⟨(R u21 Z1050 21),Z1810,Z2679,Z4072⟩⟩,⟨⟨Z284,(R u57 Z1245 57),Z2029,(R u57 Z2926 57)⟩,⟨Z558,Z1530,Z2254,Z3415⟩,⟨Z928,(R Z1657 u128 128),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),(R (R Z3922 u12 12) u76 76)⟩,⟨(R u85 Z1109 85),Z1847,Z2768,Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1166 85),(R u37 Z1908 37),Z2806⟩,⟨Z403,Z1328,Z2057,(R u121 Z3137 121)⟩,⟨(R u15 Z731 15),(R u15 Z1556 15),(R u110 Z2366 110),Z3609⟩,⟨Z971,Z1754,Z2580,Z3954⟩⟩,⟨⟨(R u65 Z115 65),Z1196,(R u37 Z1960 37),Z2842⟩,⟨Z466,Z1375,(R Z2112 u97 97),Z3211⟩,⟨Z793,Z1580,(R u15 Z2386 15),Z3689⟩,⟨Z1020,Z1785,Z2626,Z4054⟩⟩,⟨⟨(R Z163 u12 12),Z1222,Z2009,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R Z507 u76 76),(R u21 Z1462 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3319⟩,⟨Z901,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2413,Z3866⟩,⟨(R u85 Z1066 85),(R Z1815 u97 97),Z2686,Z4110⟩⟩,⟨⟨(R Z298 u69 69),(R u121 Z1265 121),Z2035,(R u121 Z2939 121)⟩,⟨(R u15 Z621 15),Z1538,(R (R Z2275 u76 76) u124 124),Z3488⟩,⟨(R Z934 u81 81),Z1724,(R u110 Z2472 110),(R (R Z3928 u12 12) u76 76)⟩,⟨Z1128,Z1859,Z2773,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4167,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1133 21),Z1869,Z2791⟩,⟨(R (R Z352 u69 69) u79 79),(R u121 Z1280 121),Z2046,(R u121 Z2944 121)⟩,⟨(R (R Z668 u69 69) u79 79),Z1543,(R u110 (R u101 Z2304 101) 110),Z3501⟩,⟨Z945,Z1729,(R u57 Z2490 57),(R (R Z3933 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z69 65),Z1180,(R u110 (R u101 Z1933 101) 110),Z2815⟩,⟨(R u1 Z414 1),(R Z1340 u122 122),(R u57 Z2067 57),(R Z3155 u117 117)⟩,⟨(R u15 Z743 15),(R u15 Z1561 15),(R u110 Z2371 110),Z3641⟩,⟨(R Z983 u81 81),(R Z1761 u97 97),(R Z2592 u122 122),Z4019⟩⟩,⟨⟨(R u65 Z126 65),Z1202,(R u37 Z1972 37),(R Z2853 u117 117)⟩,⟨Z479,(R Z1392 u123 123),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z819,Z1592,(R u15 Z2391 15),Z3769⟩,⟨Z1037,Z1797,(R Z2642 u123 123),Z4061⟩⟩,⟨⟨Z180,Z1227,Z2020,Z2908⟩,⟨(R u15 Z525 15),(R u85 Z1482 85),(R Z2217 u123 123),Z3328⟩,⟨Z920,Z1644,(R Z2430 u79 79),Z3896⟩,⟨(R u21 Z1083 21),Z1825,(R Z2698 u124 124),Z4120⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1143 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2795⟩,⟨(R Z375 u136 136),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2050,(R u57 Z3111 57)⟩,⟨(R u110 Z710 110),Z1547,(R u101 Z2322 101),Z3519⟩,⟨(R Z957 u17 17),(R Z1735 u33 33),Z2541,Z3945⟩⟩,⟨⟨Z88,Z1189,(R u101 Z1937 101),(R Z2830 u53 53)⟩,⟨(R u65 Z441 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u57 Z2080 57),(R (R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u15 Z780 15),Z1566,(R u110 Z2375 110),Z3649⟩,⟨Z990,Z1771,Z2607,Z4035⟩⟩,⟨⟨(R u65 Z130 65),Z1215,(R u101 Z1987 101),Z2859⟩,⟨Z492,Z1425,(R Z2167 u122 122),(R (R Z3258 u123 123) u128 128)⟩,⟨(R (R Z826 u76 76) u79 79),(R Z1605 u79 79),(R u15 Z2398 15),Z3813⟩,⟨Z1041,Z1801,Z2674,Z4069⟩⟩,⟨⟨(R Z191 u76 76),Z1235,Z2025,(R u57 Z2923 57)⟩,⟨(R u15 Z531 15),Z1496,(R Z2222 u123 123),Z3375⟩,⟨Z924,(R Z1654 u128 128),(R (R (R Z2457 u44 44) u46 46) u176 176),Z3910⟩,⟨(R u85 Z1106 85),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2765,Z4125⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1157 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2802 u117 117)⟩,⟨Z400,Z1317,Z2054,(R u57 Z3124 57)⟩,⟨(R u15 Z728 15),Z1552,(R u110 Z2361 110),Z3545⟩,⟨Z968,Z1751,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3951⟩⟩,⟨⟨(R u1 Z102 1),Z1193,(R u101 Z1941 101),Z2839⟩,⟨Z455,(R (R Z1367 u59 59) u155 155),(R u121 Z2102 121),Z3193⟩,⟨(R u15 Z787 15),(R u15 Z1572 15),Z2382,Z3665⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1782,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4049⟩⟩,⟨⟨Z157,Z1219,(R u101 Z1997 101),Z2875⟩,⟨Z504,(R (R Z1446 u76 76) u124 124),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3263 u123 123)⟩,⟨Z897,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u15 Z2402 15),Z3824⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1811,Z2680,Z4077⟩⟩,⟨⟨Z285,(R u57 Z1248 57),Z2030,(R u57 Z2927 57)⟩,⟨(R (R Z559 u76 76) u79 79),Z1532,Z2260,Z3420⟩,⟨Z929,(R Z1658 u128 128),(R u110 Z2462 110),(R (R Z3923 u12 12) u76 76)⟩,⟨(R u85 Z1110 85),Z1849,Z2769,Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1167 85),(R u37 Z1911 37),Z2811⟩,⟨Z404,(R Z1336 u122 122),Z2058,(R u121 Z3138 121)⟩,⟨(R u15 Z734 15),Z1557,(R u110 Z2367 110),Z3613⟩,⟨Z972,Z1755,Z2583,Z3957⟩⟩,⟨⟨(R u65 Z116 65),Z1197,(R u37 Z1961 37),Z2849⟩,⟨Z469,Z1384,Z2117,Z3231⟩,⟨Z797,Z1583,Z2387,Z3694⟩,⟨Z1021,(R Z1787 u33 33),Z2627,Z4055⟩⟩,⟨⟨Z173,Z1223,Z2011,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R Z508 u76 76),(R u21 Z1467 21),Z2203,Z3321⟩,⟨Z903,Z1634,Z2414,Z3868⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z1817 u97 97),Z2689,Z4112⟩⟩,⟨⟨(R u15 Z308 15),(R u121 Z1268 121),Z2042,(R u121 Z2940 121)⟩,⟨(R u15 Z622 15),Z1539,Z2276,Z3491⟩,⟨Z936,Z1725,(R u110 Z2474 110),(R (R Z3929 u12 12) u76 76)⟩,⟨Z1129,Z1865,(R Z2776 u53 53),Z4152⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
