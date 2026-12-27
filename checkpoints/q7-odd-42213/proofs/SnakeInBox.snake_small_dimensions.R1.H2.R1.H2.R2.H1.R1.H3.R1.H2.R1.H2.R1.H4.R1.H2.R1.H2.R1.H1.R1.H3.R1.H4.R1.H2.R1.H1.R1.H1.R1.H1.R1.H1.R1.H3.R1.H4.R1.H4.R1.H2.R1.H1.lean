import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s2693017 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293533) (lf 57349) (lf 57349)) (lf 125906229436549) (lf 8707854109071898083468) (lf 8121098281)) (node (node (lf 92918464454789) (lf 131951059927056) (lf 92918464454789) (lf 92918464454789)) (lf 7449485359) (lf 12544200348022960848916) (lf 1153054011731607728)) (node (node (lf 83418980840616371454885892) (lf 13087604776) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1474728) (lf 53332555702301) (lf 141304224686305)) (node (node (lf 121508719730843) (lf 136354475212896) (lf 121508719730843) (lf 121508719730843)) (lf 125907840311429) (lf 123710025179345) (lf 3326251))) (node (node (node (lf 1089541) (lf 3309929) (lf 1089541) (lf 1089541)) (lf 783718705347707014) (lf 13893165199) (lf 68727060930605)) (node (node (lf 113810124972175) (lf 15771861020) (lf 113810124972175) (lf 113810124972175)) (lf 3288719377) (lf 1540282755446358038) (lf 1728691)) (node (node (lf 253975) (lf 125356405981236) (lf 253975) (lf 253975)) (lf 16845856923) (lf 123709890928845) (lf 3350935)) (node (node (lf 1288081172555055118) (lf 16644923512) (lf 1288081172555055118) (lf 1288081172555055118)) (lf 963883583311200390) (lf 9445746396616225063072) (lf 3522871))) (node (node (node (lf 11074183301) (lf 3539315) (lf 11074183301) (lf 11074183301)) (lf 10994736881380318609442) (lf 62128917192721) (lf 9298226494919463764140)) (node (node (lf 7674638256168252850316) (lf 15771877406) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 797232803100295312) (lf 136903762043093) (lf 1007675)) (node (node (lf 18790662152) (lf 15436636262) (lf 18790662152) (lf 18790662152)) (lf 139100906021021) (lf 53332690034775) (lf 3293461)) (node (lf 8191210140627843104918) (lf 745549) (lf 129757741613220) (lf 3408201))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (lf 7315234853) (lf 6107619411) (lf 62129856946225)) (node (node (lf 7748434236364146507923) (lf 15033720928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387141674136010772) (lf 16846151899) (lf 139105067180221)) (node (node (lf 981871590655615122) (lf 131955623329876) (lf 981871590655615122) (lf 981871590655615122)) (lf 565315) (lf 123710025162959) (lf 3440927)) (node (lf 1466531) (lf 6241787981) (lf 7584145509) (lf 3227987)))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (lf 1368103) (lf 7449747535) (lf 1925227)) (node (node (lf 86321394720901) (lf 10469269532) (lf 86321394720901) (lf 86321394720901)) (lf 11879702695) (lf 117112149942421) (lf 811059)) (node (node (lf 99516339626117) (lf 125355600674856) (lf 99516339626117) (lf 99516339626117)) (lf 1531963) (lf 68725718491165) (lf 141304157569248)) (node (node (lf 103914386137229) (lf 15772450916) (lf 103914386137229) (lf 103914386137229)) (lf 1026937276495052932) (lf 123709890961617) (lf 3244337))) (node (node (node (lf 1409392645) (lf 3342701) (lf 1409392645) (lf 1409392645)) (lf 26940786663433) (lf 8781650092566125265038) (lf 110016824881924623630434348)) (node (node (lf 1187857) (lf 10603487262) (lf 1187857) (lf 1187857)) (lf 7583703085) (lf 119311441748167) (lf 16577781975)) (node (node (lf 712727) (lf 131953475846196) (lf 712727) (lf 712727)) (lf 4094124061) (lf 123709890863261) (lf 3482023)) (node (node (lf 105014166282395) (lf 138554572243056) (lf 105014166282395) (lf 105014166282395)) (lf 581701) (lf 8634112179769926238370) (lf 3178813))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (lf 1925293) (lf 132505178595473) (lf 7584210991)) (node (node (lf 1543675923) (lf 11274616867) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 136354006221012) (lf 1135045110511911098)) (node (node (lf 10404369013426366930962) (lf 16107044931) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139100905906333) (lf 6510338135) (lf 3473689)) (node (lf 88521357631633) (lf 1695949) (lf 6912794663) (lf 3539273))) (node (node (node (lf 13356032135) (lf 3473791) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 14698586323) (lf 141303419363565)) (node (node (lf 5704425491) (lf 15436374118) (lf 5704425491) (lf 5704425491)) (lf 103915996995749) (lf 9224371956933029675162) (lf 1153060609606910172)) (node (node (lf 1286173) (lf 125358687682646) (lf 1286173) (lf 1286173)) (lf 1614019) (lf 122609976598687) (lf 3227941)) (node (lf 55528894341157) (lf 7315628109) (lf 8121098343) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 1335429) (lf 1335429)) (lf 3154436103) (lf 7449862223) (lf 1007723)) (node (node (lf 918828892453707908) (lf 10469531676) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226791) (lf 121510330671253) (lf 2023651)) (node (node (lf 810733704834072708) (lf 131952670539816) (lf 810733704834072708) (lf 810733704834072708)) (lf 12819341499) (lf 105181121517887267174711324) (lf 3195139)) (node (node (lf 8117288054694580748428) (lf 15435915366) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 6912925767) (lf 141302345474209) (lf 3391797))) (node (node (node (lf 78582687194285503361908741) (lf 3309935) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11879653543) (lf 62128917192783) (lf 139104396091597)) (node (node (lf 114908697059469) (lf 10603749406) (lf 114908697059469) (lf 114908697059469)) (lf 91882494582086001678942224) (lf 122609976533143) (lf 16712130777)) (node (node (lf 118208171532435) (lf 14228676692) (lf 118208171532435) (lf 118208171532435)) (lf 8389107765) (lf 139103053717661) (lf 3358983)) (node (lf 105014032031895) (lf 581641) (lf 6778560549) (lf 3375425))) (node (node (node (lf 1543626759) (lf 3187075) (lf 1543626759) (lf 1543626759)) (lf 1532067) (lf 132506252353681) (lf 110620845065368920025317422)) (node (node (lf 10134659219) (lf 548899) (lf 10134659219) (lf 10134659219)) (lf 12550840499) (lf 6376104027) (lf 1711436586065690716)) (node (node (lf 120407194837147) (lf 16912449603) (lf 120407194837147) (lf 120407194837147)) (lf 12819316910) (lf 6376087639) (lf 3244315)) (node (lf 88521290514576) (lf 1695939) (lf 127008828350631) (lf 3260747))) (node (node (node (lf 73735) (lf 92368640737296) (lf 73735) (lf 73735)) (lf 11611185293) (lf 14698569875) (lf 141303419363505)) (node (node (lf 3557007381) (lf 16107044899) (lf 3557007381) (lf 3557007381)) (lf 103915996881045) (lf 53332555816989) (lf 1153060608667254972)) (node (node (lf 10478164998020038606868) (lf 131955757547606) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1613893) (lf 53332690051153) (lf 3309863)) (node (lf 88255274378863047984037892) (lf 15906513101) (lf 8121016361) (lf 3539285)))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 1597575) (lf 1597575)) (lf 96218610196615) (lf 14966989007) (lf 2056427)) (node (node (lf 87420906365063) (lf 123155772080156) (lf 87420906365063) (lf 87420906365063)) (lf 16040452239) (lf 990909030104334484) (lf 2056403)) (node (node (lf 2080563219) (lf 13087703092) (lf 2080563219) (lf 2080563219)) (lf 12819325107) (lf 123709890977949) (lf 3260675)) (node (node (lf 8117414157133615890572) (lf 138553901154406) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 127008023109831) (lf 8302034753247350751392) (lf 3359031))) (node (node (node (lf 13221568645) (lf 3539313) (lf 13221568645) (lf 13221568645)) (lf 792726454291169416) (lf 53331750395921) (lf 139104127590573)) (node (node (lf 114910844559501) (lf 123155906297886) (lf 114910844559501) (lf 114910844559501)) (lf 97318390276241) (lf 9076770979996205891734) (lf 1024123)) (node (node (lf 1543675913) (lf 15033983072) (lf 1543675913) (lf 1543675913)) (lf 68723570810909) (lf 9298167940976811344028) (lf 3244303)) (node (lf 105014031999119) (lf 663561) (lf 129757741859012) (lf 3506497))) (node (node (node (lf 4765048839) (lf 3416479) (lf 4765048839) (lf 4765048839)) (lf 4094042157) (lf 1728595) (lf 131407143362735)) (node (node (lf 12013723795) (lf 14228414548) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 14832853203) (lf 1711436585126035516)) (node (node (lf 102815008776339) (lf 125358553464916) (lf 102815008776339) (lf 102815008776339)) (lf 2621500) (lf 6375989279) (lf 3440925)) (node (lf 417827) (lf 1925339) (lf 1071983720075411622) (lf 3440973))) (node (node (node (lf 2751602697) (lf 117657408552976) (lf 2751602697) (lf 2751602697)) (lf 8707709976289488437388) (lf 51132995510293) (lf 1153054011731837136)) (node (node (lf 5704687637) (lf 16912449571) (lf 5704687637) (lf 5704687637)) (lf 20804157462) (lf 53332555767885) (lf 25636487262)) (node (node (lf 86322065875085) (lf 126458870415456) (lf 86322065875085) (lf 86322065875085)) (lf 55531042086981) (lf 1585320401457348688) (lf 3195179)) (node (lf 99517145063557) (lf 13758931085) (lf 991333) (lf 3490135))))) (node (node (node (node (node (lf 548869) (lf 3342685) (lf 548869) (lf 548869)) (lf 6641602578041397330052) (lf 1695823) (lf 925737)) (node (node (lf 92368171745412) (lf 136349106503696) (lf 92368171745412) (lf 92368171745412)) (lf 3154436111) (lf 1531274456545656852) (lf 1153054011597390000)) (node (node (lf 99516339626131) (lf 116559507521576) (lf 99516339626131) (lf 99516339626131)) (lf 16644473000) (lf 68725987057693) (lf 141303956250849)) (node (node (lf 88521223348365) (lf 138553498501216) (lf 88521223348365) (lf 88521223348365)) (lf 125908377182341) (lf 141302345490649) (lf 3457327))) (node (node (node (lf 1409359877) (lf 3178861) (lf 1409359877) (lf 1409359877)) (lf 1035923583015338118) (lf 16040845519) (lf 68726792429645)) (node (node (lf 113811198713999) (lf 131951865233436) (lf 113811198713999) (lf 113811198713999)) (lf 7583703087) (lf 1540278906820018198) (lf 1126035161941164210)) (node (node (lf 5838725143) (lf 126455917625396) (lf 5838725143) (lf 5838725143)) (lf 9224227824150620029082) (lf 139103322218709) (lf 3416479)) (node (node (lf 1288081172555022350) (lf 16912449643) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 1035941177349128326) (lf 6913040483) (lf 3359035))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (lf 1433773) (lf 101553901350691461298487312) (lf 1957999)) (node (node (lf 7674638256168252850312) (lf 131951999451166) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1080961229026328744) (lf 136904298930391) (lf 16980599003)) (node (node (lf 18790645768) (lf 876611) (lf 18790645768) (lf 18790645768)) (lf 103915996946589) (lf 6510338139) (lf 3375385)) (node (lf 8191210140627843104910) (lf 647235) (lf 1892455) (lf 3424585))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (lf 7315365933) (lf 5839151123) (lf 7584210993)) (node (node (lf 1220629) (lf 15301640227) (lf 1220629) (lf 1220629)) (lf 12685058227) (lf 14967070875) (lf 141304224653533)) (node (node (lf 981886983952629915) (lf 136353669906516) (lf 981886983952629915) (lf 981886983952629915)) (lf 581699) (lf 123710025162911) (lf 3490079)) (node (lf 1859747) (lf 7315529805) (lf 8121016421) (lf 3277139)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375457) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3154452519) (lf 5436465167) (lf 893035)) (node (node (lf 112709673787525) (lf 10940022812) (lf 112709673787525) (lf 112709673787525)) (lf 12819243183) (lf 121510599237829) (lf 679987)) (node (node (lf 117108525670533) (lf 126455112319016) (lf 117108525670533) (lf 117108525670533)) (lf 4094124083) (lf 105180088500219139439820828) (lf 141303889133792)) (node (node (lf 121506572181645) (lf 131956697071716) (lf 121506572181645) (lf 121506572181645)) (lf 1630279) (lf 123709890961569) (lf 3309873))) (node (node (node (lf 2483200005) (lf 3211631) (lf 2483200005) (lf 2483200005)) (lf 3288670247) (lf 1712209) (lf 139104396091621)) (node (node (lf 26939175854089) (lf 10940039198) (lf 26939175854089) (lf 26939175854089)) (lf 3288670225) (lf 122610110881991) (lf 2039929)) (node (node (lf 5838659603) (lf 136351522422836) (lf 5838659603) (lf 5838659603)) (lf 8389107771) (lf 139103322218653) (lf 3490053)) (node (node (lf 122606352326811) (lf 138555109113976) (lf 122606352326811) (lf 122606352326811)) (lf 4765294601) (lf 1876069) (lf 3277117))) (node (node (node (lf 1543577607) (lf 3449251) (lf 1543577607) (lf 1543577607)) (lf 1433763) (lf 132506252353741) (lf 7449927759)) (node (node (lf 1812111379) (lf 11275624488) (lf 1812111379) (lf 1812111379)) (lf 3557187603) (lf 136354476007638) (lf 2072701)) (node (node (lf 10404369013426501148690) (lf 16107724912) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 851282596235411612) (lf 6510338127) (lf 3490073)) (node (lf 123705863954589) (lf 1679555) (lf 61029808136231) (lf 3162443))) (node (node (node (lf 7305658333200028598407) (lf 3506559) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686285) (lf 14295916691) (lf 132507192107217)) (node (node (lf 29139004465171) (lf 1925155) (lf 29139004465171) (lf 29139004465171)) (lf 12685058213) (lf 1810525) (lf 1153060609606910140)) (node (node (lf 51129237069845) (lf 126458199326806) (lf 51129237069845) (lf 51129237069845)) (lf 1630403) (lf 1008928926708973774) (lf 3309861)) (node (lf 55528894275589) (lf 100344827939109294114897932) (lf 925799) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (lf 6912598055) (lf 6375989263) (lf 1941739)) (node (node (lf 1171471) (lf 13087506460) (lf 1171471) (lf 1171471)) (lf 11745419407) (lf 990910679573217476) (lf 2023635)) (node (node (lf 954862087519248530) (lf 136350717116456) (lf 954862087519248530) (lf 954862087519248530)) (lf 12685107379) (lf 105181121531399715324264476) (lf 3219847)) (node (node (lf 8117414157133615939732) (lf 15772467302) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 5839052807) (lf 141302345441489) (lf 3424565))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (lf 11342766217) (lf 53331750412305) (lf 139104396091565)) (node (node (lf 114910844559503) (lf 13087522846) (lf 114910844559503) (lf 114910844559503)) (lf 97318524493969) (lf 9076798002144061571270) (lf 17249018073)) (node (node (lf 118208171532423) (lf 14362001475) (lf 118208171532423) (lf 118208171532423)) (lf 4094009373) (lf 139103053652125) (lf 3383707)) (node (lf 122606218076311) (lf 663621) (lf 13134568224772871192612) (lf 3408193))) (node (node (node (lf 2617368583) (lf 3219847) (lf 2617368583) (lf 2617368583)) (lf 1925307) (lf 1080987069898670284) (lf 132507192058063)) (node (node (lf 10403094675) (lf 1335363) (lf 10403094675) (lf 10403094675)) (lf 12148170899) (lf 6241869851) (lf 1711436586065690684)) (node (node (lf 102814874558611) (lf 16913031292) (lf 102814874558611) (lf 102814874558611)) (lf 12819316894) (lf 6376087583) (lf 3277083)) (node (lf 123156108132508) (lf 1794255) (lf 131407143297191) (lf 3293515))) (node (node (node (lf 1140924421) (lf 98965710602256) (lf 1140924421) (lf 1140924421)) (lf 15906218149) (lf 8043744303020015894674) (lf 141303419347153)) (node (node (lf 5704491029) (lf 16107462768) (lf 5704491029) (lf 5704491029)) (lf 846776247694688404) (lf 68725718605909) (lf 210014909087838)) (node (node (lf 88521223397525) (lf 136353804124246) (lf 88521223397525) (lf 88521223397525)) (lf 5704884293) (lf 1585320401457348688) (lf 3326247)) (node (lf 88255274414894044026257412) (lf 14027432077) (lf 843817) (lf 3359063)))) (node (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (lf 127005338443943) (lf 16040730831) (lf 1941613)) (node (node (lf 96216999387271) (lf 125354795368476) (lf 96216999387271) (lf 96216999387271)) (lf 8781505959783715618958) (lf 990910679573102740) (lf 2056371)) (node (node (lf 188435) (lf 116560312827956) (lf 188435) (lf 188435)) (lf 12819325083) (lf 139103053766869) (lf 3293443)) (node (node (lf 1302559) (lf 16107044971) (lf 1302559) (lf 1302559)) (lf 118211393151111) (lf 9445746397716005191840) (lf 3408183))) (node (node (node (lf 10000375941) (lf 3359091) (lf 10000375941) (lf 10000375941)) (lf 385069) (lf 7584096337) (lf 139104127393965)) (node (node (lf 6493974569610265067656) (lf 125354929586206) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030833321) (lf 9076798002144061472918) (lf 8389615707)) (node (node (lf 153933104447496) (lf 15301640259) (lf 153933104447496) (lf 153933104447496)) (lf 95509714816837451367415836) (lf 9298167940976811278492) (lf 3293455)) (node (lf 122606218043535) (lf 1477224662940811272) (lf 129757741858980) (lf 3522881))) (node (node (node (lf 79187223900077411688054791) (lf 3441021) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3288702989) (lf 5839167571) (lf 1080995317913600174)) (node (node (lf 14161207443) (lf 14362001443) (lf 14161207443) (lf 14161207443)) (lf 1387141674136125476) (lf 16846135515) (lf 141304224768237)) (node (node (lf 120407194820755) (lf 126458065109076) (lf 120407194820755) (lf 120407194820755)) (lf 2621488) (lf 105784551419033653416149022) (lf 3490077)) (node (lf 811043) (lf 1053962173398220994) (lf 1108012517094375590) (lf 3457359))) (node (node (node (lf 139273) (lf 123154966773776) (lf 139273) (lf 139273)) (lf 1433647) (lf 1531274456545771588) (lf 1153054011731837104)) (node (node (lf 29139004465157) (lf 16912769148) (lf 29139004465157) (lf 29139004465157)) (lf 170427658059798) (lf 68725987057749) (lf 210014909087838)) (node (node (lf 103914386186389) (lf 15033262176) (lf 103914386186389) (lf 103914386186389)) (lf 55531042021381) (lf 193520556818512) (lf 3244331)) (node (lf 125906229469349) (lf 15906611405) (lf 8120999977) (lf 3539287))))) (node (node (node (node (node (lf 155655) (lf 3211615) (lf 155655) (lf 155655)) (lf 8412526040113757855906) (lf 5436465223) (lf 991273)) (node (node (lf 1155085) (lf 138548129792016) (lf 1155085) (lf 1155085)) (lf 7449468967) (lf 119311307530437) (lf 1007699)) (node (node (lf 117108525670547) (lf 117659019165736) (lf 117108525670547) (lf 117108525670547)) (lf 2031796) (lf 68725718556749) (lf 141304157634800)) (node (node (lf 103914654638229) (lf 126459138850916) (lf 103914654638229) (lf 103914654638229)) (lf 954875284410613892) (lf 123710025179297) (lf 3178801))) (node (node (node (lf 2483101701) (lf 3244397) (lf 2483101701) (lf 2483101701)) (lf 1384489) (lf 14966972559) (lf 68726792429613)) (node (node (lf 927837190414786694) (lf 136349911810076) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288703017) (lf 1540282755446259734) (lf 16712130791)) (node (node (lf 188423) (lf 12080472116) (lf 188423) (lf 188423)) (lf 1548349) (lf 123709890928797) (lf 3449251)) (node (node (lf 88521357615255) (lf 16913358972) (lf 88521357615255) (lf 88521357615255)) (lf 1035945575395639430) (lf 106993846205060452603936802) (lf 3391803))) (node (node (node (lf 13221798021) (lf 3375481) (lf 13221798021) (lf 13221798021)) (lf 1417379) (lf 132506252353743) (lf 7584211047)) (node (node (lf 7674638256168252833928) (lf 136350046027806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 136904298930389) (lf 16980598971)) (node (node (lf 1269787) (lf 1925187) (lf 1269787) (lf 1269787)) (lf 139100905971885) (lf 53332690034719) (lf 3408153)) (node (lf 8191210140627843072142) (lf 745539) (lf 7449927751) (lf 3457353))) (node (node (node (lf 11208417415) (lf 3408255) (lf 11208417415) (lf 11208417415)) (lf 7315234829) (lf 102157552558725185994768402) (lf 62129856716849)) (node (node (lf 1946329107) (lf 15302156388) (lf 1946329107) (lf 1946329107)) (lf 12148170917) (lf 14698569883) (lf 141304224522429)) (node (node (lf 981886983818403986) (lf 138552693194836) (lf 981886983818403986) (lf 981886983818403986)) (lf 680003) (lf 123710025097375) (lf 3522847)) (node (lf 1351717) (lf 6241755205) (lf 843877) (lf 3342675)))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (lf 2751782919) (lf 6375989319) (lf 909419)) (node (node (lf 95118293082253) (lf 92369446043676) (lf 95118293082253) (lf 95118293082253)) (lf 11879702671) (lf 121510599237781) (lf 1666398938913718322)) (node (node (lf 117110136348821) (lf 11275165736) (lf 117110136348821) (lf 117110136348821)) (lf 8254890043) (lf 105181121531399715726983196) (lf 3162371)) (node (node (lf 121508719730829) (lf 136354743648356) (lf 121508719730829) (lf 121508719730829)) (lf 5839118407) (lf 141302345474257) (lf 3326257))) (node (node (node (lf 4630683653) (lf 3244399) (lf 4630683653) (lf 4630683653)) (lf 10920688686960707141640) (lf 6510223439) (lf 132507057823949)) (node (node (lf 44533509398537) (lf 92369580261406) (lf 44533509398537) (lf 44533509398537)) (lf 7583703081) (lf 119311441649815) (lf 3080313)) (node (node (lf 5838725143) (lf 138550545711156) (lf 5838725143) (lf 5838725143)) (lf 4094074925) (lf 139103053717709) (lf 3514795)) (node (lf 88521357582479) (lf 663623) (lf 7315693637) (lf 3309885))) (node (node (node (lf 2617319431) (lf 3506553) (lf 2617319431) (lf 2617319431)) (lf 1532079) (lf 123709085556881) (lf 7449927727)) (node (node (lf 1812127763) (lf 12080021539) (lf 1812127763) (lf 1812127763)) (lf 483379) (lf 136354476007636) (lf 68727732019293)) (node (node (lf 87421711769747) (lf 16643981379) (lf 87421711769747) (lf 87421711769747)) (lf 1135011022429913260) (lf 53332689936415) (lf 3522841)) (node (lf 123705863954577) (lf 1794253) (lf 13208364209366475784230) (lf 3195211))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 14698602707) (lf 132507192107185)) (node (node (lf 46732801122323) (lf 1335403) (lf 46732801122323) (lf 46732801122323)) (lf 12685058197) (lf 53332555817045) (lf 1153060609606779068)) (node (node (lf 51131384569877) (lf 14362173526) (lf 51131384569877) (lf 51131384569877)) (lf 1728707) (lf 1008928926708908190) (lf 3211559)) (node (lf 88253503491431971867082756) (lf 14027432133) (lf 7584145449) (lf 3473749)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (lf 6912532487) (lf 100949364644900102929432590) (lf 1958123)) (node (node (lf 9961593105863934074886) (lf 116558702215196) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16040452263) (lf 990910679573217428) (lf 2023603)) (node (node (lf 954862087049461892) (lf 138549740404776) (lf 954862087049461892) (lf 954862087049461892)) (lf 12685107355) (lf 123709890978005) (lf 3227907)) (node (node (lf 8117414157133615939724) (lf 131956831289446) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 6912794631) (lf 123709622460577) (lf 3506485))) (node (node (node (lf 10000343173) (lf 3457393) (lf 10000343173) (lf 10000343173)) (lf 11879653541) (lf 6510223437) (lf 132507057627309)) (node (node (lf 97316510998665) (lf 116558836432926) (lf 97316510998665) (lf 97316510998665)) (lf 132503030849705) (lf 8191327264458147414166) (lf 140754200477912)) (node (node (lf 86871553228934) (lf 14362894422) (lf 86871553228934) (lf 86871553228934)) (lf 8389107757) (lf 9298167940976811344076) (lf 3293453)) (node (lf 105014032031887) (lf 5436383241) (lf 130307497681061) (lf 3440961))) (node (node (node (lf 2617434119) (lf 3375485) (lf 2617434119) (lf 2617434119)) (lf 1053944579064430754) (lf 1008921229322190992) (lf 132507192058031)) (node (node (lf 12013707411) (lf 1597603) (lf 12013707411) (lf 12013707411)) (lf 12550824083) (lf 6376087579) (lf 1711436586065559612)) (node (node (lf 120407060603027) (lf 117661971955796) (lf 120407060603027) (lf 120407060603027)) (lf 12819218590) (lf 6376054863) (lf 3293467)) (node (lf 303139) (lf 1925327) (lf 1108016365720846534) (lf 3342667))) (node (node (node (lf 2751537157) (lf 9664225296) (lf 2751537157) (lf 2751537157)) (lf 15906349229) (lf 1744981) (lf 141303419347121)) (node (node (lf 3556941829) (lf 16643981347) (lf 3556941829) (lf 3556941829)) (lf 3422871575) (lf 51133398294557) (lf 25636585582)) (node (node (lf 103914654638235) (lf 138552827412566) (lf 103914654638235) (lf 103914654638235)) (lf 6778691653) (lf 1585320401457348688) (lf 3424553)) (node (lf 99517413531813) (lf 14832738501) (lf 8121098341) (lf 3408215)))) (node (node (node (node (lf 1597587) (lf 3424615) (lf 1597587) (lf 1597587)) (lf 127004935774343) (lf 14966972615) (lf 68727060930661)) (node (node (lf 113809185431687) (lf 126454307012636) (lf 113809185431687) (lf 113809185431687)) (lf 1450033) (lf 1761367) (lf 1859795)) (node (node (lf 5838659603) (lf 117659824472116) (lf 5838659603) (lf 5838659603)) (lf 16845889723) (lf 121510733455517) (lf 3318163)) (node (node (lf 1288046537603203086) (lf 16108052592) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 127007486173319) (lf 9445746397716005126304) (lf 3424567))) (node (node (node (lf 11074117765) (lf 3391859) (lf 11074117765) (lf 11074117765)) (lf 483373) (lf 6510223377) (lf 8855504637150434525356)) (node (node (lf 7674566190327676371080) (lf 126454441230366) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030833297) (lf 9076798001593970114710) (lf 8389615675)) (node (node (lf 18790662164) (lf 15302418532) (lf 18790662164) (lf 18790662164)) (lf 103916399665309) (lf 9298167940976408625308) (lf 3522833)) (node (lf 7010483411371519295630) (lf 647245) (lf 125909249589412) (lf 3547567))) (node (node (node (lf 10134560903) (lf 3506557) (lf 10134560903) (lf 10134560903)) (lf 7315267629) (lf 6107603027) (lf 1076488969238724782)) (node (node (lf 12013756563) (lf 14362632278) (lf 12013756563) (lf 12013756563)) (lf 1387141674136125460) (lf 14832853147) (lf 141304224768221)) (node (node (lf 120409073901723) (lf 14227955796) (lf 120409073901723) (lf 120409073901723)) (lf 21475328048) (lf 123710025195735) (lf 3522845)) (node (lf 1351843) (lf 1679437) (lf 1108016365720617126) (lf 3178833))) (node (node (node (lf 335881) (lf 125353990062096) (lf 335881) (lf 335881)) (lf 3288719399) (lf 1531274456545771540) (lf 1085498367919390896)) (node (node (lf 46732801187861) (lf 98967321215016) (lf 46732801187861) (lf 46732801187861)) (lf 20804059158) (lf 53332555767837) (lf 141304224751857)) (node (node (lf 103914386186381) (lf 15772418144) (lf 103914386186381) (lf 103914386186381)) (lf 125908377247941) (lf 193520556802128) (lf 3260715)) (node (lf 125905424130181) (lf 14832738445) (lf 827433) (lf 3178845))))) (node (node (node (node (node (lf 548871) (lf 3293535) (lf 548871) (lf 548871)) (lf 8412490009117514285188) (lf 6376005711) (lf 13282196226605658701864)) (node (node (lf 9887797121271134814221) (lf 86871887822876) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 11142328842871013425166) (lf 121510330785989) (lf 1007667)) (node (node (lf 117110136283283) (lf 123156577386536) (lf 117110136283283) (lf 117110136283283)) (lf 2031784) (lf 68725718556701) (lf 141304157634784)) (node (node (lf 121506840682637) (lf 15301697636) (lf 121506840682637) (lf 121506840682637)) (lf 1026932878448541828) (lf 123710025113761) (lf 3211569))) (node (node (node (lf 4630585349) (lf 3309933) (lf 4630585349) (lf 4630585349)) (lf 22542605918217) (lf 16040714383) (lf 110016382146554406048989228)) (node (node (lf 927837191354310790) (lf 138548935098396) (lf 927837191354310790) (lf 927837191354310790)) (lf 3288702993) (lf 12617996332616565440534) (lf 16712130775)) (node (node (lf 5838659591) (lf 15772057652) (lf 5838659591) (lf 5838659591)) (lf 4094124085) (lf 139103322218701) (lf 3457285)) (node (node (lf 88521357615247) (lf 136355548954736) (lf 88521357615247) (lf 88521357615247)) (lf 5436399685) (lf 15504023779) (lf 3440955))) (node (node (node (lf 7231862348606289805445) (lf 3408249) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532077) (lf 123709085573265) (lf 7584211023)) (node (node (lf 1204243) (lf 138549069316126) (lf 1204243) (lf 1204243)) (lf 434227) (lf 123159866687700) (lf 16846119099)) (node (node (lf 10404368998033204142098) (lf 1597547) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100905971869) (lf 53332690001999) (lf 3424537)) (node (lf 8191210140077751713934) (lf 12175328519692063703106) (lf 7449927719) (lf 3490121))) (node (node (node (lf 13355901063) (lf 3441023) (lf 13355901063) (lf 13355901063)) (lf 11879686309) (lf 14430150867) (lf 13577312605488510795824)) (node (node (lf 3556941843) (lf 15435874339) (lf 3556941843) (lf 3556941843)) (lf 12148170901) (lf 16846119067) (lf 139104127525053)) (node (node (lf 981886983952621714) (lf 123159664394326) (lf 981886983952621714) (lf 981886983952621714)) (lf 811075) (lf 122610245099679) (lf 3178789)) (node (lf 29140078370853) (lf 7315497029) (lf 6913040425) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (lf 6912548903) (lf 7449731143) (lf 876643)) (node (node (lf 112710479126669) (lf 98966515908636) (lf 112710479126669) (lf 112710479126669)) (lf 16040468655) (lf 119311307415701) (lf 2056439)) (node (node (lf 117110136283269) (lf 15771959336) (lf 117110136283269) (lf 117110136283269)) (lf 11585104750433446281242) (lf 105181121531399715726917660) (lf 3187075)) (node (node (lf 6936696433977169445004) (lf 138553766936676) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 6912860231) (lf 123709890896033) (lf 3375413))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (lf 11342766245) (lf 7583965263) (lf 132507057823917)) (node (node (lf 10035389073414974177288) (lf 98966650126366) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 7583703057) (lf 118211661586583) (lf 17249018103)) (node (node (lf 5838659591) (lf 14227767363) (lf 5838659591) (lf 5838659591)) (lf 4094074909) (lf 121510330736797) (lf 3547567)) (node (lf 122606352326799) (lf 5436399625) (lf 7315693605) (lf 3350935))) (node (node (node (lf 4764803079) (lf 3539321) (lf 4764803079) (lf 4764803079)) (lf 1925295) (lf 132505178579089) (lf 7449731119)) (node (node (lf 3422740499) (lf 12080930868) (lf 3422740499) (lf 3422740499)) (lf 417811) (lf 1794139) (lf 68726792364093)) (node (node (lf 102815008792731) (lf 16644595832) (lf 102815008792731) (lf 102815008792731)) (lf 1135011022429847708) (lf 6510338079) (lf 3162395)) (node (lf 123705863938193) (lf 1925325) (lf 131407143526567) (lf 3244363))) (node (node (node (lf 2751537159) (lf 85771570872336) (lf 2751537159) (lf 2751537159)) (lf 12684992677) (lf 14430134419) (lf 141303419363537)) (node (node (lf 1946329093) (lf 1925283) (lf 1946329093) (lf 1946329093)) (lf 12148056213) (lf 68725987057755) (lf 1139548160517701820)) (node (node (lf 10478020865789331144716) (lf 15772336214) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1859779) (lf 1843297) (lf 3227943)) (node (lf 88255274414894044227608610) (lf 14832771277) (lf 991335) (lf 3490133)))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 14027448519) (lf 1925347)) (node (node (lf 9961593105864873598982) (lf 117658213859356) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 16040583343) (lf 972894631594852500) (lf 2056419)) (node (node (lf 1237015) (lf 12080144436) (lf 1237015) (lf 1237015)) (lf 16845873339) (lf 139103322218715) (lf 3252619)) (node (node (lf 8117414155484147122316) (lf 136354877866086) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 98531217821735768159698950) (lf 9445746397716005191888) (lf 3522869))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (lf 11342749833) (lf 62128917192781) (lf 139104127590605)) (node (node (lf 114908697043081) (lf 117658348077086) (lf 114908697043081) (lf 114908697043081)) (lf 132503030849681) (lf 9076798002144061571222) (lf 2056315)) (node (node (lf 117657878806662) (lf 15033172035) (lf 117657878806662) (lf 117657878806662)) (lf 8389107741) (lf 8265136760400524181660) (lf 3211535)) (node (lf 122608365592731) (lf 565257) (lf 130307497435301) (lf 3473729))) (node (node (node (lf 4764917767) (lf 3391869) (lf 4764917767) (lf 4764917767)) (lf 3288703013) (lf 1080978823360118928) (lf 132507191861423)) (node (node (lf 10403111059) (lf 14227767331) (lf 10403111059) (lf 10403111059)) (lf 837768498751226002) (lf 14967087323) (lf 14020088513050138345532)) (node (node (lf 120409073885339) (lf 123159530176596) (lf 120409073885339) (lf 120409073885339)) (lf 21475328048) (lf 6376054815) (lf 3326235)) (node (lf 319523) (lf 1794243) (lf 1108016365720846502) (lf 3391821))) (node (node (node (lf 73733) (lf 116557896908816) (lf 73733) (lf 73733)) (lf 15906218125) (lf 46734814781461) (lf 132507057660081)) (node (node (lf 5704425477) (lf 16644333688) (lf 5704425477) (lf 5704425477)) (lf 20804157478) (lf 68725718605853) (lf 25636585566)) (node (node (lf 121506840682651) (lf 125359358771296) (lf 121506840682651) (lf 121506840682651)) (lf 5704818693) (lf 193520556818524) (lf 3162411)) (node (lf 125905692598437) (lf 15906480325) (lf 925797) (lf 3424599)))) (node (node (node (node (lf 873787397950718084) (lf 3539303) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338427527) (lf 16040714439) (lf 68727060930637)) (node (node (lf 96217938927759) (lf 10469859356) (lf 96217938927759) (lf 96217938927759)) (lf 3288719401) (lf 1540282755446358086) (lf 1859763)) (node (node (lf 2080563207) (lf 123157382692916) (lf 2080563207) (lf 2080563207)) (lf 12550824091) (lf 139103053766813) (lf 3326211)) (node (node (lf 1288081172555055126) (lf 16643981419) (lf 1288081172555055126) (lf 1288081172555055126)) (lf 127008023044231) (lf 9445746397715736690848) (lf 3506487))) (node (node (node (lf 13221601413) (lf 3506547) (lf 13221601413) (lf 13221601413)) (lf 483375) (lf 7583965201) (lf 9298240007368015970476)) (node (node (lf 7674638247921714299016) (lf 10604077086) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030800529) (lf 123709622509781) (lf 1007707)) (node (node (lf 153933104447496) (lf 15435874371) (lf 153933104447496) (lf 153933104447496)) (lf 139100906021045) (lf 1826911) (lf 3277077)) (node (lf 8191075032088930599054) (lf 630851) (lf 1062975421309026468) (lf 3342663))) (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (lf 4094009381) (lf 5704933395) (lf 1974385)) (node (node (lf 14161240211) (lf 15033172003) (lf 14161240211) (lf 14161240211)) (lf 1387137825643986964) (lf 14967070931) (lf 139105067180253)) (node (node (lf 837756402579759250) (lf 15772319828) (lf 837756402579759250) (lf 837756402579759250)) (lf 1597507) (lf 123710025195679) (lf 3359007)) (node (lf 1368227) (lf 5436448837) (lf 9076870067985174806694) (lf 3162451))) (node (node (node (lf 92918464454791) (lf 126453501706256) (lf 92918464454791) (lf 92918464454791)) (lf 3288719375) (lf 1531270608053633044) (lf 9445818464107209818288)) (node (node (lf 46732801122309) (lf 11274838056) (lf 46732801122309) (lf 46732801122309)) (lf 16711590057) (lf 68725987057741) (lf 141304224751841)) (node (node (lf 121506572230797) (lf 131956428636256) (lf 121506572230797) (lf 121506572230797)) (lf 117111747289221) (lf 141302345490653) (lf 3309867)) (node (lf 125906229502117) (lf 15906480269) (lf 991345) (lf 3277149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22924d6c391093d 0xc9419786ef0a62 0x26c6425880e935f 0x26d62bb89b38e8e) (w 0x12824dbc6b90ded 0x1a1423d49b988b6 0x1bda4dec6d11377 0x19c21449bf8d0a)) (q (w 0xa3c0b38565038a 0x206a4e0c24d0516 0x1fcc252481b90b2 0x5044e1c7430e66) (w 0x271e07c82dc938b 0x218c3f949c9858e 0x273643187989397 0x4f417c89cf8e86))) (q (q (w 0x274e07c89d1858e 0x215a4eac54f136d 0x276640689d790b2 0x65a4edc5770da2) (w 0x2a4eec3f907ea 0x175a4efc06f00ea 0x4f24f0c6950d3e 0x191437a49e38252)) (q (w 0x24404e80be93cb 0x10c1c349e787b6 0x1ba424984950c56 0x57a4f4c4690d86) (w 0x59a4f5c17301a6 0x27b60c88199062a 0x12844f7c9cb0e85 0x1bdc34382f893e3)))) (q (q (q (w 0x1cb4433879f13e7 0x27d63fb87f90e4a 0x27de2b2855f07b5 0x7a4fcc68b0941) (w 0x124c24a8043020a 0x27f634c849493f7 0x4b44ffc2c705f1 0x280e22d847c9403)) (q (w 0x12d425b86a90745 0x281e4318860940b 0x27d42504a0990aa 0x282e22d812d0aae) (w 0x12d625a86930975 0xcbc25dc0f105b9 0x1be2507c68b141b 0x2482508c73310c2))) (q (q (w 0x284e494892d0c56 0x25844b2862b12b1 0x285e34786e8942b 0x1ab443088631089) (w 0x1fcc43187e69433 0x1e4c42587589437 0x287642c87b28eb3 0x202a3e6c8530f99)) (q (w 0x28864308a1f90c6 0x286c23f4a238af6 0x1ccc41d868c944b 0x1ccc43086f69077) (w 0x212c3c94a278f62 0x28ae405857a9453 0x1fa2516c9cd0f1d 0x28c64068a2f90b2))))) (q (q (q (q (w 0x1ab2519c62b0b71 0x1fca51ac7251092 0x28de24f8a1f943e 0x1e3a508ca111015) (w 0x20544094a398e66 0x1e4251ec7b91477 0x1e4416f4a3f943a 0x1ae43794a418e46)) (q (w 0x291642587ea9487 0x1fbc396879505bd 0x29262b184b6948f 0x21aa525c6850de5) (w 0x20342be4a4d8e5a 0x203a527c7e90e46 0x288c37b4a51946a 0x295635c86f494a7))) (q (q (w 0x7d40fd898904a9 0x218c3d84a5783ba 0x296e42386ac94b3 0x297e3f48a5d8e46) (w 0xd6c530ca350f69 0x29962f1897694c7 0x218439987b106b5 0x29a64e687b094cf)) (q (w 0x1e42535c35b05ee 0xb1c16f8a5d94ba 0x29be14182f694db 0xb7a538c79905ed) (w 0x18ac3784a73858e 0x1d6e396875a94eb 0x1f4a53bca510af5 0x9041e3877f1012)))) (q (q (q (w 0x29ee083801e94f3 0x1e0612087210f01 0x211a53ec9bf08fd 0x125253fc79110b2) (w 0x26fc24f4a8188ce 0x2a161a386ec9507 0x15e62bc8a21136d 0x1252543c6450df1)) (q (w 0x14bc1ed4a898a62 0x21643c84a8b8a3a 0x23dc4a7801e951b 0x14cc31886f0929f) (w 0x1fbc40a8794951f 0x291e523847e9523 0x53400f4a93858e 0x296652c8860952b))) (q (q (w 0x120a533ca670df1 0x20543f74a4f949e 0x2a66548847e952f 0x1ed454dc84b1091) (w 0x11fc5178846953b 0x2a8622d8a9f8d5a 0x1bda2f0c5e112fd 0x18ac33c4aa38d7e)) (q (w 0x2a9e34386f6954b 0x165a554c6c309d1 0x147c1ed4aab8a4e 0x2abe345847e955b) (w 0x2a12558c77f0481 0x5440df4ab38a56 0x135c1fa83da956b 0x11c40aa84e8956f)))))) (q (q (q (q (q (w 0x2aee32186f89573 0x7a55ec9bf0941 0xbf2455c8ab1166 0xd62459c7330f32) (w 0x28a442d4abf94d2 0x2a2e54589fa9453 0x1b52560c84b10b5 0x43c53d4ac39452)) (q (w 0x2b163d9835894f7 0xb74563c7910e46 0x1c22565c2c71593 0xb72566c6410cfa) (w 0x1ae436a4acf947e 0x186c35c86d295a3 0x2b1e56382da95a7 0x2ade24b8ab70929))) (q (q (w 0x93c12684e10d91 0x2b5e320867c95ab 0x125c1c1837f1599 0xdac098801f021e) (w 0x273442a4acd88ce 0x1ccc43089d495b3 0x2b6417b4adb8f62 0x2b7e35c86d515bb)) (q (w 0x1a1c502853f0ded 0x218417e82f7022e 0xd6c3d887330f32 0x29c63998a7095c3) (w 0x1ec41ac4ae38f1e 0x2b9e55f82f695cb 0xd64574ca1d10ad 0x1dd442587b495d7)))) (q (q (q (w 0x15ae271856a95db 0x2bbe0e281bd083a 0x2bc635186dd0929 0x1e84253872f0ff5) (w 0x2b3e567835c95e7 0x127a57ac6c70d45 0x1a2c16e4af78a92 0x2bee16382dc95f3)) (q (w 0x2bf642d87250f26 0x20aa57fc2250601 0x2c0632883c70f9a 0xdac1d084671515) (w 0x2a0a581c06903be 0x1c9439688670ff2 0x152417b879d0f3e 0x2c1e42587f6960b))) (q (q (w 0x1bdc24f8b0990ce 0x2c14343868b1617 0x212c3e14b058a92 0x1e72586c80f0f87) (w 0x2c464338b0f9096 0x1c52589c6f705ee 0x2c3bd8b159086 0x16f4139863e962f)) (q (w 0xd1412a4b198b72 0x2c543e74b1b867e 0x1b2258ac3c70016 0xb4c35180e10642) (w 0x2c7e4ec86d4963b 0xe0c58c4b218afa 0x2c9616382da9647 0x1f02593c8570da5))))) (q (q (q (q (w 0x2c12594c7e910b2 0x13a2595c2090716 0x202a596c1510a3e 0x18dc2dd4a7194e2) (w 0xb5436286a2965f 0xe040fb801f04aa 0x2cc631b85b90b76 0x952599c2c705ed)) (q (w 0x2ab259ac3410692 0x10c2004aad8a66 0xf6c12a801f0c76 0x6540a8814f01a6) (w 0x2cde5568b350332 0xf6c00f86c31571 0x2ab459b808f0112 0x9e259cc1c9166f))) (q (q (w 0x34c12a801f0082 0x1bbc0cc81950d8a 0x114c1f883f30166 0x2940538b35166e) (w 0x29655681df0526 0x294a059ca210ded 0xc6c1a842798a9e 0x1c7a529c1c5037e)) (q (w 0x1a2c17b471f8e42 0x1acc502472188f6 0x2cee0ef8220966f 0x194437a4b3d80d2) (w 0x152c3ce872510ce 0x15ca59fcb1305ee 0x16e25a0c86b1476 0x1fe25a1c47b06e2)))) (q (q (q (w 0x2d1e3cf8b45902a 0x1bda5a4c2e50601 0x219c4db4b4b8d6e 0x127c3fbc7f70e4a) (w 0xa241104b4d88b6 0x2d4629f89b6969f 0x1a8a5a9c6b90da1 0x18ec12a4b558d86)) (q (w 0x1bb436186c507b6 0x2d5e5568b350de2 0x15ea5acc4c70d69 0x27642be4b5b8876) (w 0x1b525aec6d113b3 0x28f41ac4b5f90aa 0x15da5b1c57716c3 0x2bac36a4a37946e))) (q (q (w 0xb1c1988ac895d7 0x24845b3c0f916cb 0x1ccc3cc8b3296d3 0x2db621d857c96d7) (w 0x2dbe42b8723101a 0x186c30e85bb16d1 0x2da627d8b6f0da2 0x19ec20b863507b5)) (q (w 0x15da31ac36b0d02 0x9b433c4b1f963e 0x130435a4b6f8d02 0x2dce0e480c296e3) (w 0x19025bac2ad06b5 0x8825b7c67916de 0x1b4a5bbc2890462 0xcc45734b7995d2))))))) (q (q (q (q (q (q (w 0x24745bec2c716f7 0x8240ef822105fe 0x2e06301890496ff 0x24145c1c60312e1) (w 0x86c5c3c681170b 0xe8420b8b7f0512 0x2dfe2e9806906d6 0x12945c4cb4705f5)) (q (w 0x2e2e2a48129058e 0x2c9a5c6c6210da5 0x2cac5bf4b278e46 0x1f1e40a87c696ff) (w 0x246a5c7c6610da5 0x2e4610482ff16fa 0xcdc5c9c2c515cd 0x72427388950d46))) (q (q (w 0x115445a81c5038e 0x10ac1f8827907b6 0xa4414486810cf6 0x77c2b782210526) (w 0x9e635c895f0412 0x50c3a6c72f0e99 0x180c13c8960972b 0x174c03486a506d6)) (q (w 0x12b45c889030ba2 0xe645b884a90956 0x9e635286b516fe 0x24a25bfc1170281) (w 0x2e4630d861d0cf6 0xd6a5cbc37508f5 0x3cc4474b99853a 0x2034215857c9737)))) (q (q (q (w 0x215c49487230d02 0x1ae45b4c6d116d2 0xbfc11782311722 0x2e4627d85d10ba6) (w 0x8c42dd861b16d1 0x174c49086b9045e 0x2da65c884fb0ba2 0x120c5c8ca4510b5)) (q (w 0x16f430d83710da2 0x8245be4b9d8b76 0x1b54342847c973f 0x1c94396885b0fde) (w 0x2da23c9c7930f2a 0x2a3f7c2ff173e 0x11f25b4c7170e2a 0x216c34587250fd6))) (q (q (w 0x2e863c986d505ba 0x2ca62418b290775 0x186c30e85b912d1 0x26d64da81429747) (w 0x1ae45d2c3311741 0x3825d4c0f9174f 0x1a8c00f86c909ce 0x93417282ef0402)) (q (w 0x8841808bab849e 0x12b45d6c6cb03be 0x2e7435a84c70952 0x1a42b786a506d6) (w 0x1fbc27d84750ba2 0x24825cec6b904f2 0x2ec647e8baf8bfa 0x19ec34083f10c81))))) (q (q (q (q (w 0x2ed6301898a9767 0x17f44884bb79212 0x2ecc5dccbb70bee 0x884121824f0512) (w 0x174c03481df173a 0x2e7613c87ef0d96 0x2edc12182891765 0x2eee0ef89890442)) (q (w 0x244421d861d16b9 0x88412182891766 0x1b2c0ef890f0d72 0x13ec3658bbb0bfa) (w 0x186c5d685ba96bb 0x13ec42b86b90da2 0x18fc21586809767 0x16f41b883f70776))) (q (q (w 0x90c12782890b76 0xe2c1b58221175a 0x2eb6365806903be 0x1f045d6813905f9) (w 0x12b45d987230f36 0xdac35a84c70952 0x1744104856f0d4a 0x1fbc5ae8b9d08ea)) (q (w 0x4e603485d304f2 0x9e623d85ad0da1 0x131a2d6cba312e1 0x1a1c17d47ef8ade) (w 0x2e7603c814096bb 0x1c943cc87eb0e41 0x2e8e42a885b0e66 0x8045d6c3ed0709)))) (q (q (q (w 0x1b4430d85bb0cfa 0x2e8e23a83711746 0x2eac3cc811705f9 0xf6c42a846d0e66) (w 0x16f430d862d0da2 0x1ae43658ba30b72 0x11645024ba3849e 0x15dc23d81170a7e)) (q (w 0x1d1440687eb0282 0x215c42d87230e4a 0x8845d183009757 0x2e8e27d820903be) (w 0x16ec33e80451759 0x2ece2368af4975b 0x77c3528b4f1745 0x2d3e2b786cb0e12))) (q (q (w 0x2e925d1c3751241 0x1e044194ba581f2 0x2cfe59f83350656 0x1ae4464890d15ce) (w 0x261c59f86d49777 0x1f42fe8bab11c6 0x13ec35c836b1776 0x186c33e4b3f8cbe)) (q (w 0x2eae2be86d10856 0x1c8c392880d10b6 0x1fae27d87e90fd6 0x13ec23d868b167d) (w 0x4f259fc6b90fd6 0x1ccc25b8743022e 0xbdc58987990a7e 0x11de22c868b08ee)))))) (q (q (q (q (q (w 0x2eae40588551755 0x214c3884bbb89f6 0x1834328800b1056 0x1bd40ec81250a96) (w 0x2ef617b82fd0dee 0x2eec399879910c2 0x11dc23e80e901ee 0xa243f58b3f06c2)) (q (w 0xdac5a7822104f6 0x8240ef86a50b86 0x1ae42e885d300d2 0x1c2432f84fb0732) (w 0x4e4359856f0d96 0xdc42de8ba288ef 0xbdc345847b167f 0x1fac5dd87330f32))) (q (q (w 0x11dc17f822f0462 0x17442e98209174a 0x1b2c38484fb0d72 0x1b4223bc56f0272) (w 0x2e645dd43e787ce 0x2eb42dc4b4f8f62 0x2eb60718482974b 0x1dd62be89b10ee9)) (q (w 0xeea4d8c72f0f41 0x952586c57d161a 0x180c4944bbb8436 0x3e45394bbf91fa) (w 0x1e5e397879694e7 0x1b4258bcb170481 0x1dd41164bc18c36 0x180c44082ab087a)))) (q (q (q (w 0x10f4586477580fa 0x7941b885bc961b 0x1a1c3c982dc9787 0x2f165d488fc8f27) (w 0x11f25e3c77b0481 0x262a5e4c6d11722 0x2f363018bcb8bfa 0x228a3e7c7cf078d)) (q (w 0xcf412a4bcf8bee 0x2ba436c43438686 0x11ec34286d497a3 0x2f4e39187e910ae) (w 0x242241ac8371069 0x2ddc3404bd58bee 0x1a6c1794bd783be 0x2f6e1a38a8517b3))) (q (q (w 0x24525eec15109d1 0x1f44968bdf85fe 0x2f8609e814101f2 0x293a5f1c06d0285) (w 0x10ec5274be589fa 0x1e4442c874497cf 0xbac137820297d3 0x1141c283f50de2)) (q (w 0x8bc5a44beb8b72 0xfbc05f87749693 0x2fb6378867b09d6 0xf45f686311795) (w 0x180c0f28207006e 0x2fae31b8bea9797 0xa245e585f71221 0x1b8412a8bb70526))))) (q (q (q (q (w 0x8240ef863b0c62 0x2ee231dc6c50c32 0x8125e5c3ef0cf2 0x2f2c37882eb04de) (w 0x18641ed8beb0c76 0xdac5a486a30d86 0x12a4117847503be 0x17442e986a50d6a)) (q (w 0x2f3448842058732 0x2f2e55782de8c77 0xfb41fc8083017d 0x17f45db4beb808a) (w 0xaac4408beb0b72 0x2fb61b5860315c2 0x2fac2dc85f7176d 0x244457082af10e2))) (q (q (w 0x884149828917da 0x1a8c30c86c307b6 0x1a40ef86a506d6 0x2d2435983990ba2) (w 0x82410286fd045e 0x1142dc8bb8976f 0xdac5db846f003e 0x8bc2e8806903be)) (q (w 0x2ee25dbc2050dfa 0x1a8c23683db0c6e 0x2d245db86130db6 0x1744352836b045e) (w 0x81610286fd0732 0x29ca01bc0370105 0x2b8e49482c715c6 0x15f25a4c0f905bd)))) (q (q (q (w 0x4844e94bb794e2 0x13a42758bb697d7 0x1b1435182c5063e 0x18c4215825507b6) (w 0x19ec34086130c66 0x1ad425584a90462 0x77c1b58ae30dfa 0x1acc25b4ae38412)) (q (w 0x13ac29f86ed176f 0x1a8434d857d0af6 0xed429f8a7c97db 0x228a53ec6b3140a) (w 0x1bac340861316ae 0x1a845f6842b14fa 0x18d44514a7d8d36 0x1b0c3628b5704aa))) (q (q (w 0x1ad425486a30c32 0x1a1437a463586d6 0xac41ba828108fe 0x1c3c3b3878503e2) (w 0x252403d800b0e1a 0xa7453e86350dfa 0x219c0a1835b004a 0x1d0c3d887e71016)) (q (w 0x49408d87330e4a 0xcb43cc879d022e 0xbdc4e98325065e 0x8941b582c715ce) (w 0x8240ef80f903aa 0xe6410d8ae300d2 0x18d635285d30ba2 0x3cc3158ba3149d)))))))) (q (q (q (q (q (q (q (w 0x223c33d842b09fa 0x1bf45ab823117ae 0xdac31a89271252 0xe642e9806903be) (w 0x294a31ac2ff0436 0x20dc3e240a5814a 0x292571c74914fb 0x16f444d40a58392)) (q (w 0x15f41dd84fd06e2 0x1c94407843b0bee 0x1d2439487c50e8e 0x1f1607c8b9a8e53) (w 0x1ca63e287290285 0x9525cdc0dd05ad 0x18e427486a3063e 0x16ec1ed86e30db6))) (q (q (w 0x17dc4904b319662 0x2fc653582c717df 0x2cc25f9c9d317dd 0x45c5f985bb0c26) (w 0x7c2598c36b140a 0x1c3438787670bee 0x11fc0ea83610016 0x1ccc3c787e71692)) (q (w 0x46c09287990552 0xb1c4e98b3314d6 0x2944574bf581f2 0x11c5f981130242) (w 0x197c23a856f0b7a 0xdac03481df003e 0xe045f740a5924e 0x77c00f808b014a)))) (q (q (q (w 0x2fc2045c36b00d2 0x22c43982af165e 0x8245fa892707b6 0x1a40ef801f0042) (w 0x11bc23684af06d6 0x1a40ef8b3108b2 0x86c11283990ba2 0x29655382f68117)) (q (w 0x1ccc089c79910c2 0x2fc62bd880b1663 0x14fc1048bf38876 0x8cc17f86b30116) (w 0x22e31a86a5040a 0xcbc444889f162d 0xd9415182a9064e 0x2fd45358ae70236))) (q (q (w 0x223a5fac2c713a6 0x2fd259fcb3f17ca 0x2cfc394807100ee 0x2b9a394c43b0f8a) (w 0x249c37582c7064a 0x1ca45ab86130c32 0x86c31a808b05fe 0x77c1c5836b044a)) (q (w 0x8141cc85d10412 0x7140e488708117 0x274c5358117055e 0xb145354635858e) (w 0x5cc43882f3055e 0x5ce0e281c70392 0x21c40e480890331 0x2b8400f82af0212))))) (q (q (q (q (w 0x5cc25684af0262 0x22b431a88fd068e 0xdac3018bf10a9e 0x5ce1b58aad0876) (w 0xdc439187e90905 0x2f542be85bd101a 0x180c44684fd01e6 0x1ed41ad46358876)) (q (w 0x2fc429f81728e53 0x243c11082930522 0x8240ef86030c6a 0x10ec1cc85d100d2) (w 0x21c20b9c08b040a 0x15f231ac07d00f6 0x2cfe0a18ae19366 0xbf25f2c6390b75))) (q (q (w 0x1cbc40b4bf58242 0xbdc19287a117da 0x1b0c35182c515ce 0x50a397c63107b6) (w 0x1e8607c8b33139e 0x3cc4518aad17b5 0xddc5de4aad81c6 0x1a1c34582cf08fe)) (q (w 0x1e6443087e905ee 0x1d0c3a287330e46 0x25241808aad0286 0x1cba556c91100fa) (w 0x2f5c397c67b0856 0xdac25686b3155a 0x174c10486a50b86 0xa2413d824f0732)))) (q (q (q (w 0x5cc03481df0442 0x2ab62e882050116 0x3dc09284ed1629 0x50c0a0857701d2) (w 0x44c39987431016 0x2f5e5f88435085a 0xbf45f6c9cf0281 0x14fc502811717ef)) (q (w 0x23c4488807d17ae 0x1ad437e89491336 0x824352836b155a 0x22c0b9839900d2) (w 0x2cbc37e863a940b 0x11b425483db0d6a 0x5cc110824f140a 0x1a941b582050116))) (q (q (w 0xe642e8806903be 0x56c0698b1c8117 0x71c010801f08de 0x9ec1498291177a) (w 0xbdc167868703be 0x5ce10482fd022e 0x11fc102ca2f0e89 0x281607b80770286)) (q (w 0x5cc556c2ff0441 0x2ccc29f88c7125a 0x1e64430811317ea 0x77c35285c3163b) (w 0x2ef64a889a50412 0x1c36387870d0015 0xcec5f087a9024a 0xb344a888f901e6)))))) (q (q (q (q (q (w 0x2f7a3d4c2c7059e 0x2fe60a18be180fa 0x1ea6163892d0f52 0x2fee1d984790af9) (w 0xbfc48a807d0286 0x16f40f28b49125a 0x2ff61b88375131e 0x45c4638151038d)) (q (w 0x2f5c0a0853f0a9e 0xf6c03e82930522 0xbfc31689150442 0x11d410481df174a) (w 0x254447c89a51346 0x263c2fe8bde974b 0xdac07988a7174a 0x2cda5d2cbf900d2))) (q (q (w 0x45c22c89bf0a7e 0x24b407c89d308fe 0x1c944338bfd174a 0x8241b582f70f3a) (w 0xddc502479d80d2 0x9643ce868b0f52 0x202c1ad8359053a 0x1d0c3c787b10fce)) (q (w 0x1a41b58bbd0e66 0x26a41cc85d10ba6 0x1ad425681be8f3b 0x7240a881950162) (w 0x13ac27e88c7114e 0x11541ed853f0a9e 0x10ac1f88bf10afa 0xa74192867b0d02)))) (q (q (q (w 0x1ec4405835b06b2 0x2c64d2856f06d6 0x1e7405887331639 0x77c35285c306d6) (w 0x17442e980690412 0x26a44a889a50732 0x1e762fe898e8163 0xcb419382a3162d)) (q (w 0x29ac03880770236 0xb1c3d089d315ce 0x245417f892d0f43 0x23e44d182090c06) (w 0x11dc04580b112a2 0x2c627e847c8117 0x1fcc39987430281 0xe2c5f081290946))) (q (q (w 0x11de045897508b6 0x4a44f189ef0945 0x3e41c587a988b6 0x22c4ba8477125a) (w 0x281622d8af688ef 0x128a58ec4fd0aed 0x2cde09482c71712 0x4f25c4c5491699)) (q (w 0x2e225d2c47d040a 0x7645a44b898716 0x27345a74bbd83aa 0x2d3e2b7870905ee) (w 0x2e245b382ff1239 0x2dd25ebc08b08ee 0x1fac39189710f66 0x1a1c345847d0fd2))))) (q (q (q (q (w 0x1ae45a747eb89f6 0x88448282890fd6 0x1a410481df17ae 0x11dc09c8b890ba6) (w 0xcdc1ac47eb8116 0x2ab60ef8aac969f 0x1c8c5bac85715a1 0xd645efc7b317af)) (q (w 0x11741b8847a97c3 0xf8c33e83c70b5a 0x10ac4b689330c36 0x16b45ae86d08b5b) (w 0x16c2bb857d0826 0x1c943988799101e 0x5043a187470e66 0x1f4c4ef800b024a))) (q (q (w 0x1dfc38b871d0e2a 0xcd419582410ef6 0x13ec3f4885716ea 0x16e4b688db1266) (w 0x2c209c1250281 0x1dec38b871513be 0xd6419a832b0482 0x16c39187450f66)) (q (w 0x9ec144821b120a 0x1fac07480f7155a 0x236c4b68b67123a 0x8241c58b891266) (w 0x22c2e885d300d2 0xed42bd405b88ee 0x1f9c405814308fe 0x2bdc3f987330e86)))) (q (q (q (w 0x3e41c5845b0a92 0x16b60a883da88ef 0x1ed438ac84b0e8d 0x1c761ad813d0e2f) (w 0x236c4b687a112e1 0x1bf410484771266 0x1cc6582891c88ef 0x2dfa3bdc2090716)) (q (w 0x1e7c17e477f80da 0x28da396c7f90e5a 0xed42be47a18a92 0x2e023f5c1430906) (w 0x1dec595897105fe 0x22c02d86fd08ee 0x11de0ef8b7680b7 0x2d623bdca1d0fd1))) (q (q (w 0x1a9423a808b00b6 0xdac1d0405b8ade 0x105c1cc8b868117 0x258439786808fd3) (w 0x12b425489030c06 0xdac3f4808b16e2 0x17442e980690412 0x2cac35286b500b6)) (q (w 0x1cbe12782890436 0x3d43f9c0770285 0x1a0420b83a08ff3 0xcbc44a49df86d6) (w 0x28761638b5715ce 0x257c263891b0732 0x8240ef856f06d6 0xbfc02d86b50e5e))))))) (q (q (q (q (q (q (w 0x2dcc45b4a378d4a 0xcbc2a78879112e 0x29ac5738bf1055e 0x108420b82c70876) (w 0x28dc260808b123a 0x1ad459580690412 0x1a94119823105fe 0x277e4ef8970946f)) (q (w 0x2dc44af8a1d1235 0x8c451b89df0732 0x8240ef836b05fe 0x1a9402d85d300d2) (w 0x1cbc1108b2b0e5e 0x114a397c06903be 0x22d42888b3907ba 0x14fc2a1854f0ffa))) (q (q (w 0x1ddc5f8857d0e1e 0x90443b843b1016 0xabc1518733112a 0x1e64196832f064e) (w 0xbdc5738a6b0732 0x2c14163821b12aa 0x15bc1c5836b0602 0x1b2c034820903be)) (q (w 0x25844af895d11ae 0x16c48d872f0dfa 0x277e30189028e1f 0x1bf44b0870f05fe) (w 0x30a387c05b0e5e 0x1d0c0e48a530efe 0xabc399889710f2 0x86c3cc832f053a)))) (q (q (q (w 0x2e045998ae714d6 0x22dc2108417058e 0xdac1d0891d12e2 0x152429f80690412) (w 0x13ac24a477f8a9e 0xf6a51bc0e3143b 0x146c556c2d704a6 0x2bc424a83f501b2)) (q (w 0x2ab43514af1892e 0x124c36e852d0a36 0x2bc4068801f0086 0xe642608467096e) (w 0x1a40ef86a506d6 0x14fc37e877f0ba2 0x2ab6332857a8eff 0x24a2578cbf31145))) (q (q (w 0x1ec41ac832f0876 0x2bc40898bf10e66 0x2bc610486fd0efe 0x119c59ccbf312e1) (w 0xdac578853113f6 0x1bf4034820903be 0x8241c58b050efe 0x2ce24fdc72f0e1e)) (q (w 0x27ec260838b160a 0x1cbc37e82090efe 0x146c1ed477f8e1e 0x119c24b849507ea) (w 0x27ee1b583a10982 0x1e842bb868b14e1 0x8945c2854909d6 0xe0c5e64a718716))))) (q (q (q (q (w 0x125424d846b003e 0x77c0348a7b14e2 0xe64359820906d6 0x1a453d86fd13f6) (w 0x1c3c3bf836b03be 0x180c4ce4a718e5e 0x29c639786fd14e2 0xe645c2854917e1)) (q (w 0x243c48889fb0876 0x77c0348a7b0412 0x1dfc53882ff06d6 0x1c3e39786fd0e1e) (w 0x1cbe1c58b051209 0xf6c26d8b930d45 0x125c44683f5066e 0xe642338a8b092a))) (q (q (w 0x1a410481df06d6 0x1acc397890f0ba2 0x82435289150272 0xdac0ef806914f6) (w 0x1b2209cc70f05fe 0xdac1d083d30e1e 0xe0c2de472f80d2 0x19f45958b848eff)) (q (w 0x11ac00f877f0c82 0xb8c175872f0d46 0x77c2e885d30d4a 0x934121870f05fe) (w 0xe8420b83c90512 0x1cbe034824f06d6 0xd3a538c68b0945 0xe6426084671516)))) (q (q (q (w 0x1a40ef836b0e5e 0x93c12682430e1e 0x15f42158acc8e5f 0x1c94169880f026a) (w 0x50426d87470d46 0x13ac1fa811707b6 0x125424b84b700fa 0x2dc42608467156e)) (q (w 0x174c2b786a50732 0x1a453d870f0ba2 0x90c09c836b03be 0x1fa2392c24f0512) (w 0xe842e986b31656 0x7a3a3c06906d6 0x1a8423582f3008a 0x1d1c53d84950936))) (q (q (w 0xbfc1b581df00d2 0x1fa6392872f0512 0x2ade384820115ad 0x7c384877f15ad) (w 0x2fa566c2e505a6 0x19f43ba80c3030e 0x81c23584970b6e 0x79401b8ab7003e)) (q (w 0x1d1c35a8acd05e6 0x1a943f484eb0a76 0x29ec2e885d30412 0x15bc38782ff03be) (w 0xa2414982430272 0x105c1e983c90e5e 0x93c1b587250742 0x1c5c0a0413980d2)))))) (q (q (q (q (q (w 0x2bb4116418786ba 0x1c9603e8140845b 0x77c17f81390441 0x15242bb413980d2) (w 0xcdc2818be08e5f 0x16c09c89650e8f 0x152c32847758e1e 0x1ccc43081130dea)) (q (w 0x1de4389882b1756 0x2f8419a832b0482 0x170c30189610d72 0x257446b85d30412) (w 0x1c4e387805b12ca 0x2fd429f81731169 0x8243cc88610226 0x16b2089c95f125e))) (q (q (w 0x7240cc8193011e 0xc9415588b510ee 0xd641ad812101c6 0x1d0c3d881410286) (w 0xe6403e81130e66 0xe2c32f8b0512aa 0x174410486a50b86 0xa2438984eb0e1e)) (q (w 0x240c0ef822104f6 0x257c3ba889505fe 0x4e402d836b00d2 0x5ce30189608227) (w 0x4e417f89030226 0x215c368411380b6 0x3d40a141398e46 0x1c4e2fe89588ba3)))) (q (q (q (w 0x25940898b9f1235 0xbea02dc05b0e1e 0x2562399c7330f32 0x180c45147758bee) (w 0xcbc54588a68f33 0xb1c5be8ae7134a 0x1a410481df06d6 0x1c3c1cc84670982)) (q (w 0x2e2c4ba47e980b6 0x2a2e034808a94f7 0x29ea55bc14d0325 0x82438787e916fa) (w 0x1a1c36a47e98716 0x1c8c3c8885705ba 0x1d3e428874e8e47 0x1e4654584c11605))) (q (q (w 0x6640c980891529 0x15ea42bc48f0916 0x152450fc4a5143e 0x2a2e1c1849a94f7) (w 0x126254ac5fd1135 0x17f44b44acd81c6 0x2bb62a4890495af 0x2bc627784610f41)) (q (w 0xe2c10487e90e61 0xe82398c3990226 0x205a1d0c36b16e2 0xcdc5f04b03972a) (w 0x223c3a3892c960b 0x1c3c3f489270f22 0x16e02d87310226 0x1b5a089c80b0e5d))))) (q (q (q (q (w 0x28f42be46d78d72 0x25c42fb89688e1f 0x1cc637e86808e5f 0x6fa3a3c1510325) (w 0x17dc4b0479181a6 0x28f62fb89708fd3 0x1a8a595c467096d 0x15f259cc321063e)) (q (w 0x204e40a843d1026 0x1f361e387cd1009 0xd721a6c3150699 0x2d1c25148058556) (w 0xd6c53482fc96af 0x70421085ac96bb 0x10861b589f7038a 0x16f42d6c3f70b75))) (q (q (w 0x2dce07987a893ef 0x2e825bac467092d 0x1b525bbc3390a0e 0x2dfe5018b7d9722) (w 0x2e160908bed17e9 0x24725c3c399098d 0x155c2524b898966 0x141c5014b8b8722)) (q (w 0x2df423e4b9381e6 0x30a5bec6b90a0e 0x19143794b9f813e 0x1d2c52689b69757) (w 0x1a942d385da949b 0x2fce2b084b297db 0x2fe6236855d0965 0x29e25fec41f0cb5)))) (q (q (q (w 0x128a5ffc64b0c9a 0x116c1c88a031436 0x30062ab89b69437 0x11fa430ca3910c1) (w 0x167a51cc45b1746 0x15842cf4c03888a 0x14a42d04c05888a 0x157428c859a980f)) (q (w 0x302e30e86d29813 0x2122606ca910901 0x2b0636a88499582 0xc8a607c9cb1089) (w 0x2c244dc4c11829e 0x2cae25f8b2a9613 0x64a609c6430ba9 0x1941104c15829e))) (q (q (w 0x18ac37542218522 0x30661c88970982f 0x4b42ab8b091801 0x306e03085da9613) (w 0x2a60ec3f10b41 0x1aa42ed471f8e3e 0x2c244624c1f8b4e 0x21ac5a284a69843)) (q (w 0xab415588809847 0x1eee3de87ba984b 0x662613c4510189 0x1adc3774c29807a) (w 0x30b605084289857 0x2df6079845b16f9 0x125240ec84b1039 0x17b44cb484b8a46))))))))) (q (q (q (q (q (q (q (q (w 0x30c62d385d4985f 0x22723b2c7bd0ec9 0xd6a619c999066e 0x1a5c2df4c358f76) (w 0x9c41034c378dd2 0x77c110403d807a 0xf60ee803c8443 0x1b22138c1e105ad)) (q (w 0x185432e42d78c32 0xe8e1b583a28cbb 0x11ca2d4c36f0b51 0xda41c2447386da) (w 0xe1e1b48386870b 0x88a1c4c3690711 0xdac1d2422383be 0x196e30a865a874b))) (q (q (w 0x18fa31ec6130c79 0x184c320463f8c26 0x81e0ee82068c83 0x2dc2101c1dd0405) (w 0xc7c5cd46c98d4e 0x2e6e30a8bfc96e3 0x189a314c60b0c51 0x75c10b46278c16)) (q (w 0x11961b28464842f 0x7b21cbc363072d 0x183432841ed83aa 0x169630785a48ca3) (w 0x7ca0f8c1d503e1 0x7540f741f383aa 0x2e2e0918b8a83df 0x10825bbc0fd16ed)))) (q (q (q (w 0xf5c4f444218396 0x2ff63068bfe93d3 0x215a146c28d1381 0x644f3485786d2) (w 0x1c6e38d800a9383 0x2a388c7110015 0x1cac018400b8e32 0xc639380308e33)) (q (w 0x902393c7770481 0x1df4120472b8ef2 0xa1e3c182868483 0xc3a3bbc7a3061d) (w 0x1e9c18747798f4a 0x1df63e583c6861f 0xf1a3c1c7d1078d 0x1f541e347a38fa6))) (q (q (w 0x1e963eb83ea878f 0x10521f5c7d907d5 0x1f8423244158fb6 0x1f2e3f184648f4f) (w 0x11923e8c7e508c9 0x20642d244658fbe 0x1f4e41e868c8b4b 0x1a323eac8410d19)) (q (w 0x218c3af468d907e 0x1dde43187768ebf 0x1e923bcc8590ef1 0x21643e947a590b2) (w 0xc641b80308fa7 0x1052143c837050d 0x20543a54415906e 0x1d8e40a87628e97))))) (q (q (q (q (w 0x1d7238cc8150e31 0x1ef439e475d8f7a 0x1c9e42887268e7b 0x11923bec8510ef9) (w 0x214c388446590a2 0x1cae429872a8e23 0x1dba3b4c8430ed1 0x210c3d3476f9086)) (q (w 0x2e417800a8f4f 0x1e0a120c82f0481 0x202439a4783905e 0x1cee404873a8e6b) (w 0x1d523a0c8090e81 0x202440047559012 0x1f5e40488068f7b 0x1e8a38dc8090e35))) (q (q (w 0x1ebc3ab47a39012 0x1dce3d787728eaf 0x7a3c6c7af0f19 0xdb400f43d187a2) (w 0xda61b4801e86db 0x7a3d7c947003d 0xdac00f435f86be 0xdbe1b7801e86d7)) (q (w 0x7a1e5c3cb003d 0x240400f43d787ae 0x1f6e49e801e8fb3 0x7a3efc931003d) (w 0x252c00f47e192a6 0x1f9649a801e8fc7 0x7a400c941003d 0x246400f48079272)))) (q (q (q (w 0x7e449801e9013 0xf6a00ec01d07b5 0x4c1ed481591aa 0x6600c83da8027) (w 0x16a21edc8ef1029 0x7845b845a983c6 0x1ebe47687ae902b 0xdba1afc8d306bd)) (q (w 0x76c2d2436f83c6 0x1f6646587d88b4b 0x1f7a3edc8e50fb5 0x23ec3f047df91b2) (w 0x1f8e47987e28fc3 0x20023f2c8dd0fc9 0x2384403480191d2 0x20264678808900f))) (q (q (w 0x27a200fc88b003d 0x541464819879a 0x20be0e48856851b 0x229a41bc00d1381) (w 0x2c5a41ec32f0662 0x253a41fc2cb0592 0x26840098019003a 0x210e4d882f89083)) (q (w 0xaec1a5485190da 0x1bc437486830d8a 0x9d437648538c56 0x29fc16e48578c7a) (w 0x1ab454e835890b3 0x224e1c8892290c7 0x235649486451245 0x2562476c5f91175)))))) (q (q (q (q (q (w 0x17d44ca48ef8bf2 0xcdc44749018bc6 0x215c37449198662 0x24c6222859690af) (w 0x263a49ac5f91241 0x27d44dc49398bf2 0x250619b8862927b 0x1bd24a3c4eb0aed)) (q (w 0xb1417c494b8c86 0x117c22e8b1492a7 0x279e07984829383 0x27a627e80f3149d) (w 0x50c53fc2050905 0x13f458ac0f3153b 0x2dc6139863c962f 0xb725ffc53f0979))) (q (q (w 0x30e65468a2f155e 0x2da23c9c7931741 0x10ac0604ba18236 0x2a8e2a18aa29877) (w 0x30f62188437078d 0x1be2066c0cd028d 0x8a417e41478cca 0x31060778142987f)) (q (w 0x2cb22a2c5450aed 0x2cb6361856708da 0x11bc621c13101c1 0x40c0a682d3188b) (w 0x254e4a982f2988f 0x3dc07481250e3d 0x4f2624c1430282 0x1c7a625c11b01d2)))) (q (q (q (w 0x312c624807500de 0x312e2a583c69893 0x2a8c626ca210aed 0xbe2627c4ed0a86) (w 0x314e08d8c51859e 0x315651780e308fd 0x13b462bc5430aed 0x1516276854498b3)) (q (w 0x316e07481190279 0x28bc50389bf08f9 0x31762bb880d1016 0x11f462fc68b05f1) (w 0x1d143a18a2f139a 0x1bb2630c121027a 0x9043d54c638d8a 0x2c39f47ab8676))) (q (q (w 0x315e2788c5698cb 0x1be2633c3f90121 0x43c1af4c698a9e 0x43424a4c6b820e) (w 0x1252637c53118db 0x159c4204c71821e 0x31d625b8c738ad2 0x31263bc0e50e35)) (q (w 0x1a1c17b4c798112 0x10de21b857c98f7 0x5025d0c1251741 0x48417c4c3f987e) (w 0x31fe503874298fb 0x1d940cf4c818dee 0x27ce50389f29907 0x321640b880b1362))))) (q (q (q (q (w 0x268a643c4fb0af9 0x322630586110da6 0x1252645c6b91815 0xfc1c34c8d81c6) (w 0x4340cc849907f2 0x324630886d0991f 0x1b52649c2cd0fa5 0x275c5a94c958d7a)) (q (w 0x4c4099894e992f 0x326e14086f49933 0x32761b2836108f5 0x50a64fc2810df1) (w 0x31ec64d4ca181c6 0x1c9c3c24c7b84fa 0x1f763be87dc9947 0x2c6a314c25d0c51))) (q (q (w 0x32960ef8615052a 0xf1a653c6510de9 0x9f417e478d8f1a 0x32463058c909953) (w 0x3252655c2590db1 0x31940804c958656 0x1d407b814298cb 0x120c1bc89c0995b)) (q (w 0x213a657cc9d08fa 0x2da43c44cb18e9a 0x32ce0a481a08f13 0x144265ac42d0f9d) (w 0x2da43ff80e901ca 0x1bb265bc7cf0f06 0x20a265cc2f30d36 0x18a630586290f02)))) (q (q (q (w 0x1262414c6c10ded 0xc941ac4cbb88ce 0x15ec20486f2997b 0x3246324cbf8a96) (w 0x102e205857a9983 0x50a661c04506d1 0xcac1ac4cc580fa 0x32ce13f8cb2998f)) (q (w 0x1f6a209c06f0825 0x3326009801d0032 0x32aa665c6270da1 0x1d2c09e4cab84ba) (w 0x333e3e3884c999b 0x3346233810d0931 0x1bda661c1dd1985 0x1b0437a4cd38a96))) (q (q (w 0x125c1fa853a99ab 0x28422480c099af 0x194c1cc842899b3 0x336e2b480a10892) (w 0x26f266ec1330fb5 0x189a66fc3df07c6 0x1942670c7a3104e 0x4c3ed4ce39066)) (q (w 0x339e30d868299cb 0x1b442be83e314f1 0x1ae427d8335197e 0x26cc0a04ce998b2) (w 0xa7c1528ab099d7 0x4c00c87e499db 0x1752677c96f003a 0x331a678c4bd0d3a))))))) (q (q (q (q (q (q (w 0x2b42574cc9515d2 0x4840664cf3864a 0x1ed43bb87150282 0x1af416683590f62) (w 0xcdc4524cf58656 0x33e62fe898c99ef 0x1eec1ac4cfb8c0a 0x33fe513835899fb)) (q (w 0x29e2680c86d0ded 0x117423d4d039052 0x1c543da83589a0b 0x1c5e38b81429a0f) (w 0x252684c6c50ddd 0x27344f94d0b8e6e 0x34361ad87b113e7 0x1bec39d88310ca1))) (q (q (w 0x83c1058687012a 0x68c5fa82f900a6 0x1d0c3af89cd140e 0x2fa029c1210282) (w 0x9520d6c0c5035a 0x1b142ed85d5052a 0x1bc437686330d2e 0x2fd458889d48df7)) (q (w 0x343e54788408e77 0x125424b83f5070d 0x344e00781071a23 0x9e268ac6c50dd5) (w 0x26da13cca2f13ae 0x273c6294c4d989a 0x1f3c1e38b691892 0x345e32a85dc9893)))) (q (q (q (w 0x1baa68cc71706b5 0x346e12a8b1b0c66 0x330a68ec6b9163d 0x4c1c34d1f8032) (w 0x125424b83f51a43 0xbf4115835a9a47 0x1c543da8743139a 0x130425b81170282)) (q (w 0x2baa692c4670d4e 0xd62575c503066e 0x150c3d14b7996f2 0x150c3e74d278a96) (w 0x34943894d298a96 0x2a72692c07d19f6 0x102c0d14d2b89d6 0x1d0c38a875f101e))) (q (q (w 0x3172205c1210282 0x1ca2696c4fd01e6 0x50402987150556 0x1772029c1210816) (w 0x1bd2205c6530732 0x152c6244d2f940e 0xecc1bb837317e2 0x7cc116835a8767)) (q (w 0x1c3438d876719da 0x2ba454e833501ee 0x49408d84fb17c2 0x6467241f397ee) (w 0xe64678422d9312 0xd1c547822d0ca6 0x7cc4c786fd165a 0xecc58b889b188e))))) (q (q (q (q (w 0x2fdc45d8117024a 0x17cc4c28b85189e 0x238c4c386a705b2 0x33a45e941f39276) (w 0x275c62784fb19ea 0x2a3c205822c8767 0x263c37e8347165a 0x226c6238bfb0766)) (q (w 0x48407987531176 0x5040a18cad0016 0x281c38a8a3b18a6 0x1ecc3da87b9139a) (w 0x2614115835b0f62 0x824107820b041a 0x261c471893b03e6 0x349467d86a70bfa))) (q (q (w 0x281c05241f380fa 0x119c2608494814b 0xece43686f8845b 0x263a205ca071575) (w 0x38c37e8143149a 0x119c2608d230d6a 0x26244ac85670ad2 0x1a9c02985fd1176)) (q (w 0x1f467d853f0cbe 0x10d42ba405383e6 0x24ec624457589f2 0x10b42fe898711c6) (w 0x202c656857709f2 0x2fdc59881250e86 0x293629f8c4f17e2 0x15ec2ba842d1891)))) (q (q (q (w 0x1ee438a8a3b195a 0x24ec115835b0f6a 0x75c10685fd130e 0x8ae29f8c4f149a) (w 0x15d637e8347151d 0x1f40f9822b00a5 0x105c2294053979a 0x8ae27d857683e7)) (q (w 0x13e4526c4390af9 0x50c4d9857a9577 0x12f434e85da97e3 0x434087801e97f7) (w 0xbcc01e818e9893 0x33a64e682f899cb 0x41c1b54cf18f62 0x33ee2a789f299eb))) (q (q (w 0xcd43108bd106b9 0x31260838c4897a3 0xdac0f08b5507b5 0xa5459d4d2586de) (w 0x1ca2698c5db0baa 0x185c2d447298e2a 0x34d62a78a669a67 0xdb269bc4db05ad)) (q (w 0x28843794d3988de 0x23c0cc4d3b8aee 0x1d763ae81709a7b 0xadc69fc09f0181) (w 0x350e0298ad69a83 0x22da6a2c0990175 0x106c32d4d478242 0xe5e3df83969a93)))))) (q (q (q (q (q (w 0x24ba3dfc2a106b5 0xfdc1c34d4b993a 0x353e1c583ba9a9b 0x28bc31183791379) (w 0x4840d14d5193ae 0x328e65182b08347 0xbea6a9c21305ed 0x2f1c38d8ba1042a)) (q (w 0xed40a14d559562 0x355e153835c876b 0x32722a6c54d0af5 0x3dc2414d5994be) (w 0xcc43694d5b86f6 0x344009836a9abb 0x124c24b85210a2a 0xf3429c4d5f80ce))) (q (q (w 0x10f42bd45398a7a 0x35863e988648a7b 0xd4e1a9824d06a9 0xec1fe818b0121) (w 0xee05e80c304d6 0x126a135c7010dd1 0x18ac37443558a46 0x2d1443586f49ac7)) (q (w 0x359e30d85c09acb 0x1a0a60dc05f1835 0x272c2504d698c5a 0x1a142504d6b9016) (w 0x35ae6b585769adb 0x35be25b841d0745 0x35c6353846f0972 0x1b626b9c5ef1215)))) (q (q (q (w 0x18e437749d993b2 0x35de23484989aeb 0x35e631781ff0b75 0x175a6bdc5ff1221) (w 0x16ea6bec5d500b6 0x169c2dc4d7f8b4e 0x360e23384b89b03 0x1f626c2c1030fb1)) (q (w 0x279a6c3c10f020e 0x2cc2bb49e786ea 0x1a942d38d7c8167 0x362e32386f29b13) (w 0x1bc2540c4bf1501 0x4246c24d8d8a46 0x363e2308d6a9b0b 0xcd4655ccab06b9))) (q (q (w 0x1ae450c86f49b23 0x36560ec82f69b27 0x21d26cbc1290945 0x11441dd8d9980f6) (w 0x366e1b083630856 0x73c6cccd990281 0x2ac43aa81489b3b 0x2ac153819d0eab)) (q (w 0x73c0a0887506b6 0x1ab26cfc89111a2 0xd8c6cb8c0f981e 0x297c23d4da186ca) (w 0xd9407c8a9e9b47 0x27344224da586c2 0xbe46d4c6ad1b4f 0x36b62d386a29b57))))) (q (q (q (q (w 0x333616e8ccd0f29 0x22446d7c32f01e2 0x45c163813502a2 0x1a9c27284e3096e) (w 0xcc437689509b63 0x1fc43cb89c9064a 0x1acc49780f908fe 0x36ce1b083650982)) (q (w 0x36cc25b80d71b61 0x137427184e509ce 0x1f458b4db18d4e 0x130449b892f1b67) (w 0x35c44884b70986 0x139427383611572 0x36d635384dd09c6 0x12526dbc5a7127d))) (q (q (w 0x166a6dcc4930086 0x141c49b89510dfe 0xd8403e8a9d162e 0x2244638892f01e6) (w 0x12dc09a81a502a2 0x1a9c26e84e309ca 0xbfc47f8db506be 0x32726dacdb1122e)) (q (w 0x48427d8141040a 0x54454288b112a2 0x24bc03e8b171122 0x130c26086b3126e) (w 0x245c17f88ff1b6a 0x137427383611b62 0x36d653f813c9b63 0x2f826ddc0f309fa)))) (q (q (q (w 0x320c4364dbd8a0e 0x3272641c9d50a9e 0xbfc47f4dbf89f6 0x370e17f89169b83) (w 0x23fa6e2c0f10279 0x371e17f814100fa 0xd946cb87fb0e9a 0x12526e4c12906c6)) (q (w 0x371a6e5c4c518d6 0x1fec3a68dcd8252 0x374638189489b9f 0x245a6e9c47f125d) (w 0x1fec4d88dc913fe 0x4a41b283631b2e 0x129a6ebc9331bab 0x120a6ecc55713ea))) (q (q (w 0x27d26edc0f309fa 0x365c0948ddd8a92 0x1bd26efc36306ca 0x219442a8357171e) (w 0xcc43e9883b0f66 0x1ae41b38365058e 0x36c66d88dd6971f 0x308a6ebc6431b11)) (q (w 0xd8c0968c010aae 0x291423d4c2386ca 0xd941b18d969bc3 0x1d3407989e29bc7) (w 0x32726f2cde30ff6 0x2a4416e4c9d8a0e 0x297e52f8dbe9523 0x1ab26f3c5f91275)))))))) (q (q (q (q (q (q (q (w 0x37ae41d8de9908a 0x12fc6f6cda11265 0x34c02181109bdf 0x137427284950926) (w 0x37ce6cb89329be3 0x5541af810b0929 0x37c66f884dd09ca 0x22c26fac1211161)) (q (w 0xcbc4484df793aa 0x245c08582c705ba 0x38c0698c6b06be 0x37ee19783589bf3) (w 0x32f43774dfd8f76 0x38063158de69bff 0x380e7008a611bfd 0x139c702c5ff1292))) (q (q (w 0x218a703c95109ba 0x17fc4a44e09864a 0x3836228859c9c17 0x381c4a64e0f8e02) (w 0x20ec5724e079b62 0xd9c1b286b91c23 0x342a709c331058e 0x67419a872b0156)) (q (w 0xd646638ca90282 0x1eec4d8874d0eca 0xf0c3568a63109e 0x484003894311a2) (w 0x381c0a288b10157 0x37c2685cdb1129a 0x32744978def18e2 0x13943568847145e)))) (q (q (q (w 0x36c44a68e0709ba 0x56c1af81511122 0xcdc5684c9d9a16 0x275c0a888910a06) (w 0x1ab405588471162 0x381c64e8937028a 0xbca64ecdb1129a 0x213c3564d0b8402)) (q (w 0x37c61c18d209b63 0xd9c1b2830d1925 0xcc441d8b5e9927 0x2d7e1b38365058e) (w 0x3762667cccf0d59 0x3766096836506c6 0x24ba703c16d06b1 0x4c1af4d599ab2))) (q (q (w 0x385e2228e15803a 0xb7270cc94507de 0x2f5c4234c0d981a 0x386e35c883a97af) (w 0x128a70ec0fd05b9 0x1aa425c4e1f981e 0x388e30288fe9c43 0x385a712c14d1121)) (q (w 0x16dc24c4e178896 0x2f5e5eb86ac9c4f 0xd7a714c5310ddd 0x2242715c0d30216) (w 0x1a7c3bf4e2d9282 0xe0c65d818105e6 0x17bc6db41818402 0x38be10085bd1b6f))))) (q (q (q (q (w 0x24fc10d8399183d 0x66400983430bde 0x23fc717803f0702 0x13ac4a288d30c0a) (w 0x352c52f89370396 0x28bc1af8181125e 0x1ab44588847029a 0x368449981450156)) (q (w 0x4241af41819c5a 0x606716818101a6 0x13ac6b3cd670db1 0xb6c1c181e51976) (w 0x5343cb89d706be 0x1ab4458884f108e 0x36944978e2b0156 0x60448b82c70662))) (q (q (w 0x368449981451c5a 0x2ae4a88c9d1bce 0x324c12c85f50c51 0x1eec40d83590b66) (w 0x1ab4531884f108e 0xefc1b3836111a2 0x95449d827b0303 0xc1c0f281f503f6)) (q (w 0xd1c0a981f585e6 0x1b2c355894511a6 0x2a7a0a9c0dd01a6 0xd9425f892f01e6) (w 0x210c3fd43bf86c2 0x213c3b2819c8beb 0x6043568a6304fe 0xc1c0f281fb1276)))) (q (q (q (w 0x58c090831505e6 0x34c35581451162 0xc940fa418181ba 0x1aac4a288d306b2) (w 0x1b2c356884f0f76 0x54c0c0815903eb 0x34c05586cb193a 0x3894458415381ba)) (q (w 0x213c4d88c7d1bfa 0x54c48b82c70d5a 0x12641c18de682a7 0x365c3fd87971bf2) (w 0xd8c6dc84bf1266 0x119c6f6418186ca 0x6061af85230302 0x9fe17981f9060d))) (q (q (w 0x11fc0798891068e 0x1ab448b8847145e 0x1aac1b083651b4a 0x315442346298d42) (w 0xd841b286ad0c52 0xaa43d54629925e 0x298c1ac86c10546 0xb1438087d31292)) (q (w 0x23fc0fc82f31972 0x18141a3852b0212 0x211c1df87bb1122 0x1ab448b8933109e) (w 0x23441b28da51b42 0x210e36583671286 0xbe40b381171491 0x9fc34a82c505a2)))))) (q (q (q (q (q (w 0x38c0798891068e 0x211c4d88a2f08fe 0x1ab448b8933109e 0xd841b28da51b42) (w 0x24bc42186290d56 0xd7c0558c9d0302 0x9643d5418182a6 0xd6463d8c930c53)) (q (w 0x281c6ed8a631087 0x21143dd89b1145e 0x3694356884f108e 0x1b2c1b0894311a2) (w 0xb341638628953f 0x1f4c503835918f6 0x211c42287bb1362 0x1adc3568a63109e))) (q (q (w 0xd9444885311c0a 0x1b2c1b3894311a2 0x9fe635827e8c53 0x1ab419780f110b1) (w 0xc5413f8917058e 0x32740b48165063e 0x24dc54f892f0d56 0x2ac0a9835f0302)) (q (w 0x24dc54f892f0c52 0x33a2055c0ab0302 0x245c0a9c743058e 0x125c0718c6b027a) (w 0x45c1cc85a90706 0x2ce42b484b70966 0x14b40b281610026 0x13042338db90a62)))) (q (q (q (w 0x25146ef89330d4e 0xfc46f8418186be 0x166c2d083550aca 0x59c0b281cb1c56) (w 0x1a6437686e9062a 0x1bfc26285231b72 0x23fa1aac35f128a 0x60449b45a98bfa)) (q (w 0x1dec1ac418186aa 0xd9407e832f0902 0x36cc47f435586c2 0xd54314c91705fe) (w 0x1dee1b0889109fa 0x23fc6ef82011a85 0xd1c08482ff05e6 0x85c2f281f090b3))) (q (q (w 0x3e45398a9d044e 0x1cac5e3876d0ed2 0x2ccc360832d18f6 0x281c41d835906b6) (w 0x1f9c3dd89b10f2e 0x23441b2847b0fe2 0xd8400380031286 0x281254fc2c706ce)) (q (w 0x23fa62ac7e71396 0x824113829d0472 0x50c0368b3306b6 0x7943dd89b10e9a) (w 0x3e423f8a930fe2 0x15ea113c36106ca 0x202c435835b028e 0x1fec4e58b450f76))))) (q (q (q (q (w 0x23fa0a3ca050a92 0x89c48b4a058c06 0xd7c3bd88591527 0x2ac4a68181125e) (w 0xfc4009477b993a 0x2722674c5a10aca 0xd841b280f91532 0x37b62fb893a9533)) (q (w 0x5941a38a99122d 0x166a54cc325062a 0x30a41794ce999d2 0xb1c23f891701c6) (w 0x1fd44d88a2f05f2 0x24cc0948de30ff6 0x59c0e58ce90986 0x14ac37886ed0d8a))) (q (q (w 0x1bfc1b08365128a 0x3cc6da4c299532 0xd8426189330252 0x37c617f8a0499d3) (w 0x25241aa8df9922e 0x33a42b2859f1c32 0x1ec54e435589d6 0xd540e6887501e6)) (q (w 0x1bb427585270026 0x22440b281610642 0x24dc37f8a991852 0x25140c0892f0ef6) (w 0x2ac4a68c9d06c2 0x1bfc559418186be 0xd8c03d8b0c8643 0xa7461d435586c2)))) (q (q (q (w 0x1eec408835b0afa 0x346a3bdc7c914fa 0x10ec0608949056e 0x20464a288d30856) (w 0x20441dd807d1b81 0xd5443a80a10ef6 0x5dc009836106c6 0x2a14275853302fe)) (q (w 0x1dee1908937128a 0xbfc2dd805311fd 0x1b8c6ef893305ca 0x1dec19089370d3e) (w 0x12da408c69b063e 0xfc2b48199034a 0x350c31b85bd0026 0xb9435982ff11fe))) (q (q (w 0x1a7c4a28ddf1266 0x1dec19089370212 0x1bbc34a86a1063e 0x59434d83471022) (w 0x60440a831f02ce 0xd7c055894d193a 0x606301894882cb 0x12e218fc4470b3d)) (q (w 0x12da3bdc4b7083a 0x15da408c6a70982 0x2c360908a99990a 0x15842b489371162) (w 0x2a7c4974c298a7e 0x24ba54fcc291022 0x2a7c275822d044e 0x1bf42da8b70953f))))))) (q (q (q (q (q (q (w 0x350a5b8c6ed0dde 0x130c37589370b6a 0x13ac61484b70d66 0xbcc17f88ff16e2) (w 0x1a8c24e8a9f122e 0x35c06f80d30d4e 0x3764a2801d01ba 0x1bf431b8ded1291)) (q (w 0x376a2dac6ed0dde 0x24bc44885771462 0x149c2968533126e 0x2eda518c36109d6) (w 0xfec51886eb0a7e 0x37c35380dd0b6a 0xd8c3d040dd81ae 0x5c22dac4eb06ca))) (q (q (w 0x24ba0b8c2dd0eb2 0x148c448875996e6 0xd8c2da89370a56 0x24dc0a389488b6b) (w 0x125437f86fd125e 0x37c1b185b50dda 0x371c48b414781a6 0x26c417c82c70b6b)) (q (w 0x2bdc3fd81290e9a 0xd941b187a1926e 0x14ac67488909463 0x1314376892f09d6) (w 0x24cc0a38a310dfe 0x13143ac40dd81ba 0x1e3c16e414786c6 0xb1c19780fd1076)))) (q (q (q (w 0x24ba3acc36706ca 0x51e0a38de51096 0x22440a68dd91161 0x51e06980df028e) (w 0x24cc518c4c30d69 0x67a0a3c6ff028e 0x1bdc43687650242 0x2a7e49b88b10a9e)) (q (w 0x18dc37e844f0d05 0xab402988751292 0x245c17f88ff0556 0xd641ad832f053a) (w 0x1bdc00e886d0f76 0x24cc4a2853f0ad2 0x24bc3ac862880a7 0xd8449980531022))) (q (q (w 0x14c2a48b0a80a7 0x24dc54f814d1122 0x5141b28363028e 0x2922029c0d701be) (w 0x14b411641478986 0x1d661638c7c8c53 0x37434786b700a5 0x37635286b480a7)) (q (w 0xd841b280fd1819 0x1ecc5178dda9493 0x51c49b8a9f86b2 0x1a9c1b0889102c6) (w 0x67c3b1879482c7 0x22c448b81211392 0x24bc0b1814d068e 0x14fc20e801d0c52))))) (q (q (q (q (w 0x5144a284b70972 0xc9406b80df01a6 0x2a4a0b1c6a7062a 0x1d743f84629868e) (w 0x22440798ddb09fa 0x130449b892f0c52 0x5141b081630986 0x2dcc4484163864a)) (q (w 0x1fec1928cfc8c53 0x24cc1b283631b2e 0x1314425416382c6 0x5940b180528ebb) (w 0x14e055894d193a 0xb1c19c80f102e1 0x5961fa849682c7 0x119c11684c119ad))) (q (q (w 0x5960b2849482e3 0x31ac0b88dc91265 0x140c0a28163122e 0x58e448893712a2) (w 0x3120b8c6b916bd 0x2db42158949057e 0x2d841aa88750afa 0x2c2e16c83310602)) (q (w 0x2c2c48b82ff0b51 0x24ec01c817702fe 0x254424a84eb0706 0x14c0b18e2b092e) (w 0xd7c055894d193a 0xa7411c45a9926e 0xb6c1ae820903ca 0x245c1638331166e)))) (q (q (q (w 0x1eec03e88ff1b8e 0x1d340a0806d0f2e 0xd94585cd970ff6 0x119c499812906c6) (w 0x253402989510b52 0x4a458545a98156 0xd8c2d484c11266 0x2534029895106ca)) (q (w 0x48464145a98156 0x2cde1988be09617 0x16a40a68b0b1161 0x253464e814502c6) (w 0x24dc02989510156 0x16a6678835882c7 0x22446a181091a15 0x254417f833711fe))) (q (q (w 0xcdc4484b0b864a 0x2c2c1af814d16bf 0x1b5416282c7122e 0xd9c1b286b91076) (w 0x2a5c42e87e712a2 0x254449b8dbf09f6 0x1f9c5038df7125e 0x24bc4a889371b7e)) (q (w 0x14c0b180ab129a 0x2c2c62a8dbe9617 0xd8c49b8163125e 0x385a0b1c05312a2) (w 0x17ac49f4b0b928a 0x26da5dbc6a516e3 0xd9429f86b91ac2 0x2242606c2c706ce)))))) (q (q (q (w 0x165c0bb84eb160a 0x129a0bbc7030b3e 0x130c6f94c298252 0x31561568c349877) (w 0x245c43682ff11fe 0x320e29f8c0d136e 0x30ee1b283631875 0x30a61b283631851)) (q (w 0x24cc2b187591161 0x1f545a289b11852 0xd9c1b282c70d1a 0x24ca66bc53f0d72) (w 0x30a4674c6b50d4e 0x252438187f71876 0x1a323fbc53f1906 0x1ae41b38365058e))) (q (q (w 0x130c6e689328d1b 0x5de58581769907 0x320c0bb8c551291 0x1d343fb82ff11fe) (w 0x2d1434689170ff6 0x5dc0c088fe98ab 0x315461d87f705fe 0x58c64e805312a2)) (w 0x55c0ab129a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14794586003383372529668),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(24,128450877253388956818538501),(27,92370050818182),(29,66800826099900788803485832),(30,125355601207437),(41,139098623885379),(45,1121523314164293729),(69,117661570228358),(82,227069955653670),(85,99516205285443),(88,12544222866021097381908),(89,67076719624284),(102,10404368998033204142103),(110,140754200355032),(137,226505905635415),(156,1878069772278399068),(163,75264709082523058977366166),(169,18858024982),(178,972894631594926228),(184,68725651300405),(185,131955623100457),(195,32988570238984),(209,157236471259150),(214,62870636590030026458628232),(246,10773132750418941878276),(247,10773348927599370633253),(248,10773348923201055662084),(249,1080987069898653895),(250,76471421094670114275401795),(257,810742502202318980),(258,2793753),(259,1026915284316102788),(267,10847144907794660253702),(272,105014636109975),(273,126455515504774),(275,5704802357),(277,1585335794821480533),(278,1121517267924459668),(288,14794766160564486242338),(309,9335178533710866424028),(312,102266662445202),(316,126035128930338204902137938),(319,614082641722234116466392735811),(323,15680227885003563122702),(326,4564081965550534640428572447301767),(363,138555311210682),(391,15495814494059871223834),(399,77379554490087314904318097),(400,9335178538108174377117),(417,8633927506343123763357),(422,1135011022027194523),(425,1564830),(426,53332488511505),(431,80273342496835),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,124804368744580),(450,116561924366468),(451,125358017388676),(452,125358554259588),(459,15053002578593220976646),(464,77380440041887594685456518),(465,126457663250566),(466,126458200121478),(473,28991930462),(474,153937064271892),(479,8302012232494058332189),(483,15053020595190753755202),(485,923326993851793540),(488,932334193106534532),(491,986377388634980484),(493,119860593524899),(499,14020088513049064480837),(501,126941195970631135958433804),(517,27717918814),(521,18790817799),(522,128452427041132916653998094),(528,579423947990079194407487381654),(539,1585329197751697485),(562,14351972260597132320786),(569,981902380739747986),(571,11879637126),(602,999917878962077846),(605,1387141674136125469),(668,1135030266232471708),(670,193520556818449),(674,1585320401255964703),(678,1585320400517718047),(693,1008928926440472731),(698,9335174030109158318237),(700,563003286044246096),(722,1819510331262394434),(724,4026941462),(726,1031448573240713380),(730,1261144789358116886),(744,153935184723973),(752,1080987062784270432),(762,23018749974),(787,13429734148748914294828),(788,702609376330432579),(794,11275468809),(797,131956697530480),(798,1080994217999302828),(799,1135039063399170220),(800,1135037413527748780),(808,13503521126143398363182),(813,131957436039342),(814,131407076245678),(838,235303877500981),(868,140754200223957),(875,1711436585126035516),(893,42540427923886377548694640211252445346),(902,14351864145614343290884),(903,176478126571600),(904,14499438098204019703812),(905,125358553333801),(906,3449113),(907,21542109192),(908,129659803073003585993244677),(909,14942159955973048942596),(910,3221405716),(911,15089733908562725355524),(912,12545182136590219640870),(913,15385147558008749203476),(914,18790817814),(915,14352044302795457003554),(916,2302000),(917,14499618255385133416482),(918,23018651670),(919,131956697907286),(920,9335174030111373131952),(921,227052506890262),(922,3318029),(925,68725986607135),(926,3547409),(928,3318037),(931,66499000599473590939918484),(933,3514649),(934,3547417),(935,3186971),(938,2150158264725270116431871971909650),(939,3350811),(940,20804182047),(941,3514653),(942,9335174021313602404500),(943,3383583),(945,3514655),(946,3547423),(948,3252517),(951,3252519),(953,3350823),(954,125358553571412),(955,15237560077027937501210),(956,15385134029617613914138),(957,9076770979996205965462),(958,14352044320389790793794),(959,1031448573777313925),(960,15089914065743839068194),(961,14794766178158820032578),(964,11252811141231138619396),(966,11252991316006586122306),(968,67101286662870320377127054),(969,4612100396326377136148),(971,3547445),(972,131951864651804),(974,138553766936617),(976,9187487402858147004483),(977,14942340130748496445506),(978,126034501605920164077404172),(979,14647120165776485146642),(980,47834460635156),(981,2515281252579394438835855339831324),(983,80273342496875),(989,3547457),(990,3318109),(991,21475221521),(993,3449161),(994,98966516178965),(995,3514697),(997,14757800630218742456338),(998,12950091770787864870978),(999,14610298737421724516418),(1000,15052948535398095282194),(1001,1878068121400131634),(1002,1945622115810689074),(1003,3318111),(1004,756685010740740136),(1005,1026900988382969956),(1006,12433582936723997425730),(1007,954843394345042004),(1008,1134987379439861884),(1009,1080944183911415920),(1010,963850593599782998),(1012,131955623239764),(1013,106398017173118718021640212),(1015,119311374647393),(1017,18790645765),(1020,18790916101),(1024,1035908187637710950),(1026,175925887311889),(1027,1008886589873487968),(1028,810728206269186100),(1032,9187478466036428849302),(1033,235851754471441),(1034,12081062043),(1036,77380587593326035388268757),(1037,3416421),(1038,3449191),(1044,25636356155),(1047,4401810305995681375456423547379846),(1050,3481969),(1051,38884340957047103400135936313234882695),(1053,1860053722890649650),(1054,138548934582325),(1055,2150098842092411620113824656441348),(1056,1117012568181407864),(1057,567654465152062720263342892983772097298460),(1060,3121529),(1061,9335065929974743187604),(1064,25703104534),(1065,5192923329040936262423041348542620),(1067,77380587633869427754893516),(1068,626472922189196511502201004099),(1072,3137845),(1073,991292),(1097,1035926876180766772),(1109,711649014467035166),(1113,27716272150),(1130,1080990366486618164),(1142,125354929758238),(1143,125358553636948),(1152,131956831363173),(1164,98966516506685),(1176,77380144799411771899838671),(1178,125356406153268),(1180,138553766936697),(1182,51682885672982),(1184,8389599261),(1187,193528878342238),(1189,25637544058),(1191,1116972980930379896),(1193,11437828101946677035030),(1238,1540287703718486098),(1239,626473226892776360600414953525),(1240,3547447),(1241,2892057),(1242,436900847075622920),(1243,25636610142),(1244,1540282755446382614),(1245,1531291499445788740),(1246,114860497212369227316109380),(1247,25636356179),(1248,2150145892881844370974053398265860),(1249,1265563178176659478),(1250,423386198426435592),(1251,1387155418501259314),(1252,169330495422517),(1253,3383639),(1254,3383607),(1255,2547993),(1256,3556950036),(1257,5704687638),(1258,210015110307871),(1259,3416445),(1260,4612172460519632535612),(1261,4612235516962065334364),(1262,7564052382712138514580),(1263,116559507759188),(1264,130857387319462),(1265,18791194644),(1266,210014909112423),(1267,1531279404817883165),(1268,436895898468384797),(1269,837758051981418645),(1270,544759509646406076895413289100),(1271,2810137),(1272,1265563178176757782),(1273,27716730902),(1274,23019110422),(1275,125909249663140),(1276,1540282755446104086),(1277,626472924144709036244835926150),(1278,1130524467246309524),(1279,20804182038),(1280,170430141210655),(1281,1531274456680013844),(1282,11275214915),(1283,3383679),(1284,3137917),(1285,5839167519),(1286,169328347856925),(1287,169330361147421),(1288,23690330206),(1289,8744567407048492089396),(1290,8744711522236567945300),(1291,1153060609405583580),(1292,3137657),(1293,3800443658184345960468),(1294,972894631594459229),(1295,3579091736498750930966),(1296,3137889),(1297,210562987049040),(1298,1544781406935744532),(1299,21542944862),(1300,3121461),(1301,226505905651792),(1302,2548021),(1303,3416405),(1304,1153058410315129047),(1305,1139543212245663940),(1306,3448953),(1307,972894631594008597),(1308,102767107193236858792738836),(1309,3514721),(1310,131955757457494),(1311,2629941),(1312,1878030185027371028),(1313,210015110414430),(1314,3449173),(1315,25692699239112873404039188),(1316,27808430099403165581852701),(1317,210014103650387),(1318,1585320401323008017),(1319,3579082728199984545812),(1320,2891897),(1321,8191138083033805144206),(1322,25636610158),(1323,6863004042621361627236),(1324,3137857),(1325,3407993),(1326,2531449),(1327,563016480385048643),(1328,2629753),(1329,991280),(1330,1026943868463800416),(1331,7382745136),(1332,2629943),(1333,3355836454),(1334,66524010545172),(1335,170427658133519),(1336,1540278906014556182),(1337,169330495365156),(1338,9445872508951536042172),(1339,66526963810384),(1340,2150158270771006118241827568320546),(1341,436896997980028950),(1342,3481929),(1343,1265562078530797588),(1344,1013430876867567764),(1345,1720563080452825158),(1346,9445872513898734067869),(1347,210014305050718),(1348,9335025395928627650708),(1349,8449599696438547349637),(1350,3416373),(1351,9445872508949925167261),(1352,1535760461839351828),(1353,12080291907),(1354,125354794885148),(1355,3514709),(1356,53332622934038),(1357,3449209),(1358,414377899525832712),(1359,436895897663012893),(1360,544983389372448788),(1361,25636380763),(1362,9445872508952140095696),(1363,25636356147),(1364,9335052421375286984858),(1365,77380587521269540660576461),(1366,12987016795678822875185),(1367,1531270607113969684),(1368,14905446625006743552034),(1369,9445872513899069612189),(1370,67103463383179566070808718),(1371,66497856775239681491239059),(1372,9224371956933029240979),(1373,1585320400853245969),(1374,1720563080452825110),(1375,2547772),(1376,1697925787183448124),(1377,1391681012522254396),(1378,3407932),(1379,32988906012708),(1380,32988906012692),(1381,4026966036),(1382,990909030104334357),(1383,270245118056202260),(1384,208915598639164),(1385,208923115102268),(1386,138555311251631),(1387,125358687567913),(1388,3121463),(1389,176480005660703),(1390,25568886822),(1391,563000534983131174),(1392,154487894016080),(1393,2695449),(1394,3375164),(1395,4026941478),(1396,8389361723),(1397,68727664812061),(1398,963862685744357416),(1399,554661822473859659052858130574),(1400,563003285842878534),(1401,11474298200046573240342),(1402,9076816018191502762162),(1403,1540284404713799750),(1404,1387154318989631508),(1405,169328817643540),(1406,209460992057364),(1407,1474601),(1408,2271904730338006202848682145497134),(1409,23689592840),(1410,8389361693),(1411,3449175),(1412,68725315903519),(1413,8892344073304956518467),(1414,53332622934047),(1415,3449143),(1416,3137847),(1417,67076517937190),(1418,414377899525906440),(1419,436895897662758920),(1420,76171182126845240645615812),(1421,9335106447525834768546),(1422,1585320401457291293),(1423,4612235510914550038588),(1424,4612235510914415722556),(1425,623994323983116211369488777349),(1426,169328817643556),(1427,1878069772278399036),(1428,27808430157955459302195208),(1429,9076811516241478590614),(1430,1139531116677685405),(1431,1139536614974398628),(1432,27716730918),(1433,20804182054),(1434,9335106447525364908189),(1435,8389361717),(1436,1108009767241474203),(1437,95668787273862),(1438,109413085282471),(1439,436899746758688776),(1440,1724931989905834064),(1441,102767402561894836414881874),(1442,3514711),(1443,2810167),(1444,1387155418031472676),(1445,25637642334),(1446,563001636306985030),(1447,21475860509),(1448,25637412989),(1449,208915598770268),(1450,9335160511064878760114),(1451,1400667318371532822),(1452,9445854497301470036180),(1453,193521630584926),(1454,3221536790),(1455,85770296123453),(1456,2891836),(1457,53332622934076),(1458,8389042196),(1459,8389304373),(1460,14647012050793696116740),(1461,27716395046),(1462,193521630584924),(1463,633901471333153051283839123660),(1464,15435964483),(1465,47834460635165),(1466,972895731307806868),(1467,563017029335293981),(1468,68727664902204),(1469,68723033915430),(1470,562997787881865245),(1471,37783433282890147018801172),(1472,117659019386966),(1473,131955757334569),(1474,2550390792),(1475,8523404687681584226503),(1476,609133602681335011797570863156),(1477,188023401275423),(1478,14020088513050473627693),(1479,68727060586549),(1480,3121493),(1481,1531292598621872157),(1482,29058301960),(1483,1531279404817883218),(1484,2621617),(1485,131957435981998),(1486,153934379532305),(1487,62870636662092569238446216),(1488,1787965338231693316),(1489,1026919676791791668),(1490,414377900465373204),(1491,563000536660877332),(1492,68725651447861),(1493,1720442135448969310),(1494,1531305793096949828),(1495,125356405588009),(1496,125356406538292),(1497,9076816018191838306482),(1498,131956696973353),(1499,136905774473283),(1500,16107995304),(1501,70730683680981960566825122),(1502,169330495365155),(1503,131953476304948),(1504,1711498158918287452),(1505,125909248548901),(1506,6641584539998488272936),(1507,14610298719827390726178),(1508,37783433354950489835978772),(1509,102770058244436240212721684),(1510,16107995177),(1511,131951865143324),(1512,563012082002690093),(1513,15385147558010427047996),(1514,125355600781352),(1515,68727597662268),(1516,1130506872711053460),(1517,77380587498728999045275796),(1518,75566055071195379098968221),(1519,176480005619772),(1520,8389361724),(1521,18791604244),(1522,1139536614974136484),(1523,4169401060405453291540),(1524,2531609),(1525,5704687647),(1526,1121523316177813670),(1527,125356406087732),(1528,436900846270316552),(1529,74357239914028594649227462),(1530,20804059167),(1531,2550317064),(1532,9076811514592278274246),(1533,74357461301979076122427542),(1534,274853821881965740856030101538),(1535,9076766473646993752159),(1536,210015110225951),(1537,77380144799411771631329440),(1538,77380144799408473029337248),(1539,77379554463061318959366301),(1540,77379554476576516559077533),(1541,14020088513050473963580),(1542,122603935653941),(1543,2809977),(1544,75564874335441879278280861),(1545,1108012517094375535),(1546,66497856896837421320347796),(1547,9445872513900143747260),(1548,1080981565830127687),(1549,1108012517093875847),(1550,77379997225458082443272352),(1551,1040457422433992870),(1552,9150296698028592652373),(1553,68725315756063),(1554,131951059410985),(1555,72846082459336082153635976),(1556,188022797295683),(1557,1139540462862303355),(1558,71939277558301698171330705),(1559,1117019159479066665),(1560,1108016365720871110),(1561,1135033560404377661),(1562,3547184),(1563,77380587570812985120686244),(1564,15384967400829514850324),(1566,123314603042287727034376258),(1567,1396269819401412630),(1568,153933574111237),(1569,64987511238525431334469779),(1570,7932901679850289528979),(1571,968373436358566035),(1572,959366236432547868),(1573,123314344747337198942650434),(1574,68725987065948),(1575,6510305365),(1576,20803928083),(1577,2539539),(1579,193520556793885),(1580,193520556793941),(1581,153937332396051),(1582,436900847076155412),(1583,20804427798),(1584,50583239385108),(1585,1153060607593251003),(1586,1703885830509216145507382959587332),(1587,887303695062114436),(1588,210014103674911),(1589,959366236432547907),(1590,8117540287063797440669),(1591,9335025395928627847325),(1592,8117540287063797440645),(1593,9150589481488032718968),(1594,5030646713494869977243921834754168),(1595,122406174359337265258348548),(1596,62870636594536924620849285),(1597,210027525054511),(1598,20804157471),(1599,3137817),(1600,18858590302),(1601,10331298201294186389571),(1602,23690199062),(1603,1585335794821406800),(1604,208924121587772),(1605,1711436585461653564),(1606,990910679573217301),(1607,564567156693471044646867304605),(1608,208915598762076),(1609,229252671184955),(1610,208915598639163),(1611,229256563884124),(1612,9150553421901131186296),(1613,210014908588079),(1615,210013029539887),(1616,18791702536),(1617,2271892336428547960621492127154192),(1618,1139542110049312935),(1619,115465919339359775612321838),(1620,170427591024662),(1621,14020966716625669029933),(1622,153937332477957),(1623,56494340006368608041272482465790869508),(1624,3088665),(1625,47525620721578902584006491140004216850),(1626,119687567288490562035482690),(1627,168797668150216573936684183447023231483908),(1628,77380587498732848476881044),(1629,990910129817288852),(1630,2621629),(1631,1720568579890094159),(1632,1703885830509216145508482672541700),(1633,108312969494662),(1634,18790817812),(1635,21475860539),(1636,8634103167071704154212),(1637,7708216907519667890909368912805932),(1638,270245118055989268),(1639,2695289),(1640,8117535783463230546077),(1641,210014908981327),(1642,25636487227),(1643,1013432520094015541),(1644,72845418376549429549342860),(1645,8892371093253319286929),(1646,68916704534140921744228452),(1647,114860497212360430753292365),(1648,2271899778577775274351287710793772),(1649,15053047628335000698926),(1650,4624854909797813294788254985568404),(1651,1153054009718079597),(1652,1153058408300724291),(1653,23689609224),(1654,14905446625006944854050),(1655,981902380337037398),(1656,21542354966),(1657,208919893876828),(1658,64382642513860942950875268),(1659,1116978477884440637),(1660,136354743648297),(1661,227055660949526),(1662,3547196),(1663,8188051516),(1664,28992028766),(1665,63472786966907651102848931731830308898),(1666,1531274456948449348),(1667,2302012),(1668,1139540462862303419),(1670,6308626454),(1671,5192923331156999159598113203921016),(1672,8412688192243149996164),(1673,8412688192243150266515),(1674,1153060608666992827),(1675,9076883578782177681574),(1676,3221389320),(1678,563003286044246076),(1679,70730204155725630730969234),(1680,8634103167071704154309),(1681,579424855201029313284707827860),(1682,5132058759699407531524040141357188),(1683,14942340134597927993410),(1684,14610298741271156064322),(1685,995342251456626696),(1686,53332622876701),(1687,27716960366),(1688,9076838540037124849798),(1689,15436906723),(1690,60479649480735),(1691,138555311235258),(1692,968389929234120836),(1693,549499634189058140),(1694,66498484090639526938181777),(1695,62870636662092569238446220),(1696,72845455265533977341075596),(1697,1026920227353051177),(1698,53198639737299335484866695),(1699,117658348077079),(1700,131957436063918),(1701,186931204554819),(1702,130307430326404),(1703,1477290084553752584),(1704,15385147562958699274317),(1705,170431214927919),(1706,421967749342159459622477478531063248732164),(1707,175925887344657),(1708,116556353470531),(1709,1531279404817883141),(1710,1711436586065690677),(1711,38884482953724090928020864300525830295),(1712,1724945734069534770),(1713,9445872513900143747292),(1714,23019339886),(1715,114856402354971225879183420),(1716,9445818459157528420528),(1717,3579091739247999860758),(1718,1540298698834763798),(1719,609136020532996765652402487430),(1720,75264118746180299598749830),(1721,126455112474664),(1722,9335178527112722612397),(1723,990912328840544404),(1724,1085493419445756077),(1725,131952670613544),(1726,9187586565073077551201),(1727,129757876101284),(1728,129757876101316),(1729,9076770979996407218326),(1730,6678478045741919027240),(1731,7859128219301800099880),(1732,1121527164602982497),(1733,1720442135448895567),(1734,9445872506202488479932),(1735,3579091739248268337174),(1736,1711543788650594349),(1737,8389599342),(1738,20804059171),(1739,188022327492678),(1740,153941292113942),(1741,1477313184029876291),(1742,10331190079714729943062),(1743,239478555724473032685534271729615946947408734636392466),(1744,8120885315),(1745,544986138151632964),(1746,66526158282805),(1747,3088695),(1748,2547833),(1749,8120582166),(1750,9224480049372071608498),(1751,29140413816854),(1752,3539065),(1753,436895897662857245),(1754,414377899525849108),(1755,125909316083779),(1756,990910679573217413),(1757,436895897662758934),(1758,68725181480989),(1759,1531292599292960835),(1760,136901344911400),(1761,136900539605044),(1762,153935184896022),(1765,616562149758999474404542431299),(1767,1544871573533155395),(1768,1157562008532287555),(1769,12544740778328038334484),(1770,16710819907),(1771,1121523316177100897),(1773,1531277205324726301),(1774,188572754436118),(1775,6510272579),(1776,1896066026362781764),(1777,22951944259),(1779,15301812291),(1780,3375225),(1781,549505681570021426),(1782,15301746755),(1783,1013429227465154627),(1784,136901345288259),(1786,10603749399),(1788,136896781508660),(1789,21475270685),(1790,29058572317),(1791,1441290985758621916),(1792,1139543212781674563),(1793,9335178533709791830083),(1795,175928101806101),(1796,1548409),(1797,16107118659),(1798,77380144799411771899379857),(1799,76473450434700800018350225),(1800,549493036112379954),(1801,8389156917),(1802,8634058124478225891395),(1805,1860055372158091314),(1806,11363577188362316300317),(1807,544983389171138582),(1808,8523368657784919343254),(1809,11275280451),(1811,71637304411861567680061588),(1812,9335178530960543547549)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693017,get4 s2693017 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693017 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25440558e13122d 0x3e4512405380a6 0x1314499892f1bc6 0x2ae1b083650986) (w 0x58e2598067096d 0x5de099839b0969 0x25220c0c2ff1525 0x289637e87f78bd6)) (q (w 0x1a9c23384c102c5 0x6042f988fe9527 0x31565498c3b925e 0x245c64ec3311391) (w 0x179449d4d0b85fe 0x1fc43cb8d0a9a37 0x342e6df85f311fe 0x31f40cf87630f3d))) (q (q (w 0x30346e14dc78242 0x303662a85f311fe 0x28963538a250d69 0x289651284c11875) (w 0x23fa61dc5f31b81 0x28944a84c558bda 0x196a512c053181a 0x175410f8c0d8846)) (q (w 0x169c6f64dc18bb6 0x176c10e8a049b93 0x37264a48a059b92 0x37361cf86a70dfa) (w 0x28161cf86a71409 0x16e459a8a8f0709 0x169c3158891043e 0x1f449d8b17183e)))) (q (q (q (w 0x25240c088ff0bfa 0xd844a288d3140a 0x1b24497839f001a 0x1a9c35a84c3126e) (w 0x1a9c6e44a059b9a 0x119c59c4dc9873e 0x16ec0ff892f04aa 0x28bc59989171b7e)) (q (w 0x1bd443688651362 0x1ae46c486430cd2 0x25144698703126e 0x1f9a469c5a70d4e) (w 0x24dc35c8dbf1a5e 0x1ad4321892f0986 0x169c46985d50d92 0x87447f85fd1276))) (q (q (w 0xe7c3538209043e 0x234e6e48a0512a2 0x14fc6e6c1330979 0x21944ea86f31162) (w 0x1ae41b284fb04f2 0x130c38186b484f3 0x6cc2b649d58d4e 0x130454984b909c6)) (q (w 0x9e44974dd98d4e 0x194c4ea89371bb2 0x177434e893b0c86 0x372446985db17da) (w 0xe7c3538a0512a2 0x12d44ea8dc084f3 0xe7c2ed80650986 0x18ac2dd48d38d4e))))) (q (q (q (q (w 0x289413c893e940b 0x19425c427980a6 0x37265c78df8944b 0x1bfc38189511292) (w 0x37966ef89371bb3 0x1ad26f9c1cb0b35 0x1a9413c89331bca 0x1fec3a68c829bcb)) (q (w 0x4a405585b49907 0x24dc6f187fb0e9a 0x1e82055c9330fde 0xd941b180ab098a) (w 0x3e423f40ab9266 0x37922dac36106ca 0x1fda055c2790156 0x30ec48b47a18e06))) (q (q (w 0x378c3fa8a2f0b6a 0x30ee49b84c5125e 0x1a4c37682ed1095 0x379629186b50d1e) (w 0x16ea6f8cdf11291 0x1a443758df785d6 0x37c431586b50d1e 0xc843144df18f42)) (q (w 0x18a61b186b50d1e 0x24dc61d8df11a35 0x1bb40bd81109a37 0x3400a86b50d1e) (w 0x24fc68d87a11876 0x1ad20bdc9370a46 0x37e63ae8df18d26 0x24fc3d08c3b02f6)))) (q (q (q (w 0x18c41c3417b926e 0x112c00c4e058c56 0x166c2d084e30832 0x1fd451785b489c7) (w 0x346c48b892f1bc6 0x1f9c4e58de29a37 0x5ec68d4e139a96 0x11d4709417b927e)) (q (w 0x384e03d81409a37 0x1fda6ccc1cd1b31 0x1d346cc859f088a 0xd941b18d970ff6) (w 0x640b081290aca 0x346c49785210a4a 0x544a284eb09ba 0x58649b87a11876))) (q (q (w 0x1d346cc84e30fed 0xd8c0948d970ff6 0x22c2271c365128a 0x25440b084e31846) (w 0x30ec49b87a102f6 0x24ba0b0c933127e 0x5820bdc6291bca 0x2ae02982790156)) (q (w 0x9e40b0cddf1265 0x15244db40ab8156 0x138e3438daa84f3 0x37aa314c39b0979) (w 0x1fde1b38365058e 0x245a61dc6990dd9 0xd6a68dc92f1b4a 0x210e4a188d11086)))))) (q (q (q (q (q (w 0x3666347869902c5 0x382a60ecc1d0de1 0x87460f4d9b9b36 0x17bc49f8dab873e) (w 0x23fc6efc5f91276 0x25346d089330c0a 0x366a029c0530156 0x14946a540ab999e)) (q (w 0xefc2644ccf89d6 0xefe4488def129a 0x366e0e58df51b39 0x1d346cd8cbd0325) (w 0x14c356884f0f76 0x38c0868dd29b3b 0x28bc1b083651b3a 0x1ab46d28847122e))) (q (q (w 0x333a6cecdef125e 0x1ab46ce8847145e 0x366a1dfc6ab077e 0x250444886ad1962) (w 0x7ec2dd862b12a2 0x1bda658c60511fe 0x25446cdc6b91432 0x16642d0853f0e02)) (q (w 0x2c2e00c8b0a9b3b 0xefc65880ab1b39 0x324c6cf40ab9b6e 0x21d409083590f7e) (w 0x22440e581cf1162 0x1d94517847f01e6 0x213c42387bb0e9a 0xd84004894306ca)))) (q (q (q (w 0x12523dfc6ad078a 0x1efc4974c9388d6 0x2ae0558de68f7f 0x298a3dfc5230f7d) (w 0x367e3418cb1853a 0x339a3dfc7bf0155 0xcdc1ae86d9053a 0x28bc4eb8ccf1122)) (q (w 0x1ab442788470f76 0x163c27587bf12a2 0x38522c7c0ab0b22 0x29841ae47bf8032) (w 0x339e3158d1494c3 0x2c2e22289451615 0x345627585151ab1 0x2d7a6acc3ef1615))) (q (q (w 0x28bc4eb86d5199e 0x1ab44a888470d72 0x25425afc4eb0e02 0x281c6a5852316a2) (w 0x13ac4238845145e 0x35645af859f0d5a 0x163c05583bf1a2a 0x163e4a287be8157)) (q (w 0x16f23dfc2770c7d 0x15745544b518b4e 0x2ae0558e0a96bf 0x11fa667cc171275) (w 0x2a461b083651522 0x345622585291b39 0x163a68dc0ab1a35 0x1f4a6a5c55d0ac2))))) (q (q (q (q (w 0x31f4090879b09c6 0xd9c1b281cb1162 0x157424f89329ab3 0x211427489cb0a7e) (w 0xd8c3fb86ad0d6e 0x2c2c234805306ca 0x356468a85251b3a 0xefc0558917058e)) (q (w 0xefe68d85ff1292 0xefc44882c71419 0x245c356884f0f2e 0xce452440ab8156) (w 0x149c29489511122 0x2bcc50043bf89d6 0x1a643744a01825a 0x28361f683f10926))) (q (q (w 0x1c0c4a88b8f1291 0x1a9c35a4a498dfe 0x17d268aca4915e7 0x346e1638c290252) (w 0x253468d8d151265 0x149c2cb853f0156 0x3456055894d1492 0x24ba66bccd712a1)) (q (w 0x165a1dfc521077e 0x292468a83bf19ae 0xefe055894d058e 0x14fc6748dcf1851) (w 0xcd4141875499af 0x2fd40d1819f066e 0x22c40908359198e 0x2c1c61489330ac6)))) (q (q (q (w 0x219c3dd89b10eca 0x1bfc4a889b710da 0x250c468853f19ae 0x652141c3c50012) (w 0x21d429481cf011e 0xc9419b82af1122 0x2544029835906b6 0x253438189490dfe)) (q (w 0x5ac09e47558156 0x6740a4833717c2 0x90439b8753012a 0x250c46883c30e56) (w 0x2561e28009000e 0x85a0cec3351719 0x2f1c04a876f173a 0x1bd41668285033a))) (q (q (w 0x1c5463e8bf513ca 0x1d7c4e68a0713ae 0x1d543d887b30f6a 0x1c4a188d10242) (w 0x254435c87031292 0x1e055894d0dfe 0x25629481cb0b31 0x24bc54984671b95)) (q (w 0x24ca1e2c4eb0a0e 0x2f8417e83c50252 0x1a942d385d70412 0x302c49f86431276) (w 0x27344eb89e50dea 0xd643d887b3140e 0x22c404a8891066e 0x25444a486b9000e))))))) (q (q (q (q (q (q (w 0x245c14186ff0e06 0x1e055894d077e 0x1f9c4e58de319d1 0x24bc44880f30902) (w 0x165c27585210a52 0xefc48b8283000e 0x2ac4a6836106ca 0xa0e09489fe800f)) (q (w 0x83c47f82ff122e 0x24cc49f86450b9a 0xd9c1b186a70d4a 0x2ac06e894c877f) (w 0x1e7c5a28de2878b 0x1ad43538933077e 0xbe21dfc0ab129a 0xefc40f89b10252))) (q (q (w 0x1ad43538933058e 0x31521dfc0ab129a 0x25341df891705fe 0xefe1e2893f0156) (w 0x157c1e2ca011161 0x120629f836506c6 0x12042c785650789 0x24cc29f836506c6)) (q (w 0x1cb461443c59a96 0xbfc47f820f0252 0x352c49983c5122e 0x72c44843c58a7e) (w 0x308c5f088b1066e 0x2754499817b12a2 0x148c0b8895082f7 0x2754499417189d6)))) (q (q (q (w 0x5c449780f90f52 0x245c055894d06c6 0x165c2cf84eb02f6 0x252406e893f078a) (w 0x2ac4a68007077e 0x5c613a863e800f 0x2ac4a68dd9000d 0x5ee2368162800f)) (q (w 0x25343018dd10d69 0x17cc49f43bf8156 0xefc055894d0d4a 0xf1637f86b4877f) (w 0x120617f8481122d 0x1cb605586b51299 0x25343968a491b85 0x1cb61df88ff0156))) (q (q (w 0x1d4e055894d176e 0x224448b86b916ed 0x146417f8951125e 0x2c2c27485170a2a) (w 0x1c02987531292 0x1a4c34783bf11fe 0x1d4e055894d0e5a 0x1d4c20c84810b1d)) (q (w 0x23fc39686a71266 0x1c055894d077e 0x25245db86b4877f 0xefc22580ab129a) (w 0x36046f64481800e 0x252424087a1127e 0xefc1f6844b07e2 0x1e055894d000e))))) (q (q (q (q (w 0x28bc2da8c83122d 0xd8c1b28d970fea 0x131449784c31266 0x1e055894d000e) (w 0xd8c21d812914f5 0x199a055c007126e 0xcc416d43bf906a 0xece4d883b28903)) (q (w 0x58c071839913f5 0x1be429f813d0966 0x1e7c4d8874b10da 0x119c26086a705f2) (w 0x1cb651186f88b1f 0x163c08b84b70a7e 0x60449784c108ce 0x190c17f8917058e))) (q (q (w 0x17dc47f893b1b12 0x10ec2f5893f0c06 0x24dc4a28dc912a2 0x2ac49986a7000e) (w 0x6062da8dc28157 0x163e227808f0189 0x1adc2fe8ccf12a1 0x2a5c192883b0d1a)) (q (w 0x3e42da8a910fce 0x16d61b38365058e 0x2544346c34714e9 0x25423a9c4eb09f6) (w 0x1d56192834717c2 0x24fc503894b1b11 0x36fc35c8d0b0fce 0xe123d0c007126e)))) (q (q (q (w 0x1a5c34d85b910b2 0x25443158575182e 0x350c3a987550f42 0x2ac4a485b5122e) (w 0x1b244978b171122 0x24dc1b08dd51266 0x4022dac07d000e 0x50c19b8ced0e82)) (q (w 0x1d34663835906b6 0xc4a188d10f76 0x375c49f40038012 0x1ae443685f30dea) (w 0xc046a186fd12a2 0x1c49b82250b6a 0x2605589491baa 0x281c41585f3194d))) (q (q (w 0xcd414f87e70e56 0x331c1ac835b1b7e 0xb6400487bb0006 0x1bf44a886b90602) (w 0x250c46883c30b6a 0x1c49b80ab1292 0x3842001c07d044a 0x245c35c82c70662)) (q (w 0x1b2437e82ff12a2 0x3754499836706ca 0x2ac4a4800311fe 0x1d3407c81428013) (w 0x2449781810fe2 0x23fc6e1800311fe 0x82417b43c38006 0xb1c53981e50472)))))) (q (q (q (q (q (w 0x21d415f82ff122e 0x1e5c1e1806d00f6 0x24bc0c087f11362 0x252400188ff0012) (w 0x376c42140038156 0x1eec4d88a2f140e 0x1ab44278847108a 0x1c49b8a5f06c2)) (q (w 0x261138003129a 0x2ae341841b0cf5 0x24bc1628e0904fd 0x606001894d0012) (w 0x89e1b383651c35 0x89c4a8833f03e9 0x24bc0c08c6b04fe 0x7d6001894d0012))) (q (q (w 0x9fe00186ad1299 0xf0e4a188d11945 0x38a4448832918f6 0xb8c1ac835b04b2) (w 0x1a6c004892f0cbe 0x38046ff84eb06aa 0x253400389370c0a 0x63a171c69b0006)) (q (w 0x89c4a843558112 0x9fc42787bb05c6 0x281c4e6818103ea 0x606001894d1bd2) (w 0x33ec0018de91299 0x38462181171162 0x31ac0c0835f05a6 0x119c003893700a6)))) (q (q (q (w 0x2532029c009125e 0x388c02980031bbe 0x24dc0b08003129a 0x14c47014007800e) (w 0x1ae44a88dfd1122 0x1fdc35b8009125e 0x1c48b86ad109e 0x25347058003129a)) (q (w 0x7942e040038006 0x2632b867a800f 0x12da029c3a30965 0x1b8c29d416188da) (w 0x7d63808a748303 0x15b2113c5230925 0x13ac377427f879a 0x16d6198835885c7))) (q (q (w 0xbea3a0c0f913c5 0x743ef475393f2 0x1d564af80190026 0x12d425b839f1a71) (w 0xa3c32d47a18d52 0x195415a867a8fef 0x387a40fc6f1166a 0x1aa4045482b88b6)) (q (w 0xf1a421c5d70bb2 0x1ad242cc3e909a2 0x1141014875898a 0x22c62dc826f1123) (w 0x29d437486970b76 0x34ea468c6fd0c56 0x34224a1c4fb0d72 0x1c7a500c255166a))))) (q (q (q (q (w 0x2f4a524c0ed01fe 0x3443c84a5f89f6 0x145c2368b5e8f23 0x2a462ff899494f7) (w 0x27e417c4b0b8bde 0x2d7e4e589cd0252 0x3e4451853112c1 0xb9c1384b7781e2)) (q (w 0x26c43f84b8d81aa 0x20fe41f82dc973b 0x272c17d80590945 0x4bc42788451362) (w 0x308e2a48abc976f 0x26c45a28c4390da 0x7642404c558f3e 0x28644df448183aa))) (q (q (w 0x303e2ab8c0f0942 0x31ae2818337163d 0x2322641c60311e1 0x341c09e4ca38c06) (w 0x333e2f988e6994f 0x60e0618183017d 0x1282607c123181d 0x36a417b4a4b9496)) (q (w 0x33a60ec81d719af 0x7ec67dc62b1afd 0x17bc47188e71a0f 0x23242ff88f10bf2) (w 0x335c47a4d098c0a 0x335e0ec81d70dfe 0x149c685c2010709 0x18ac43a85bb0b72)))) (q (q (q (w 0x238c35285a714ea 0x180c2fe88e711e2 0x335c17f88c90be6 0x238a66bcd0911ea) (w 0x17f447388f119f6 0x335c17585f30c06 0x342447a82ff1192 0x342609482fa99af)) (q (w 0x232268ac6a5199d 0xe12667c2ff199e 0x194c59685b90026 0x23c4444862b0aea) (w 0x1d2c0a1860301e6 0x36242d388eb0f3e 0x1f446b8cd711be 0x346e0ff8be49113))) (q (q (w 0x2e14454888905ed 0x236c6a186c900fa 0xbfc46481d903ae 0x22266678cd711be) (w 0xbec3cf874b0e49 0x7640eb88890252 0x23d2444c2ff1192 0x222644488a999d2)) (q (w 0x2cba667c6ad11e9 0xbfc6514cd78402 0x211466786fd11e2 0x7640eb82f7139a) (w 0x275464148899112 0x2322651c2ff1192 0x1bd2667c2ff0be6 0x1ae417b8ce99622)))))))) (q (q (q (q (q (q (q (w 0x222447c81d903ae 0x333c4738d890c86 0x232465188df1a86 0xe12651c49d05fe) (w 0xe2c5ff4ccf87ee 0x23243818c8297ff 0x116c3e94d3985fe 0x21d20edc1db03b2)) (q (w 0x1ae40ed88d71a2a 0xbfc464888911f2 0x236c09482fb0f36 0x34e40ec81d71946) (w 0x7640eb8d0883b7 0x7640eb8b129a13 0x152444488f90d72 0x76c46f8ca311b6))) (q (q (w 0x4a462a8d0883b7 0x76e0ed88a89113 0xe1262ac4fb1405 0x10f42be4ca38c5a) (w 0x345e10d8d169a2b 0x210a69cc1170979 0x22a69dc5d9082e 0x35662eb8d4b883e)) (q (w 0x76c4668a8d0901 0x12043cd8d948903 0x28b46844d9583ae 0x76c46681d514e6) (w 0xffc13b863c9a13 0x10de27c84369b3b 0x23344e681d71665 0x2ef44664da183b6)))) (q (q (q (w 0x2dac3c74bbd83b6 0x23340eb8bbd16d7 0x14ac3764da583b6 0x38c5b582e09b6f) (w 0x1a4c3768495064a 0x131429188750d1e 0x23340ea81d70dfe 0x23e468488d703b6)) (q (w 0x122c6c04b6b9b2a 0x2dac44488de9a13 0x237e34c84989113 0x1e6a5b5c9b11665) (w 0x7640eb82f71482 0x7560ed88cd03aa 0x22a26cac2b3173d 0x10642d048899112))) (q (q (w 0x297652e82da9153 0x2bda6dfc3e10a21 0x101665f84050d0a 0x75c37e8b7b11f1) (w 0x1b240ed88cd03b2 0x222446d8da511ae 0x3032641cc8316f7 0x2fb425985d50436)) (q (w 0x169c26084670d4e 0x1ae44fd88f8981b 0x75c0ea8b1301c6 0xe7c29f88eb03b2) (w 0x75644488db0732 0x23e44fd80e30279 0x1e6c3cf84810e96 0x75425b81171666))))) (q (q (q (q (w 0x239c606839f0732 0x75c2fb85eb11c6 0x1a9c0ed88cd11d6 0x13042338b7b11e2) (w 0x320c464888911b6 0x7666d0878e83ab 0x7640ea8bbd11ad 0x1a0c20d865c83ab)) (q (w 0x36a459941d98cf6 0x23340ea88f503ae 0x1141c241d583b6 0x18c4225868283af) (w 0x12062938c1c83b7 0x222623384bf1095 0x20540a882d70d45 0xd9c2d248c99672))) (q (q (w 0x16961ff87be86cf 0x35f23dfc4671021 0xfbc50648118d4a 0x51e3538146919b) (w 0x216246bc6a51b59 0x146c40c48598c16 0x236e2828d509033 0xa32471c0151ae1)) (q (w 0xaa45e8428d87a6 0x176434885dc91cf 0x17762358d128bb3 0x2612475c50519bd) (w 0x652478c5f10bf6 0xf1a47ac3f507f2 0x31da47cc4ed09f2 0x1a324fdc1d501de)))) (q (q (q (w 0x1a64713468d8a56 0x14c437686f11972 0x347a506c10d068e 0x1146a64b7b803a) (w 0x32e437886990932 0x14c40868347150a 0x2f463028d72977b 0xb7a606cd9d0331)) (q (w 0x72c0b34c1d83d6 0x81c0cb8199001e 0x147c5424167807a 0xfdc3784c778d86) (w 0x27344e587529907 0x4fc4f78d968ea7 0x4a403e8cdf8722 0x347e1fa81d69a27))) (q (q (w 0x4742514d518b76 0x166a6b8c39108c6 0x27bc4dc4d738992 0x4a450d49ef827a) (w 0xac41e187889437 0xc2c17b43c383aa 0x10ec30e89d88f13 0x35f6094813e93b3)) (q (w 0x1bc2664c9891991 0x12821a2c633068a 0xe442514d9d823a 0x33d60878cf49b43) (w 0x28bc28283e708f5 0xe1c24c43e793ae 0x36a62ff89a89b4b 0x370e2ff85f91315)))))) (q (q (q (q (q (w 0x22026e4c5ef1331 0x22126e5c43b087a 0x2af2437c86f0a06 0x25da6e7c12d0aae) (w 0x190c14d4dd18bf2 0x22a6454859a9ba7 0x16726eac52b0ddd 0x362a6ecc44b0a52)) (q (w 0x12fc1134d8b8d0a 0x2b0656086ac9bbf 0xd5a6f1c3350da9 0x1e82678c2c719e2) (w 0x6c00785630262 0x379e0e681be9bcb 0x29e26f5c4e30de9 0x37b60ea85510aaa))) (q (q (w 0x217c6f7c7bb06ad 0x37f616489c69beb 0x37fe22684470025 0x15da700c69d0931) (w 0x1ad2701c57b07c2 0x2ff2705c6a70dfa 0x7543864bfd83aa 0x2e0ea800a8e1b)) (q (w 0x2702388c1d50e21 0x75438f49c183aa 0x2da60ea8b688e3f 0x2ac238dc1d50e35) (w 0x7543c04ab183aa 0x2f1e0ea8bc68f03 0x1caa393c1d50e4d 0x754120472b83aa)))) (q (q (q (w 0x32be0ea8cae8483 0x29e2681c1d51a05 0x7546764a7983aa 0x1eae0ea87aa99db) (w 0x319265bc1d5196d 0x7546604c6583aa 0x2e860ea8ba09983 0x20fa6aac1d51aa9)) (q (w 0x754524483f83aa 0x29262168a7883ab 0x38462a78aa71591 0x385638d8771042d) (w 0x36fc3ffc7830ffd 0x684028871e9c2f 0x3ec0b580eb033e 0x67c02881a081d7))) (q (q (w 0x36fc07681d50292 0x1df43ab87fd01d6 0x15ec7018409078e 0x1ec43af860d0aee) (w 0x2ac2075c7b91476 0xc07540fb8e36 0x1bdc3608e1106b2 0x153c37c89b71546)) (q (w 0x52607c8ac881d7 0x3ac0b5ccfd10d9 0x7c438d876a81d7 0x2ac43a88cb28343) (w 0x27ba0eac71b16d2 0x6440347578252 0x1d7e4be801d0026 0x2cca659c71f078d))))) (q (q (q (q (w 0x33a6109864d19d2 0x6ae0cb81ab0331 0x14da641c3f51905 0x33f637586f10d86) (w 0x3e46dfc0f11129 0x9dc13a81989c23 0x2eee0ef8bba9c33 0x1ff42854e1b8bb2)) (q (w 0xe8c25a450b8efa 0xac0d04e1f8f42 0x27ba015c2db05ba 0x9341a541a18246) (w 0xe7c2ed49ef8486 0x3896354821d1c47 0x389e2a385410f9d 0x3872715c2810ca1))) (q (q (w 0xdcc6594e1d865e 0x38be0eb85ba9c5b 0x18144874e318b72 0x184c1e78e309c67) (w 0x8242eb4e318c2e 0x38de030808a9c6b 0x175271cc38b0bb1 0x185471dc5d700d2)) (q (w 0xe7c6e64e3d8c2e 0xf3c2f18cc89b9b 0x2cca1e7c3d907aa 0x1ae44f243d5841e) (w 0x184c30c86ea87b3 0x26dc2a98bfc9c7f 0x1d3409f4e418dea 0x2a4c23380529c87)))) (q (q (q (w 0x188453c4e458d4e 0xbe01782e09c8f 0x2282724c1290949 0xe12725c9a51c52) (w 0x1a2c6cb4e4d8086 0x22442dc4e4f85f6 0x184c12488918b76 0xc941794e518c2e)) (q (w 0x1c0c22886789ca7 0x184c30a881112fa 0x38cc4d04e558c2e 0x92416082c31caa) (w 0x18c5294249849e 0x4a468642c180ce 0x37742524d0d8a92 0x101c6594e338a92))) (q (q (w 0x262452b85ba880f 0x185c3098253049e 0x21144d880a494af 0x317c6cb40a5909e) (w 0x213c4d881291cab 0x22a72bc8451396 0x8c42eb4e598986 0x185465889a10d4a)) (q (w 0x377a124c2490c2e 0x119c6dc4cb188ce 0xcc47254ddf8a46 0x184c30c8325065e) (w 0x396e07c8c389c97 0x185c30982350b75 0xf3e1248993079e 0x3976193832d0f01))))))) (q (q (q (q (q (q (w 0x272c50389bf1359 0x398660e8d549cbf 0x46c10989cd151a 0x1ec43d98327065a) (w 0xd6c0a489d314d6 0x264c14e89450c12 0x262407c82c70492 0x8d417f85bb124e)) (q (w 0x8b2304c6170c26 0x9c406a897d128e 0x1efc35181470a7e 0x25bc46086a708ce) (w 0x45c09481211476 0x392c1ab8cf10f72 0x185c1298619124e 0x18244af82ff053a))) (q (q (w 0x38c21e7c3cf1342 0x264a304c96f08ce 0xf3c48782490be6 0xf3e19a8a788493) (w 0x13cc36848c18656 0x48c4e249478d76 0x28960348a249cc7 0xe8a419c7811065)) (q (w 0x184c2dd4e6580d2 0x17b44c94e678c2e 0x175c71e8b3a9cd3 0x2db44ce4e3d8d4a) (w 0x184c30a82490cf6 0x28c63538a309cd7 0x228407989e312de 0x25f4291852b12be)))) (q (q (q (w 0x1ee438a8a3b1cd6 0x38fc19283590f6a 0x186430986e909d6 0x185471e48a1934a) (w 0xa0a127c617049e 0x1b244b74e3d957e 0xcc45b38e3d12be 0x228645082ff124e)) (q (w 0x93e487824f1cd1 0x92433d899d1142 0x264a124c6130c2a 0x185c30a88110bd6) (w 0x214437c4613933a 0x15240948ddd13f2 0x25f437e86129143 0x29e2309c2490dfe))) (q (q (w 0x3240154e3f8552 0xb1c1ea82dd05f2 0x2ccc0ce8c0b042a 0x1e5c4d886b90662) (w 0xf6443289d710da 0xf561048b328193 0x17dc4ce4e698bae 0x2c4a735c97d0e06)) (q (w 0x377471989f90b96 0x38ce09488a10a92 0x350a515c43b1455 0x1ae417f890f1c66) (w 0x20444c98613134a 0x38ca736c6170c2a 0x20444c98e6f8d72 0x184c4d286150c2e))))) (q (q (q (q (w 0x2e3450e8be09ce3 0x25bc23386a304a6 0xcc45b3895f1ce2 0x18642d58e6d124e) (w 0x185c4d286b30d5e 0x1822129c2490c26 0x186417286a31c66 0x269435c82490d5e)) (q (w 0x185440889930c26 0x94c4c48e670c2e 0xcc41638ac68c13 0x399c0f28609124e) (w 0x184c4d282531312 0x1826064899284a7 0x186612482531cd5 0x1c0c4ce82ff049d))) (q (q (w 0x93e124825312fa 0x394411785d70c11 0x2624733824f124e 0x25f4381899d0c32) (w 0x184c4d286af04a6 0x251430b86150492 0x93e16282f68493 0x2142129c71706b9)) (q (w 0x26dc4fa860993f2 0x2e5a30ac1290c27 0x2db230bc6d11722 0x37d460546199606) (w 0x25161ba847e90a3 0x4f24afc5491c91 0xb3417b496f8236 0x152c32586f292fb)))) (q (q (q (w 0x3e41ba8c389327 0x158c25f8598933b 0x13cc68249a58a4a 0x208a581c375143b) (w 0x1f742214b8d8e4e 0x92430289a08887 0x392c1ac47dd921e 0x262452b8e31124e)) (q (w 0x1c43888786921f 0x243a493c2b100ee 0x1ab442787bb0bf2 0x9263ee82491342) (w 0x1b423eec2850f01 0x8345b4490f8a0a 0x49c38f420d978e 0xaa41ab4989823a))) (q (q (w 0xdc455049a1866a 0x2e46281857694af 0x393a682c4f90af9 0x37d6094804f009a) (w 0x38c610b872b0ed9 0x2a2a724c45b07cd 0x13ac3744a8b8216 0x393e10482fc9c97)) (q (w 0x2932728c40914f1 0x1c045594a4d89fe 0x1c042958bda9567 0x127c2078a4297b7) (w 0x40c070440f8aaa 0x39ae31286d29ccf 0x1bca736c06f027d 0x1a32738c6ef0d6e)))))) (q (q (q (q (q (w 0x1af4369468d8e02 0x128c1d5813e8d7b 0xbf21d5c45b08fe 0xe341e34e738b96) (w 0xcb40f482e09ceb 0x39ae19a8e6a9cef 0x32ca35ec32b0d79 0x20ea659c377071a)) (q (w 0x183c41d4e79861a 0xcb41704e7b8c22 0x1afc1e341e783ce 0x39fe04c806a9cfb) (w 0x143c3fe838d0ef9 0x1e8c1b3450f87ca 0x141427987ce86cf 0x25dc295889a8efb))) (q (q (w 0x3a0631585c08ffb 0x32ce1b983931965 0x3142741c6970b71 0x18e4101412b8256) (w 0x248c5098d8098a3 0x92412a4e859242 0x20de124883684ab 0x2cd2591c2491645)) (q (w 0x9241a14b358492 0x2c661248b188687 0x2dba210c2490841 0x92458d4b6f8492) (w 0x4e12480129637 0x7200cc2490031 0x92437d401d8492 0x348e1248d228df7)))) (q (q (q (w 0x357a690c2491a41 0x92440f4d5f8492 0x28061248a00903f 0x2dea6ffc2491bfd) (w 0x92470d4b7b8492 0x9261248bba9c37 0x20225ddc2cd1cf1 0x743f04e798026)) (q (w 0x7400c88009d0f 0xe2c2514e898026 0x2ede1638bb69d17 0x39e2746ca2f172d) (w 0x16ea73cc01d0032 0x1f62747c1f70c5e 0x11a748c013003a 0xcc436c40478112))) (q (q (w 0x3a4e34382da8db3 0x3a1e00980191d0d 0xb6c015825706ad 0xc9c1968ab084af) (w 0x3a5619b888c85b7 0x1b5274bc0f9123d 0xe4c2514e939d26 0x3a6e6d089849d33)) (q (w 0x248274ec0f91251 0x23c31e4e9f81f2 0x3a860cc86ef011a 0x2d42097c12f1d31) (w 0xaec12a4e9983f6 0x4a41d54ea3856a 0x3a9e0918dc49d4b 0x64c046814f04a9))))) (q (q (q (q (w 0x7a754cb350332 0x3aae009801d0032 0x3a42137c26f0de1 0x305412a4e918032) (w 0x3444044c15966a 0x28bc4e58ea49d5b 0x213c42388450e9a 0x38b61bb8e2c9d4b)) (q (w 0x3abe07480f70e3d 0x192437a4eb188fe 0x1c04222859c9d67 0x3ade64d83569d6b) (w 0x3ae66b1862b1d05 0x176a12fc25f03e1 0x2e6c2eb4d599ab2 0x3af607988a49d77))) (q (q (w 0x36da75fc0f31131 0x375c4914db78dfe 0x2f925d5cbab0de6 0x19542eb4dd783ee) (w 0x3b0e28c88409d83 0x3b16223844d1081 0x116c23f820513c5 0x1c0422885a09d8f)) (q (w 0x1b0c2b28d0e9d93 0x3b2e2b288409a1f 0x2acc3808d0f1ae5 0x343e0e589ab068e) (w 0x3ad26b9c5e5132d 0x195c33f4ecd8aca 0x3b3e58d86e7056a 0x3b462a48ddd1371)))) (q (q (q (w 0x2d141d54ed38252 0x1e7c517874b0757 0x1c046b14ed58f36 0x3b6631c82549daf) (w 0x16ea76dc28b0389 0x1eec41c4edd999e 0x1bd432185d69073 0x3ac675883c69dbf)) (q (w 0x3852770ceaf078d 0x4bc37a80770c92 0x1d344e58a07027e 0x3b8e09487f10fce) (w 0x3b1a721ce430ff5 0x1a1c7714ee581e6 0x4a462982f905fa 0x333a771c7f11362))) (q (q (w 0x10e2de85bb0086 0x1b041668d6119a9 0x201c024871a999f 0x3b9e27d8ba49ac3) (w 0x391a774c38b1b2d 0x306c6ac4e478c3e 0x1464294801c9dd7 0x3bbe14286f49ddb)) (q (w 0x343a459c2111165 0x1ca40a04d0f8a56 0x3bce03d82af1de3 0x185277ac2a306b5) (w 0x4a449e4ef78a7e 0x3bee2aa8e2c9df3 0xe1277ec3851631 0x16ec1f68eff83fa))))))))) (q (q (q (q (q (q (q (q (w 0x3c0637486970b72 0x8241c58bed1125 0x26c44e582fd1b2e 0x224e09487f10fce) (w 0x3b0a767c4451d9d 0x9247604ec38a52 0x1a5c3628f0384aa 0x145c2938e789e0b)) (q (w 0x15541c68b4c9e0f 0x3c26038813e969b 0x28b41414f0b824e 0x190c2ec4a2d9392) (w 0x3c3e3308d5c9e1b 0x3c463dd879704ad 0x21b2789c26d0c7d 0x11cc46b4f159e22))) (q (q (w 0x3c663238a789e2f 0x3c6e28284f314f1 0x21025c6cb8d0c4d 0xabc1294f1d888a) (w 0x112c2d04f1f80f6 0x1c5e38b83589e43 0x6425cacb950fe1 0x1a946ac4f2382a2)) (q (w 0x3c9e1c58f0c9e4b 0x128a794c2af06b5 0x387423f847d0a1e 0x1e7c5468a2f168a) (w 0xb1c22d82f90f36 0xae415982548a1f 0x17d62fa89b89e57 0x2102796c5571189)))) (q (q (q (w 0x143a797c5170a4e 0x1a5c502450f8aa2 0x22799ced71e63 0x3cd61a08b351d46) (w 0x3cd46738ea30155 0x155c0d040ab8c56 0x11142258b7a8343 0x3ccc4298eb90d86)) (q (w 0xb1c2fa4b7b9dae 0xdc45a845f58252 0x2cd437d4f3583ca 0xd2c3764f379a2e) (w 0x6412684210d86 0xe745cd829700ce 0x8bc5f685d71e4a 0x36042de86390c6e))) (q (q (w 0x11fc23e837109d6 0x169c352845b093a 0x1086091813c8697 0x3ce60ee8a0511e5) (w 0x3cee20e84170b39 0x1964211842714a5 0x352e6a58d309e7b 0x2fb2721ce431371)) (q (w 0x38b279fc38b0412 0x190c4084e2d86c2 0xf601e8bd89e83 0x65a5ecc6c30dd9) (w 0x17ac4884f43834a 0x3d1e2f589289e8b 0x16f27a4c6530cf1 0x269a628c5b918a2))))) (q (q (q (q (w 0x176a7a5c98d0bee 0x28144724f4d80ca 0x7740f188cb0bf6 0x13ac34b8b429e9f) (w 0x2d0e3158a75182e 0x176a7a8c5eb134d 0x3d3c4794f539d76 0x2722300c601044a)) (q (w 0x2a8212fca7304be 0xb822d8ca6d0b62 0x17a44c24f4f97d2 0x17cc4cb45e99316) (w 0x3d5e30189a69eab 0x29b27acc5eb132d 0x16c279acaa11e6a 0xafc34145b181f2))) (q (q (w 0x3d7631886829eb7 0x9526d1c4eb1b45 0xadc5cf4f5f8c66 0x3d86144867a973f) (w 0x3d8e4bb85e712f1 0x3d827b2c6570cf1 0x29645534f61852a 0x169c6a88d809ecf)) (q (w 0x3da600682029aa3 0x3bea793c2091e4d 0x116c251849f024e 0x17cc4c24efb9966) (w 0x16247a48f069ed7 0x320c0eb4f498dce 0x305c34b85b90b76 0x25e27b6c62b0dfa)))) (q (q (q (w 0x1c6c16d4f6f8be6 0x3c663248f189ee3 0x3b627b9c27b14f1 0x14cc3744ed98d8a) (w 0x1bc0a04f758c6e 0x3dde03e8bf080df 0x215a7bcc00d1a95 0x3b64378485787e2)) (q (w 0x1ba276ccb350dda 0x180c4bf485790ae 0x31461c28c509ef7 0x9bc5f24f7d801a) (w 0x17cc4ca426f8c72 0xb1c70e4f7f8c06 0x3e0e2f5890a9f03 0x3b627c2c2a305b5))) (q (q (w 0x3d9c5644f878a56 0x37c27284729ecf 0x13967b3835681bf 0x319a7c4c2c7159d) (w 0x12fc6ef4c67807e 0x76e38081da9bbf 0x3ce24d2c1cb1349 0xd944e04f3983c6)) (q (w 0x27062608e4486cb 0x3a125fdc6a917f5 0xd8c6594e458d96 0x32ce3058e4686c7) (w 0x2ef2723c7011d9d 0x1f46be4a0d941a 0x17b62f6897e977b 0x18ac7b682eb1afd)))))) (q (q (q (q (q (w 0x3a1651789449afb 0xd8c4c38bed1321 0x365c104847f0716 0x272c4a282fd0256) (w 0x1d0c2a88a2f139a 0x2ef46898e430e8a 0xd8e22d807d0252 0xd8c48385490ead)) (q (w 0x344e1ba8ec68eaf 0x11d46898d7d1211 0x111c7484d7d86c6 0x1bc42ce86371c87) (w 0x3b3e1a3852b18ee 0x1d0c5f689cd1c9d 0x22345b989e30716 0x14fc43881cd1d9e))) (q (q (w 0x251449e8ef31212 0x23fc22d8ee30252 0x22b43ab86ff0b86 0xd8c6be89111416) (w 0x242c1c887a88eaf 0xd8e18083630eae 0x1bb437886c51ebd 0x183c3ea4757966a)) (q (w 0xa0c28789b10c22 0xc22d82c70bea 0x50a287c1291da2 0xad434145f580f6) (w 0x3d6a3eacf010f53 0x16040e24d7d88a2 0x306c03382971b2a 0x27c7928bed0bae)))) (q (q (q (w 0x7342d386a50436 0x3d2440f8b7a9dc7 0x3c0637f88cf01ba 0x116c66f83b708fd) (w 0x3c047b64cdf8252 0x24843658a131252 0x3c0432f834a9e03 0x224c37f8cdf1246)) (q (w 0x684490891f115e 0x1b2c2878d131da6 0xbfc1b1845b08ea 0x155c54341a186c6) (w 0xd8e2af8eca8697 0x1bba287c6970ddd 0x224e27583711d06 0x260266fc6cb1a1d))) (q (q (w 0x3bec7634d0f9da6 0x1d0c4e689cb18a6 0x267c77c855113c6 0x2c6a0d0c1a1129a) (w 0x112c64186790caa 0x35fc2dc8201070a 0x344e31587010b4e 0x265c741c5e51319)) (q (w 0x1cce39987429d8f 0xd62765c24d1401 0x195c12a4ef99ece 0x1e603c8ef09df7) (w 0x3c064bb85e512f1 0x11d437e8f6d01ba 0x3afc48383471ef6 0x127418084c71da6))))) (q (q (q (q (w 0x26127a4c1a108ea 0x17944844f5b8bfa 0x244a7b3c90b1ebf 0xc1a7c5c98d0bfa) (w 0x3cc4454f499e92 0x11043878f289117 0x1b1413981668883 0x59e63b86f11972)) (q (w 0x1bfc2958321068e 0x1c3c0798a948e1f 0x3cc4464a9581c6 0x38c3878a951f1b) (w 0x1c3e1808f490342 0x2fda54ac1cb0b39 0x3e3e32c85d70412 0x6400e8d251a61))) (q (q (w 0x3496094807d1f1e 0x3dfa7c7c4470b39 0x1a6434b8c771a4a 0xc8637f83210d1e) (w 0x22b429f81cd1d9d 0x3bcc505893d10e2 0x3e1c09483211222 0x1bc40ee82010c6e)) (q (w 0x14ac34683471972 0x344c3cc43218dfe 0x11d407985f3113a 0x38c1908f8d1116) (w 0x1c3c1808f490342 0x1a363248a668643 0xd1c29581671509 0x66401e8dd482cf)))) (q (q (q (w 0x1c041a3852b181a 0xab403c403d82ce 0x73c46288830246 0x1c044d3803d0396) (w 0x3d240d080e302ce 0xf618083211226 0x3af20b3cedb14a5 0xf619081a1007a)) (q (w 0x1c3e0e583630b39 0x11d41808d131ea9 0x3d2401e891311ee 0x111c420403d8642) (w 0x244c01e8f568f33 0x180c489403d8642 0x37d40a04321934e 0x1ed44e689cb0e2a))) (q (q (w 0xecc6a94c0d8f62 0x1bf406e43b38c9a 0x179474e89231a27 0x3a5a692c1a10bee) (w 0x384a6fac1a11da6 0x11443fd88730e9a 0x19541c587311b2e 0x1d5c15a86b11a2e)) (q (w 0x17dc2f28e9d1246 0x14ac22d8e9f1a4a 0xf409488cf0f8a 0x68407c8df50dfe) (w 0x3a7450987d49a4b 0x16ac29584750d96 0x1bfc3e288cf1f0e 0x22bc77188728fab))))))) (q (q (q (q (q (q (w 0x248c5058ef301ba 0x34947c387d50bd6 0x127407c88cf0252 0x1f146fa86ff007a) (w 0x179449047d58342 0xf417f87d49a4b 0x1f562f28976807b 0x25da6fac5e51315)) (q (w 0x3b6e4bf8ecf8bee 0x3d2615482a30f01 0x343a7c8c0f90341 0x18c440f4d0f807a) (w 0x2a343d882569f27 0xb6c599879b139a 0x3e5638d82c71c2a 0x3e4601e8f911255))) (q (q (w 0x166444183f30f31 0x6640a884c91de6 0x337c0e589a70326 0x282c49e88c50a7e) (w 0x3af41a3852b0252 0x6840718475093a 0xf67c88d0f007a 0x242a0d0c2a50f55)) (q (w 0x1e6647889090bc6 0x116c550889308f9 0xf43568847145e 0x18142fc89089127) (w 0x35ea49ec03d11e3 0x18044654cdf8c0a 0x29479386f88c03 0x281c4e5854915ee)))) (q (q (q (w 0x368c37740a5908a 0xfb41c24d0f8c56 0x87c23b867d1af7 0x1b1412a86551d82) (w 0x346c1758d0f0d1e 0x16e41b880450606 0x116c23a85a71afe 0x18ac01e86010d56)) (q (w 0xc0e01e8bd1127a 0xcbc5508bc305c1 0x1ab4427879701fa 0xf41818cde927b) (w 0x2f0e3478ec08607 0x35fa6d1c605120d 0x292458c5a71162 0x25e27c8c6ad08b6))) (q (q (w 0x29448f4a6594ca 0x24d42d8803c9f2f 0x26c414145b1807a 0x2484356884f1f33) (w 0x26122d8c03d0b62 0x9ec7ca4f9b8bde 0x25ec44c8a01176e 0x28bc23d84eb014a)) (q (w 0xc07680ff108e 0x116c550893d0d5a 0x375c2e185ab044a 0x3ce431585b906e2) (w 0xf418185a70cbe 0x24f47cb86ac927b 0x24f601e85b108b6 0x3ce4315852b103d))))) (q (q (q (q (w 0xe127cac7010cbe 0x1c047ca8b7b0a4e 0x35fc2dc81fd127a 0x18ac18184750b4e) (w 0x794740493d8b62 0xc941b882e116f7 0x18ac22d889308fe 0x211c517884f0f2e)) (q (w 0x3852449c03d0d5a 0x2ccc37c85c9050a 0x152457b89f300ae 0xc181822508b6) (w 0x281c4e5884f1362 0x15e01e86ad108a 0x2edc1098f711e21 0x25e44bd8b33058e))) (q (q (w 0x224c07680ff00ae 0x1ab4001884f1362 0x16ac181822508b6 0x15e01e893d0b62) (w 0x24f407fc5ef1245 0x95a02bc057007a 0x1e5c3dd82c7176e 0x2d0c19286ad109e)) (q (w 0x224c42380ed145e 0xf422d86ad0006 0x16c42d58303044a 0x24f407f80570e02) (w 0x3e4401e4057807a 0x2992076c03d1ba2 0x3b601e80ed1da6 0xd1c5508ed31d7d)))) (q (q (q (w 0x3a0434b83711a1e 0x116c07681fb140a 0x3b602b8303007a 0x95e58d8c6304a9) (w 0x16c647285e311d1 0x386a2f1c5f91f35 0x224e12686551dd2 0x24f601e8ea50d59)) (q (w 0xf42b785f90ff9 0x2f6c4454a6581e6 0x95a445c0e303ba 0x116c53283451126) (w 0x1ab442289cb0e02 0x24f4445803d0606 0xf42f1805701da 0x224e2fc88e49117))) (q (q (w 0x6400e801306dd 0x149c34b8c171c8e 0x3ce47998a050a2e 0x3b4380888b03f6) (w 0x15e181865f00ae 0x1bb2076c9010bd1 0x370c01e45e98d2e 0x17fc494488b80ae)) (q (w 0xf479a888a9203 0xf402b890101f2 0x24f601e80571616 0x24f401e8a571d31) (w 0x254a52bc3031116 0x4a407988a3068e 0x222c49e80e303f6 0x26c42ff830300ae)))))) (q (q (q (q (q (w 0xf452b86ad109e 0x15e01e80571616 0xc0e210812313e1 0x4f2445c5fd12ed) (w 0x1a34558493d93e2 0x118c08e893c8d1b 0xc9c196868c927b 0x254e4e1813c8d1b)) (q (w 0x39dc17081eb107d 0x1a367c2868c907f 0x131a4e1c6ff10e9 0x344c31588d11a12) (w 0x27c443a8d5093e3 0x1a9437e862b11a2 0x146c2968e9093e3 0x4142358a8894af))) (q (q (w 0x2bde4d9813c94cb 0x126a5a1c6550d01 0xe0c3bf80418082 0x1016202857a976f) (w 0x2f6e1ac8f8506b5 0x318e044810b0331 0x343e28b85270ea9 0x2840e284190185)) (q (w 0x386e14582549aa3 0x1d0c3a689cb1885 0x391e35289c29887 0x1dfa73bca510aed) (w 0x2252752c5a703fa 0x2d0a75fc5230a56 0x1c043ab82bf08a2 0xca41998ab09dd3)))) (q (q (q (w 0x3cd61f683869e23 0x1ab43218e391cad 0x393c0948a071bd6 0x37a471cc129139a) (w 0x1d4c7938a4a9c9f 0x414404475392be 0x292e0828ab692bf 0x54e094815313c5)) (q (w 0x1d4a55bcebb17d9 0x152409489cb140e 0x34064d88d008ea7 0x247c09e87530e85) (w 0x24ac48d86a51386 0x15c727812902a6 0x15244df80a482a7 0x3e22052c845140e))) (q (q (w 0x3b7a75dc32d0552 0x3dc634786970d6e 0x22a7c2cea303b5 0x176c2eb841f0032) (w 0x1b0c24c824906fa 0x169c34786990d8a 0x3e561578a609f23 0x383a7cbc1cd1c1d)) (q (w 0x741b44e0f839e 0xe0c1be83db0032 0x741b684989f37 0xf6c00c80131a42) (w 0x237e1c388de9f3b 0x3e7e03883931389 0x2582190ccdf0641 0x24044954fa18bfe))))) (q (q (q (q (w 0x1be093806e9f47 0x2f727d2c1271f3d 0x3e9e29886c308d2 0x1c3a7d4c1291845) (w 0x341d04f1d9e3a 0x1cc47008417070e 0xad476086310c56 0x1cc630189068743)) (q (w 0x3a2a4efc9df12c1 0x25dc37a8bed0d0a 0x3582745c5f70cc6 0xc9416d8c631496) (w 0x33c26b0c1c912f6 0x9ec10d8d611d16 0x3bcc43d81c91d52 0xc07380f501c6))) (q (q (w 0x3c444c853111c2 0x26c44368dcf1172 0x4a44ff879f168a 0x25fc0a983050e62) (w 0x2af2678c3051c8e 0x27fc6ee8d619622 0x4a46788e8b8a92 0x3cdc10d83a099e3)) (q (w 0x1d5c32a86a5103e 0xc041d0c6fd0a62 0x344c262889911c2 0xc140718cf11d16) (w 0x33c6094815301e2 0x86c7718f7110ad 0x22d429f8ea90b3a 0x21b40e78dcf157a)))) (q (q (q (w 0x1e7c4d88877168a 0x127406e89ff1de6 0x1bfc4b088d90252 0x255c75f830100ae) (w 0x3c444a830501c6 0x3a2c678805702a6 0x1d2c7094dcf8252 0x27fc774879f10ee)) (q (w 0x255c75f88d90602 0x373c68987ef112a 0xc1402b849d19e2 0x1fbe094815301e2) (w 0x12843428bab17dd 0x15ec4058a071396 0x247c5d5c5490876 0x4a402b891b1c8e))) (q (q (w 0x23f44f88bae99e3 0x38c467849d0742 0xc140a98cf11252 0xe8602b87ef1236) (w 0x380c62b842d196d 0x3e7c405857b0aee 0x223c07781290ea6 0x245c49286cb0742)) (q (w 0x246c723891f0a92 0x1fbc0a9830500ae 0x3a8404788de82a7 0xe86298819918c6) (w 0x723f7c0711c29 0x14b473c48df9572 0x118425049f18a36 0x118c6ce44618aa2)))))))) (q (q (q (q (q (q (q (w 0x318e0e48ea8975f 0x380c2bd8c571969 0xab41578870996b 0x33c4612891099e3) (w 0x36762ff897e984b 0x37a26e7c0990179 0x106c00c4de993e6 0x1e046714ea187da)) (q (w 0x89e1c3822699c7 0x124a052c0a50d59 0x283a754c51b08d2 0x3a9c1818745151a) (w 0x27e416e430381e2 0x1d143a18a8d1396 0x18ac4584ea7827a 0x6f42b581c49163))) (q (q (w 0x220a2b5c09f1aa2 0x32c6e34d5180f6 0x35413840cb859e 0x124a771c6a30932) (w 0x3ba63748db91a9a 0x50a60bc697182d 0x1ac47744f4f9e9e 0x3e6a774c68f0d26)) (q (w 0x3e7e6b18eb90d86 0x122c7cd86c31ac5 0x18ac6c48d810ca6 0x1a642494fab9a26) (w 0x146c296875e9f5b 0x3a8c00482549f5f 0x18ac34b86c51bae 0x20b63b7882c8013)))) (q (q (q (w 0x89a1d2c3a50851 0x3e7a113c5231b72 0xb3407d4fb18012 0x87c1ce85de9f67) (w 0x3440884fb58cb2 0x234434b8df69f6f 0x37de3158d6314ea 0x23347dcc699044d)) (q (w 0x270a42bc52310ae 0x148c6b189c38d1e 0x37e62628df89f77 0x1bb27dec3db06d9) (w 0x24424e1c5231386 0x39527dfcf7f1f06 0x17644e689cb0716 0x2fdc0a082090e86))) (q (q (w 0xd1412b4fc18252 0x3f1678883589f87 0x3f1e21a85010af9 0x3f1414fc29f06b5) (w 0x27d43048abc9f8b 0xbc424c4609825a 0xadc12a42f1986e 0x2af67d686ec856f)) (q (w 0x1442304c5570c11 0x1d462047ff8ffe 0x3eb603a85d09883 0x101650389cb0809) (w 0x3f2619982a506b9 0x3f2e1ac8ef51e21 0x37127e6c6970bbd 0x39c38f4dc58252))))) (q (q (q (q (w 0xebc2524fcf81ea 0x2da47e38e270af6 0x31921d7c02301ca 0x8c02783af08c6) (w 0x50409e84a1094a 0xfb42dc43af9852 0xeb4541446387e2 0x281c4e585490af6)) (q (w 0x1ab44268a3b108a 0x281c4e58fa8875b 0x1d0c30683ae9507 0x1d4c4508c8513ea) (w 0x226a1d7c1290a92 0xad45a14c298bf2 0x34c0884b439f86 0x3f4632686f49c4f))) (q (q (w 0x3c4261bc371186d 0x317c6d04fd393f6 0x148c7d88ed69fab 0x3ec6380865f1e72) (w 0x1dc438889fb0fe5 0x3ec42f147118eda 0xeb44bc8bd11616 0x1dc60a9876d8bde)) (q (w 0x1c6a7ebc3ad1ba1 0x1bba3f9c9fb0fe6 0x9347e14fd987ee 0xbac11c4fdb84a2) (w 0x195422285d91c6e 0x9247e18b431d46 0x2d0e38083451fb6 0x1bb42f4868f0bad)))) (q (q (q (w 0x224c7e18b430caa 0x54c1a28fdb0492 0x12746e1870111e2 0x2d0e7eb85230eda) (w 0x370e4f18e390e85 0x1bbc71bc5b705e5 0x368e1d68da29d47 0x368c3b88d071b39)) (q (w 0x341e3b68b43075a 0x2f0a6cec1f519bd 0x169c76b862b1ec2 0x1db458d8cdf0e02) (w 0x341c3b885231686 0x2d0c68385231b3a 0xa3c11c46018c02 0x95460d89e11787))) (q (q (w 0x38e45724d9d8492 0x36741b44da3864a 0x367634a82d305a2 0x12747c88da31d45) (w 0x3a646ce8d070a46 0x3a946eb877103f6 0x1db45a185a70c02 0x18040718dc28c03)) (q (w 0x17fc79c46018eda 0x265a300cb430c02 0x4a4745476d9ea2 0xac439387848ee3) (w 0x3d9c2f98f5a9687 0x38cc6ee8d6c9a0f 0x3e2a6b6c5490252 0x310c0a04d9d8c02)))))) (q (q (q (q (q (w 0xeba621c12900fa 0x341c0a9805705b2 0x19547d78fc2875f 0x241c03e8fc10ca6) (w 0x341c0a983af11c2 0x241a1d7cd9d0dfa 0x370e4bb8da38bfa 0x341a1d7c3af1771)) (q (w 0xebe6ce83af1c8e 0x2de2683c1cf0b39 0x12fc2594d9d8662 0x21246ae4e3388ce) (w 0x28d651a885a9093 0x30c2751c4c30789 0x2be423e4f518ca6 0x3d6e37e8faa95f3))) (q (q (w 0x4f27b0c5f71335 0xce458f4f6781f2 0x82c1064f8b8a06 0x83630d8d5c8417) (w 0x3e464c187031351 0x281c42f8f0f0de9 0xb747c4878f0f2e 0x2562787c6b9058e)) (q (w 0x140c4ec4f898bca 0x175c59e85d493b3 0xf461089aa967b 0x1d2c54b83aa9843) (w 0xc540ba815e8757 0x115a7d5c1a501ae 0x3ebe1e683d31032 0x1aa47634fd792c6)))) (q (q (q (w 0x69422b81611dae 0x3f5c02b897314f6 0x165c36183cd07a6 0x3b1e28b859b039a) (w 0x382c4b585e512d1 0xf4c22b8d131dae 0x3f5e3618517079a 0x256a41cc8390ccd)) (q (w 0x197c6898a150bca 0xf341e984571f5e 0x1ba47eb803d0d96 0x7342cb86c31d8e) (w 0x23ba01ec5170b36 0x180422b8ec79dae 0x1b0c1e683d300ae 0x3ebc7634fdb8a2e))) (q (q (w 0x1b0c1e683d308ae 0x3e567ca89709d8f 0x9527d7c5f912d1 0x39941d1829b002e) (w 0xf4c0b084b50d52 0x3b5c33b866b1f5e 0x6940d481a708ae 0x3f6c1e683d302ba)) (q (w 0x165c2cd81cd007a 0x145c37486ed04ea 0x3b5c7d7415d8d86 0x57453d88791f2a) (w 0x3f6c36186ed064a 0x165c2cd81cd007a 0x541d1403d8a2e 0xc547d5815f096a))))) (q (q (q (q (w 0x5d4376415d8dda 0x145c361859b14f6 0x57c02b8fae82bf 0x3b5c01e859b03a2) (w 0x145c2cb84510d86 0x69e2ff897082eb 0x3eac37641a980ae 0x5760ae86a902c2)) (q (w 0x115c0e781a914f6 0x1b0c1e683d302ea 0xf428b859b0b2e 0x1b0c1e9815c82eb) (w 0x29ec01e85170b36 0x11447eb415d82be 0x6a62f5896a82bf 0x25cc0af897101ba))) (q (q (w 0x15c28b859702ba 0x145c763415f82ea 0x13a419f89ea82eb 0x1804234884b123a) (w 0x255233bc5170d86 0x1bb433b88b5181e 0x145c2cd803d0d86 0x13a233bc15f02ba)) (q (w 0x11a44258db91c4e 0x73c33b82d91f42 0x165c361817508a2 0x5d60af85170b36) (w 0x212c274831513d5 0xc5628b86c308d2 0x2c1c43589bf094d 0xe440cf87610ec6)))) (q (q (q (w 0x256c0a28557025a 0x1ad434986a509d2 0xc5445a895512c6 0x1b0c0ae81750dda) (w 0x57c01e85170b36 0x4b671c895a807b 0x1a8a0a2c29706a1 0x24720aec1e103c6)) (q (w 0x21da0afc91b00ae 0x15c3ef417580f6 0x17ec4b9419f8c02 0x258a18ac90512d2) (w 0x15c3aa44a791de 0x641d1467799de 0xda46584761882e 0x1d5400c801d07b6))) (q (q (w 0xc7a4dfc44d1bfe 0x157401e431f8ac2 0x152c32386f8807b 0x50c013848293d7) (w 0x28bc40b874d01ee 0x8c09e4a7b901a 0xcac6f640238282 0x8c38f4c0f866a)) (q (w 0x1ed44e6871518a6 0x32545e34e278f62 0x12c6574d919b22 0x39966ad813d0286) (w 0x8e2763c70b0de1 0x3e560fe85bd0072 0x124a7d5c6a51861 0x12527ebcf9b0a42))))))) (q (q (q (q (q (q (w 0x9c1b24fdb99ea 0x50c241847d0096 0x32541e7404b827a 0x2a021e7c9d717a6) (w 0x369c6544a81821a 0x3ea6d3ca630d5a 0x8c0a082cd009a 0x1d346d382f905fa)) (q (w 0x1ab442789b118a6 0x286650c8c7a9b4f 0x3f7634a86a10965 0x3f7e1b5836d0965) (w 0x21427f0c8610de9 0x3d0452148518d72 0x1a1c10685c09e83 0xcc417082dd03ca))) (q (q (w 0x272c5078da0841b 0x4f43a28743151a 0x116c5d24fe381e2 0x18044ab4fe58a0e) (w 0xcc452e4fe780ae 0x3fa66a1890494bb 0x3fae0ef81e30bb5 0x57a7f6cb85115d)) (q (w 0x3727f7c91d0c02 0x113404a4ff18e06 0x3fce3218d92812b 0x78c0ef80171ab1) (w 0x3fd61f4850a9ab3 0x21423e6c7cd0ab5 0x7742dd4851855a 0x18dc2df4ff783c6)))) (q (q (q (w 0x77431585be9ff3 0x7744fb45bf83c6 0x17fc4a749f783c6 0x3ff62f588009ff7) (w 0x31264678c4905e5 0x3ffe1b9861f1379 0xd6a64bcc97108d 0x372534c2f914d2)) (q (w 0x1a9455b50018e12 0x77c32f8f52956f 0x78e352824b03c6 0x400e64181850b41) (w 0xc9419883371891 0x31260ee801703c2 0x4400d81e31ff9 0x14542cd41e3802e))) (q (q (w 0xd72803c55d200b 0x78c7fd5009855e 0x78e00b801b0022 0x22a540c5251501) (w 0x130c2594f3b9e76 0x177c400500b8d4e 0xcc42d4500d8412 0x304c400500f858e)) (q (w 0x2a1c321900c9827 0xdac1b78a671662 0xd6c3d88a0703c6 0x12f408b8724a01b) (w 0x1ed438a900d0a7e 0xdb41b582ad06b6 0x1fba808c6a703c6 0x3acc17e81410046))))) (q (q (q (q (w 0x2734503871513ca 0x1ec43da8687059e 0x3eca3f7c35b14d2 0x8c62982f900e2) (w 0x29a638a8b0f0282 0x1f7c4e982ff1011 0x12f47ef81170982 0x78c1b6836b0a7e)) (q (w 0x2c3e80887d90d4e 0xdbc37c8a871825 0x29a2543c1e306d6 0x2d6c3af4c13822e) (w 0x1a9c60984b90986 0x2a1c433886b1476 0x2c3c80682a90546 0xf5c1af87af0d4e))) (q (q (w 0xdb41e583d106d6 0x14147ff4a8783c6 0x2a1e5438ffa961f 0x2d6e07480f70e35) (w 0x125a609ccb30da1 0xa5432d4fb3897e 0x125a7ffc5db0baa 0x12fc249500d8982)) (q (w 0x404e2928492a023 0xdbc32f86a51ffd 0x3ff40f183d106d6 0x2ef410289449ffb) (w 0x3ff47fd501588b6 0x3ff62b081629ff7 0x204280bc55d02c5 0xfd47ec50198d3a)))) (q (q (q (w 0x3f45574fd98d2e 0x2abe5178a8d1c3a 0x387654689d71d25 0x15f2749cdf10929) (w 0x3d4280dc43509fe 0x9cc0ec501d8732 0x1020ecc24304ce 0x18b42dc4041808a)) (q (w 0x9ce2b3816084cf 0x287a80fc331158d 0x5022a3c547085a 0x1cce03882150e66) (w 0x196a50fc4672019 0x10747cd500d8486 0x119c3d084b909ae 0x108c25950218d52))) (q (q (w 0x12d2811c6a90baa 0x382812c41f0846 0x1540a050278d36 0x3d34698405580e2) (w 0x14bc28e80129e9b 0x1aa41cc8bf2a053 0x2fc0d780c497e7 0x3c862908f20835f)) (q (w 0x662815c5151aed 0x1b221a6c191069a 0x3602816c3050dfe 0x58277fccfb1dfe) (w 0x1c0c2cb502f8aba 0x275c1065031888a 0x83642788470f2e 0x1252819c5671f35)))))) (q (q (q (q (w 0xa2473f50358a3a 0x15ae04c8aef0ad6 0x2bbe23581070929 0x40de16380f11591) (w 0xffc2e05039866e 0x15f2048c09118ce 0x13ec4758a5194a2 0xa7c6938ab091d7)) (q (w 0xf241e9853a98cf 0x34762a48d1c8a77 0x153c3df8131115d 0x3894404872d0a7e) (w 0x3a940a98643123a 0x24ac4918d890b4e 0x17fc2f5892111fa 0x40ee21d85f70c06))) (q (q (w 0x135c20c83ef1cf1 0x135c1fd8180a07b 0x124c6c081050afe 0x6062608467143e) (w 0x1dec46b84e11f35 0x119c35280d101aa 0x12c4811457f8982 0x125426b90211cf2)) (q (w 0x20240c0837d0afe 0x119c26086c91c4a 0x60675285a7119e 0x248a258c91917c1) (w 0x111c73c457f8be6 0xa64053503f889a 0x410628f8e78814f 0x248a821c5eb1245)))) (q (q (q (w 0x411649681531ada 0x24742608e0b1e8d 0x3492823c92d208a 0x24b44678b351eda) (w 0x39e40558d24a093 0x2e8a825c8cf0a66 0x39e2826c3711d72 0x2ac75c868307da)) (q (w 0x412c2f289211426 0x233c5969049056a 0x17ac49486fd208e 0x3ae6822891d125a) (w 0x50409e8071196d 0x380c3a1842d0046 0x32144f9857b0aee 0x22ba824c54f0242))) (q (q (w 0x246c62790491d72 0x3ae648b8925208e 0x3492825ccd90cb9 0xf24224853710a6) (w 0x113c7ae45378ade 0x214c29b8e7890a7 0x17945094537857e 0x19ec4f7865c9ebb)) (q (w 0x214c29b83d319fa 0x14de2e1856f057e 0x27be21e8ae10be9 0x13f47ae853710e6) (w 0x1bf475c888f0f8a 0x246c49685eb1252 0x537a08e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(3,129757741613093),(4,633901773933556344464017268898),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,18790662149),(21,51177306242105847302383458256748167174),(23,11363505130768278126597),(24,128450877253388956818538501),(27,92370050818182),(29,66800826099900788803485832),(30,9445872500154771898583),(32,990910679572848773),(33,1031448573710205077),(35,59243416400319521383055493),(37,841883855432555732500256227348),(41,609136020754362200886062203014),(42,18790801415),(43,16979255381),(45,1121523314164293729),(55,153937466695687),(60,26391030710289),(69,117661570228358),(72,8449383495065305981060),(74,68010268680581848243609745),(82,127001713975383),(83,1076473571243581574),(85,633901773564567407697119690909),(88,12544222866021097381908),(89,67076719624284),(100,563012082741035061),(101,51679127052307),(102,10404368998033204142103),(110,140754200355032),(111,117661972979867),(117,53330340913183),(118,131956832239737),(125,262463237744553761983627837444),(127,126455917781044),(137,226505905635415),(149,20804460563),(150,15237965434532391477332),(151,188022327492615),(156,1878069772278399068),(162,16040583354),(163,9187491976835109216406),(164,46733271146546),(169,139103724535895),(174,137455463973027),(175,1139528367697461300),(176,9076798003793396162710),(177,9076798002144061571207),(178,972894631594926228),(179,8191151593832687255694),(181,3137596),(184,1135039063399170237),(185,131955623100457),(186,116557896908809),(187,8191327264457945768071),(189,9076798003793396162695),(192,5050891988826647170435293631553588),(193,62870636581021727692275848),(195,32988570238984),(206,1711436586065731629),(207,9334710100518767632471),(208,2515281252579394438837504741548060),(209,157236471259150),(211,131955757621334),(212,126458199416918),(213,67405731857672160349945996),(214,62870636590030026458628232),(215,67405289081771194986889352),(234,26125523834746536901925460040203125040366145814532),(235,116561924366501),(236,1153054011194450085),(237,1139543211977056432),(241,1335409),(243,1387137825308483604),(246,10773132750418941878276),(247,10773348927599370633253),(248,10773348923201055662084),(249,1080987069898653895),(250,9335137994716412084412),(257,810742502202318980),(258,2793753),(259,1026915284316102788),(261,262463237744544753136515039236),(262,13909876463652198326292),(267,10847144907794660253702),(272,105014636109975),(273,126455515504774),(275,76472970819351584565772492),(277,1585335794821480533),(278,1121517267924459668),(288,1806001728584532012),(292,1040433780048076967),(295,20805214246),(297,32988570222600),(298,102266259734690),(299,77380587498728999716487330),(303,93098061459272188368846852),(307,1085493419445952708),(309,9335178533710866424028),(311,9445872502354264948909),(312,102266662445202),(313,9076784491345179041942),(316,210015110307927),(319,1008928925903593630),(321,20804460597),(323,15680227885003563122702),(326,557135889458790364289495687303),(335,21475221545),(347,8892168410377017901201),(352,8191250680721137983623),(363,138555311210682),(365,1819512527668027438),(369,1139548160517439581),(376,42540427899123949468938286470893379765),(385,423386197285658653),(391,15495814494059871223834),(394,1117018066276122710),(399,77379554463065167384281233),(400,16644964520),(417,851279847053607069),(418,9445872508950931742893),(421,1720437186975424543),(422,623988277361513036796581281932),(425,1564830),(426,56825417187140972093513861),(431,80273342496835),(433,9150598493085333971064),(434,32039670540121858879045636),(435,262474119626695511910847709250),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,124804368744580),(450,116561924366468),(451,125358017388676),(452,125358554259588),(459,15053002578593220976646),(464,5132043909859360477564570795409553),(465,126457663250566),(466,589328980125787105439928926342),(469,1932092074602184724),(470,8120967255),(471,1139536064345866327),(473,56631157473327),(474,153937064271892),(479,15680241429891399680048),(481,18610368442077862137924355328336510980),(482,1139547611433017560),(483,15053020595190753755202),(485,923326993851793540),(487,567611759361722722525695781234740327628846),(488,932334193106534532),(490,20805115957),(491,986377388634980484),(492,210015110439015),(493,119860593524899),(499,15385147574503101579341),(501,126941195970631135958433804),(514,15238595925285546942543),(515,2150170653798360943369593620054020),(517,27717918814),(519,14094852772111974023247),(521,18790817799),(522,128452427041132916653998094),(528,153937466613780),(539,1585329197751640141),(544,62128917282833),(545,2271892347914856037619194541916176),(560,188022595969046),(561,125909249695949),(562,14351972260597132320786),(569,981902380739747986),(571,11879637126),(576,77380587521266241387331744),(595,136354744402004),(600,98966516506716),(602,999917878962077846),(605,1387141674136125469),(625,8255381526),(626,423371353878822932),(645,2150173130585465956269840052797468),(647,1139540463332327612),(667,75262273860053715223584820),(668,1135030266232471708),(669,1135030266232430748),(670,193520556818449),(674,1585320401255964703),(675,436896997912920086),(678,1585320400517718047),(693,37222724788102937235504225288597864583),(698,9335174030109158318237),(700,563003286044246096),(703,126455917215785),(711,72845344589573134576918664),(722,138554573168781),(724,4026941462),(726,1031448573240713380),(728,126459139350649),(730,21475860533),(735,1139543212245418147),(744,153935184723973),(748,130857387475110),(750,1026939476591943827),(752,1080987062784270432),(753,15436906617),(756,1153060608063275196),(758,1080987062784229417),(762,18790645777),(768,139102516093015),(772,712735),(777,68725785681942),(778,8389378135),(779,37783433354955438108090450),(780,508960090380992520),(787,13429734148748914294828),(788,74357129229057803783684231),(794,11275468809),(797,131956697530480),(798,1080994217999302828),(799,1135039063399170220),(800,1135037413527748780),(808,13503521126143398363182),(813,131957436039342),(814,131407076245678),(827,9335034403677772824780),(838,14905478176595635576885),(862,208915598770235),(868,140754200223957),(875,1711436585126035516),(876,1711436585126035509),(893,5192923330552536308345291025121442),(902,1751936540138848260),(903,5192910944804508034723052925460600),(904,10884840047670129213446),(905,125358553333801),(906,3449113),(907,4026695688),(908,129659803073003585993244677),(909,1823994134176776196),(910,3221405716),(911,1842008532686258180),(912,12545182136590219640870),(913,15385147558008749203476),(914,18790817814),(915,1751958533056086060),(916,2302000),(917,1769972931565568044),(918,60479649857616),(919,131956697907286),(920,123156577525856),(921,56628204453895),(922,3318029),(925,68725986607135),(926,3547409),(928,153937467056181),(931,66499000599473590939918484),(933,3514649),(934,3547417),(935,3186971),(937,227064654078039),(938,981901280825409620),(939,77380587593326032367927453),(940,20804182047),(941,3514653),(942,9335174021313602404500),(943,1008926177124515936),(944,1035947775090065607),(945,3514655),(946,3547423),(948,3252517),(950,136355549855864),(951,3252519),(952,6510272565),(953,3350823),(954,125358553571412),(955,15237560077027937501210),(956,15385134029617613914138),(957,9076770979996205965462),(958,119688268305299409180672066),(959,1031448573777313925),(960,1842030525603495980),(961,14794766178158820032578),(964,170428396429350),(966,11252991316006586122306),(968,8191075032088595030158),(969,4612100396326377136148),(971,3547445),(972,126459139391609),(974,138553766936617),(976,69823657410009289765077124),(977,14942340130748496445506),(978,126034501605920164077404172),(979,14647120165776485146642),(980,9445818463005818871977),(981,307041168527758110209454997532),(983,80273342496875),(989,3547457),(990,3318109),(991,1121518367436087446),(993,3449161),(994,98966516178965),(995,3514697),(997,14757800630218742456338),(998,2150173131189928875084353894891550),(999,14610298737421724516418),(1000,15052948535398095282194),(1001,1878068121400131634),(1002,125359358795872),(1003,3318111),(1004,756685010740740136),(1005,1026900988382969956),(1006,15089936610131060293671),(1007,954843394345042004),(1008,1134987379439861884),(1009,1080944183911415920),(1010,963850593599782998),(1012,131955623239764),(1013,106398017173118718021640212),(1015,508943044998135830),(1017,14943123743886230568966),(1019,131957436039345),(1020,18790916101),(1022,9335079443514820132892),(1023,2515281262251981731506388558430236),(1024,1035908187637710950),(1026,175925887311889),(1027,1008886589873487968),(1028,810728206269186100),(1032,1121527164602957921),(1033,235851754471441),(1034,12081062043),(1036,9445872508950864920789),(1037,3416421),(1038,3449191),(1039,5192923329041194566386265514852509),(1044,25636356155),(1045,544983389372465174),(1046,3006759),(1047,4401810305995681375456423547379846),(1049,1652879341253935148),(1050,3481969),(1051,4422080338314117699579800034803847),(1052,11843318662559812943920),(1053,1860053722890649650),(1054,138548934582325),(1055,6247244631740855176926266120110086),(1056,1117012568181407864),(1057,8781690634858308878470),(1060,1697925787183579189),(1061,9335065929974743187604),(1064,563012082606768169),(1065,9445872508949925068945),(1067,633901773527669425848832401617),(1068,15053034108739421585474),(1072,3137845),(1073,991292),(1079,9297861653862831333392),(1082,1153058410315129045),(1092,1139534415213011092),(1093,125359358738473),(1096,8707894651362471149736),(1097,15302156409),(1104,7382769751),(1108,9445746396616225054880),(1109,711649014467035166),(1112,76473450461726243993059496),(1113,227052305432583),(1120,309517049676330112222436499502),(1124,623996137076612134448586268827),(1126,9445872495206566863053),(1128,76473745654667421699965096),(1129,9187519004481194483847),(1130,1080990366486618164),(1131,9224493560170953719986),(1133,1878069770868924493),(1135,75566055071188231870718099),(1137,9187514495383337353363),(1139,68727060791341),(1141,114860497212376374477234253),(1142,125354929758238),(1143,125358553636948),(1144,15302197369),(1146,7564052382712339865754),(1148,123314344747336099095494722),(1152,131953475919924),(1159,14020088513050138288205),(1164,98966516506685),(1171,2271793298505211346592742542278665),(1176,77380144799411771899838671),(1178,125356406153268),(1180,138553766936697),(1182,51682885140499),(1184,8389599261),(1185,563010433071169621),(1186,1531279404348096532),(1187,1711436585126027349),(1189,25637544058),(1191,1116972980930379896),(1193,423386198426435604),(1199,64381941429492603098791988),(1207,18790645779),(1214,20804231206),(1220,1842020080779714564),(1225,1720442134777831503),(1230,1878056575655444533),(1232,175930249977901),(1234,8302003224201131188381),(1238,1540287703718486098),(1239,626473226892776360600414953525),(1240,3547447),(1241,2892057),(1242,436900847075622920),(1243,25636610142),(1244,1540282755446382614),(1245,1531291499445788740),(1246,114860497212369227316109380),(1247,626465669999504546960073957460),(1248,9187514498681872752846),(1249,9445872513349314060476),(1250,423386198426435592),(1251,1387155418501259314),(1252,169330495422517),(1253,3383639),(1254,3383607),(1255,2547993),(1256,3556950036),(1257,5704687638),(1258,136905372737751),(1259,3416445),(1260,4612194980717128024093),(1261,4612235516962065334364),(1262,7564052382712138514580),(1263,131955623788628),(1264,130857387319462),(1265,18791194644),(1266,210014909112423),(1267,1531279404817883165),(1268,436895898468384797),(1269,210014305001551),(1270,544759509646406076895413289100),(1271,53332488126481),(1272,9335047913926496256052),(1273,27716730902),(1274,23019110422),(1275,15369609379),(1276,1540282755446104086),(1277,1823994134915096582),(1278,1130524467246309524),(1279,20804182038),(1280,76473265944715673285705885),(1281,1531274456680013844),(1282,1139543212245663908),(1283,3383679),(1284,3137917),(1285,5839167519),(1286,1153060607123431581),(1287,169330361147421),(1288,23690330206),(1289,8744567407048492089396),(1290,8744711522236567945300),(1291,1153060609405583580),(1292,170432422879279),(1293,463921344993206292),(1294,1531292598890307652),(1295,1121514519011033236),(1296,3137889),(1297,210562987049040),(1298,9076770979996205637767),(1299,21542944862),(1300,3121461),(1301,226506979418206),(1302,47834460553269),(1303,3416405),(1304,140754200305879),(1305,1139543212245663940),(1306,3121273),(1307,972894631594008597),(1308,102767107193236858792738836),(1309,3514721),(1310,131955757457494),(1311,2629941),(1312,1878030185027371028),(1313,210015110414430),(1314,3449173),(1315,25692699239112873404039188),(1316,2150175605558518084890695901233196),(1317,66498779238544706425299091),(1318,1585335794821341201),(1319,3579082728199984545812),(1320,66526963794000),(1321,8191138083033805144206),(1322,25636610158),(1323,9335047913926496157736),(1324,3137857),(1325,3407993),(1326,563016477431971876),(1327,15385147560759206117436),(1328,8120664112),(1329,991280),(1330,1139529467276009619),(1331,7382745136),(1332,15532635927910914818070),(1333,3355836454),(1334,66524010545172),(1335,170427658133519),(1336,1540278906014556182),(1337,169330495365156),(1338,9445872508951536042172),(1339,66526963810384),(1340,262470492037476332793191841836),(1341,194069977014277),(1342,3481929),(1343,1265562078530797588),(1344,1013428127954018461),(1345,27716755543),(1346,9445872513898734067869),(1347,968354193227153521),(1348,9335025395928627650708),(1349,8449599696438547423365),(1350,3416373),(1351,9445872508949925167261),(1352,131956831363174),(1353,1121518367436087431),(1354,77379554490089513994674333),(1355,3514709),(1356,53332622934038),(1357,3449209),(1358,414377899525832712),(1359,436895897663012893),(1360,544983389372448788),(1361,25636380763),(1362,9445872508952140095696),(1363,25636356147),(1364,9335052421375286984858),(1365,77380587521269540660576461),(1366,12987016795678822875185),(1367,1878047778421514269),(1368,1819512527466643500),(1369,9335178533710127866013),(1370,67103463383179566070808718),(1371,75264487748623469882228902),(1372,9224371956933029240979),(1373,1585320400853245969),(1374,77380587498748243787415740),(1375,2547772),(1376,563017031751532604),(1377,1391681012522254396),(1378,3407932),(1379,32988906012708),(1380,32988906012692),(1381,4026966036),(1382,990909030104334357),(1383,270245118056202260),(1384,208915598639164),(1385,208923115102268),(1386,138555311251631),(1387,125358687567913),(1388,3121463),(1389,176480005660703),(1390,25568886822),(1391,563000534983131174),(1393,2695449),(1394,3375164),(1395,4026941478),(1396,8389361723),(1397,68727664812061),(1398,963862685744357416),(1399,990910679572979859),(1400,563003285842878534),(1401,140754200232151),(1402,9076816018191502762162),(1403,23689609236),(1404,102770058275970783923052564),(1405,169328817643540),(1406,209460992057364),(1407,1474601),(1408,2271904730338006202848682145497134),(1409,1531292599561445461),(1410,8389361693),(1411,3449175),(1412,68725315903519),(1413,16108011641),(1414,53332622934047),(1415,14021056788619625930829),(1416,3137847),(1417,67076517937190),(1418,414377899525906440),(1419,436895897662758920),(1420,9298240002969432588484),(1421,1139514621721690274),(1422,1585320401457291293),(1423,4612235510914550038588),(1424,4612235510914415722556),(1425,76171182104325592368906373),(1426,169328817643556),(1427,1878069772278399036),(1428,27808430157955459302195208),(1429,9076811516241478590614),(1430,1139531116677685405),(1431,1139536614974398628),(1432,27716730918),(1433,20804182054),(1434,1139514621251829917),(1435,8389361717),(1436,1108009767241474203),(1437,95668787273862),(1438,9076870067985174610088),(1439,436899746758688776),(1440,1724931989905834064),(1441,277330607474187983474303238160),(1442,3514711),(1443,2810167),(1444,1387155418031472676),(1445,25637642334),(1446,68725315903567),(1447,21475860509),(1448,127008962543780),(1449,208915598770268),(1450,9335160511064878760114),(1451,1400667318371532822),(1452,9445854497301470036180),(1453,1824004582758588422),(1454,3221536790),(1455,27716730967),(1456,2891836),(1457,53332622934076),(1458,8389042196),(1459,8389304373),(1460,1787965337157812228),(1461,29058572326),(1462,193521630584924),(1463,77380550699847784177729740),(1464,15435964483),(1465,47834460635165),(1466,972895731307806868),(1467,9335133486711153532949),(1468,68727664902204),(1469,1139543212245418021),(1470,562997787881865245),(1471,37783433282890147018801172),(1472,117659019386966),(1473,131955757334569),(1474,2550390792),(1475,8523404687681584226503),(1476,609133602681335011797570863156),(1477,188023401275423),(1478,277331515939669825596911108140),(1479,68727060586549),(1480,1585335794821480477),(1481,1531292598621872157),(1482,22884286472),(1483,1531279404817883218),(1484,2621617),(1485,131957435981998),(1486,2793783),(1487,72845455265533977341075592),(1488,218257487486980),(1489,1026919676791791668),(1490,414377900465373204),(1491,563000536660877332),(1492,68725651447861),(1493,75262273607837291609751574),(1494,1531305793096949828),(1495,188022797295635),(1496,125356406538292),(1497,9076816018191838306482),(1498,131956696973353),(1499,8449626720235536687237),(1500,16107995304),(1501,1860040527677202491),(1502,153937466695700),(1503,131953476304948),(1504,1711498158918287452),(1505,8818331890087829471368),(1506,6641584539998488272936),(1507,1783483730447679532),(1508,37783433354950489835978772),(1509,102770058244436240212721684),(1510,16107995177),(1511,131951865143324),(1512,15436415097),(1513,15385147558010427047996),(1514,125355600781352),(1515,68727597662268),(1516,1153060607593504956),(1517,1819630178902294581),(1518,75566055071195379098968221),(1519,176480005619772),(1520,8389361724),(1521,18791604244),(1522,1139536614974136484),(1523,4169401060405453291540),(1524,2531609),(1525,5704687647),(1526,1121523316177813670),(1527,125356406087732),(1528,436900846270316552),(1529,8523409190731657134287),(1530,20804059167),(1531,2550317064),(1532,9076811514592278274246),(1533,8523395679381877997718),(1534,33551491928950896100589612),(1535,9076766473643772076103),(1536,210015110225951),(1537,77380144799411771631329440),(1538,77380144799408473029337248),(1539,77379554463061318959366301),(1540,77379554476576516559077533),(1541,14020088513050473963580),(1542,176477454909447),(1543,309517049860838085356178350126),(1544,75564874335441879278280861),(1545,63140865403075485556377005533702864942),(1546,5131994375935777747448446611333268),(1547,9445872508951536099516),(1548,1080981565830127687),(1549,1108012517093875847),(1550,11363649242107861958661),(1551,1040457422433992870),(1552,1116979577060253781),(1553,1720563080654151702),(1554,131952670801969),(1555,72846082459336082153635976),(1556,125354795540508),(1557,1139540462862303355),(1558,71939277558301698171330705),(1559,1117019159479066665),(1560,1108016365720871110),(1561,1135033560404377661),(1562,3547184),(1563,77380587570812985120424005),(1564,15384967400829514850324),(1565,1153060607593439420),(1566,123314603042287727034376258),(1567,1396269819401412630),(1568,153934379589637),(1569,6510272553),(1570,7932901679850289528979),(1571,968373436358566035),(1572,117108928127037),(1573,123314344747337198942650434),(1574,68725987065948),(1575,6510305365),(1576,626466879220458553219195666564),(1577,2539539),(1578,12544348973408069525524),(1579,193520556793885),(1580,193520556793941),(1581,153937332396051),(1582,436900847076155412),(1583,20804427798),(1584,50583239385108),(1585,626464157218677831915835392145),(1586,207993875794555023565875363844),(1587,6490633545776819385620020783841321),(1588,210014103674911),(1589,563017030140936221),(1590,8117540287063797440669),(1591,9335025395928627847325),(1592,8117540287063797440645),(1593,9150589481488032718968),(1594,5030646713494869977243921834754168),(1595,1153060607526084765),(1596,62870636594536924620849285),(1597,210027525054511),(1598,20804157471),(1599,3137817),(1600,18858590302),(1601,1153060606586691772),(1602,23690199062),(1603,1585335794821406800),(1604,208924121587772),(1605,1711436585461653564),(1606,990910679573217301),(1607,564567156693471044646867304605),(1608,208915598762076),(1609,990910679572709523),(1610,208915598639163),(1611,207266331328604),(1612,9150553421901131186296),(1613,210014908588079),(1614,169333179981877),(1615,210013029539887),(1616,18791702536),(1617,8892398122548000759940),(1618,1139542110049312935),(1619,4026712084),(1620,170427591024662),(1621,14020966716625669029933),(1622,153937332477957),(1623,6896281739058667973788143892611076),(1624,1139534415213011140),(1625,309519165997544756919495245870),(1626,119696643127111072944242717),(1627,20605184100368234123130393486312914948),(1628,77380587498732848476881044),(1629,990910129817288852),(1630,2621629),(1631,1720568579890094159),(1632,207993875794555024665588318212),(1633,108312969494662),(1634,18790817812),(1635,21475860539),(1636,1026940575633997924),(1637,7708216907519667890909368912805932),(1638,270245118055989268),(1639,60479716868155),(1640,8117535783463230546077),(1641,210014908981327),(1642,25636487227),(1643,9335083949870273699973),(1644,72845418376549429549342860),(1645,8892371093253319286929),(1646,68916704534140921744228452),(1647,16107503737),(1648,2271899778577775274351287710793772),(1649,277332120402588641210264829996),(1650,4624854909797813294788254985568404),(1651,9445872508951535780027),(1652,67077121941551),(1653,23689609224),(1654,1819512527466668073),(1655,981902380337037398),(1656,92368641335345),(1657,208919893876828),(1658,7859209291242790887558),(1659,1116978477884440637),(1660,136354743648297),(1661,1139543212379906212),(1663,8188051516),(1664,20871856222),(1665,7748142940296344128765738736795692),(1666,1585320400853270605),(1667,77379554490089513994657937),(1668,8707903660213745164501),(1669,8449563661043385147557),(1670,6510272560),(1671,9335065932723455115348),(1672,8412688192243149996164),(1673,1139547611097522392),(1674,193520556802065),(1675,9076883578782177681577),(1676,3221389320),(1677,1139536614974202029),(1678,563003285909987388),(1679,121510263562405),(1680,1026940575633998021),(1681,68916815471344631917691028),(1682,125356406005812),(1683,14942340134597927993410),(1684,14610298741271156064322),(1685,995342251456626696),(1686,53332622876701),(1687,27716960366),(1688,9076838540037124849798),(1689,15436906723),(1690,60479649480735),(1691,138555311235258),(1692,9076798001593970114583),(1693,8781690634858510205062),(1694,66498484090639526938181777),(1695,62870636662092569238446220),(1696,72845455265533977341075596),(1697,1026920227353051177),(1698,53198639737299335484866695),(1699,117658348077079),(1700,131957436063918),(1701,74357756490422700509298822),(1702,130307430326404),(1703,1477290084553752584),(1704,136349106503689),(1705,170431214927919),(1706,51509735027119074660946957828498800644),(1707,175925887344657),(1708,135255434117283),(1709,1531279404817883141),(1710,1711436586065690677),(1711,4564077015301645584507787325751447),(1712,1540402052927774742),(1713,9445872513900143747292),(1714,23019339886),(1715,114856402354971225879183420),(1716,9445818459157528420528),(1717,3579091739247999860758),(1718,6913007703),(1719,609136020532996765652402487430),(1720,188023401275411),(1721,136354877866085),(1722,9335178527112722612397),(1723,990912328840544404),(1724,1085493419445756077),(1725,116562259910788),(1726,9445818463006959673489),(1727,129757876101284),(1728,129757876101316),(1729,9076770979996407218326),(1730,6678478045741919027240),(1731,7859128219301800099880),(1732,1121527164602982497),(1733,1720437186371412047),(1734,9445872506202488479932),(1735,3579091739248268337174),(1736,119697677108564914904727598),(1737,8389599342),(1738,62870599741582824055120008),(1739,188022327492678),(1740,1130525566757953671),(1741,8389599326),(1742,68727664902197),(1743,1153054011597389945),(1744,1540287703248683030),(1745,123156577427552),(1746,68916889244808478203216004),(1747,544993833457647638),(1748,138554572243065),(1749,1040457422433755271),(1750,9224480049372071608498),(1751,29140413816854),(1752,3539065),(1753,436895897662857245),(1754,414377899525849108),(1755,9335178538108174434461),(1756,990910679573217413),(1757,436895897662758934),(1758,68725181480989),(1759,954848888547090453),(1760,74357793383910848532627591),(1761,125359359328352),(1762,153937466794013),(1763,51680402202650),(1764,138553901154425),(1765,131951059804241),(1766,74357461301979076927676551),(1767,62870046294216368882516103),(1768,125359358943328),(1769,7010555477762455486575),(1770,9335178530961348853917),(1771,1139536614974136489),(1772,77380144799411770892746909),(1773,1531277205324726301),(1774,188572754436118),(1775,1139534415213011077),(1776,1896066026362781764),(1777,1711436586065559597),(1778,8523409190731656716435),(1779,68010268423848631332905102),(1780,8120942614),(1781,210014841978902),(1782,262472003526792244406432153644),(1783,29058629680),(1784,140754200232147),(1785,77379554490089514531545245),(1786,131956697071719),(1787,77380587629366377950445736),(1788,9445872513349314060436),(1789,21475270685),(1790,1387155418501308469),(1791,1013429776952729733),(1792,1022438075987951764),(1793,193520556818509),(1794,1139543212782297220),(1795,175928101806101),(1796,1548409),(1797,1139547611097399511),(1798,77380144799411771899379857),(1799,76473450434700800018325649),(1800,116558701961237),(1801,18790662161),(1802,252559716987521837668862312452),(1803,20605184100368234344513846969725632540),(1804,8744747577974843482260),(1805,860289795288826018),(1806,15385147558008749203492),(1807,549710667369995814319500083332),(1808,8523368657784919343254),(1809,9076838540038265684103),(1810,1040455773166313607),(1811,1842148723640156166),(1812,9335178530960543547549),(1813,13503521126143398363185),(1814,32039855016569794759639046),(1815,8707894651364618895557),(1816,262474118076930293647676858374),(1817,9076811516241478590662),(1818,1108016365720846375),(1819,71637304308265030409142420),(1820,227064654274647),(1821,1108016365720846471),(1822,5838962741),(1823,2292174755704676234238832587186222),(1824,7748189990480797316851808225034271),(1825,68010121075103512023670824),(1826,76471790025011701868167220),(1827,1139547610426384597),(1828,15385147574503235821645),(1829,1153060609606910045),(1830,116561924366485),(1831,15503138903),(1832,2251609936497483573855380341899308),(1833,815249400095998013),(1834,1540401502702059542),(1835,25300754502),(1836,9187491977934352736390),(1837,1878047778421571637),(1838,1842030525804879918),(1839,227056064118871),(1840,28320028682343657189770625020210788924644844011538),(1841,423386198426509320),(1842,841883855432596268745663037460),(1843,63475284052849770200481939),(1844,11438089342065642848309),(1845,1711436586065633325),(1846,1261030437128667143),(1847,68726389743703),(1848,115461750888668854173417566),(1849,1396176914292989974),(1850,123314344715807602564980802),(1851,66526963810396),(1852,981897982156111924),(1853,227056332455986),(1854,15053097165180512075842),(1855,59847953106111429574983815),(1856,1139543212245418148),(1857,136354743648359),(1858,1878056575655624724),(1859,1135026966690889852),(1860,1035947774888738918),(1861,53332152852502),(1862,1878056576125411410),(1863,1085493419445690537),(1864,981897982156013608),(1865,9445854483007281995924),(1866,756690507694317608),(1867,1008905279020638229),(1868,1040457421158785193),(1869,103371644106200397292126230),(1870,1080962874132307989),(1871,1026919677798555669),(1872,1076480171736342663),(1873,1139547611433017559),(1874,1040457422299537541),(1875,3468379732013882720276),(1876,1139531116745236676),(1877,981897982155915292),(1878,6641507992001781465140),(1879,1842018981268070406),(1880,56494339979131811446129349467662991366),(1881,210014909112367),(1882,76473450434700800018735264),(1883,1720550987703746607),(1885,62125964107796),(1886,1116978477548609557),(1887,1139534415614607388),(1888,9076883578784056729766),(1889,9150598491985956544632),(1890,9150598490336890331256),(1891,76473708756679523212951740),(1892,76473450434699700238286993),(1893,76473265944722820111286429),(1894,76473450434699699634307231),(1895,125359358877792),(1896,53332153114646),(1897,6510272597),(1898,1400667318572466196),(1899,9335178533710396661980),(1900,77380587539282836839481501),(1901,131956697989216),(1902,8449626715836214706308),(1903,14094420484831191548026),(1904,262470492295739762522475110406),(1905,5071211535724672348083226269925556),(1906,47834460618781),(1907,4612122914325990129684),(1908,77380587629369676418220245),(1909,9076838540038198575241),(1910,1013431426018943123),(1911,210014908571687),(1912,3221405704),(1913,7583481873),(1914,21475762223),(1915,14966300759),(1916,51681073471508),(1917,8892407117650882560162),(1918,76171182104325592301797508),(1919,626470506366937860719873982633),(1920,126459139850336),(1921,609139345632452554493869236386),(1922,626473529050466815860102471842),(1923,9335065932723052249140),(1924,153933104447495),(1925,153937466523655),(1926,127006881923183),(1927,563012079855247380),(1928,1819512527667970077),(1929,1135039063399170225),(1930,7768410486155936720075274322067462),(1931,5071218964876397398796687138766994),(1932,279808000481105357465559973932),(1933,2535563671855448907461402672087084),(1934,42540326499454122677642869551572164728),(1935,62126433665041),(1936,77380144799408472895103136),(1937,66499000473372251483439244),(1938,9187519004480455884934),(1939,127001042673703),(1940,21475762193),(1941,837766848812695697),(1942,1116979577060319319),(1943,9335169517714511872120),(1944,1139548710609133732),(1945,9335137994716412084388),(1946,125358352932996),(1947,42540427923886377437964624076519784605),(1948,139103590178928),(1949,77379554481079015601078406),(1950,8818584112557280452758),(1951,1121523316176773159),(1952,115461603292201560667070558),(1953,544750442739656958923850809484),(1954,131952670466088),(1955,131953475772468),(1956,1842034377115516977),(1957,136355549839480),(1958,9076838540037124849815),(1959,270245117116448776),(1960,9076883578784258318534),(1961,9076879075184429351078),(1962,136354877866025),(1963,136355548954665),(1964,136354877866097),(1965,76473745654668521815842913),(1967,125355600699432),(1968,16107004005),(1969,1035953273653952553),(1970,9445818463005819134127),(1971,153937332576278),(1972,810742502202318983),(1973,126459138834473),(1974,9335174030110769184956),(1975,126458870366249),(1976,210023567122598),(1977,433311053604868139712348897324),(1978,9445872513899338244253),(1979,436900846270488596),(1980,74357756490422700509298821),(1981,131956428505129),(1982,626466879220458553219195666567),(1983,16108011561),(1984,169330495365149),(1985,126455112409128),(1986,76473450434691451887886498),(1987,77380587539285585618550941),(1988,125358553489492),(1989,4612235510914549719069),(1990,756690505009790997),(1991,77379554490089513927573649),(1992,9482761497890326970464),(1993,5192923329041010049397686181052573),(1994,8449626696043126374533),(1995,76473450434700800018342033),(1996,29058850869),(1997,1031444175731146949),(1998,68916889267328125742186644),(1999,77380587593330983257678030),(2000,131955623403604),(2001,136355549446196),(2002,6308945927),(2003,9335052420825128099997),(2004,210029672931415),(2005,1121527164602982598),(2006,153935184994309),(2007,125358687854678),(2008,9335137994716412027049),(2009,8302003224201265709204),(2010,9076838540037728886919),(2011,810733704968315012),(2012,76473819383094722090934476),(2013,77380587629366377950486741),(2014,65894242622850078675615876),(2015,16108011688),(2016,130857386565640),(2017,77380587593326032837787810),(2018,1819630178432000029),(2019,193520556679197),(2020,175924880678941),(2021,1819630178902294557),(2022,9261373541367915528358),(2023,1842008535035191302),(2024,210014909030447),(2025,32038969464750270773895174),(2026,1540401503775940630),(2027,567044548113810799563835556045),(2028,1139535514053419196),(2029,544758907139085351666620579974),(2030,999917878962077875),(2031,609133602681357510002217107588),(2032,20737638510),(2033,463918593931976726),(2034,4612077878326159654932),(2035,1139533859148005463),(2036,8412679167448890220630),(2037,135255433986211),(2038,810734797835255816),(2039,1139528365549494324),(2040,1121528813870391512),(2041,16040042617),(2042,2211045119104011747347490360803356),(2043,15839568035),(2044,9335083949870273822884),(2045,80273342496881),(2046,74357239914028594649227399),(2047,9076879075184429613254),(2048,9298280541413728583896),(2049,42540427871886548373969314170944069781),(2050,77379554490088964776173728),(2051,77379554476576516559511712),(2052,175929444237329),(2053,9187491980683735875782),(2054,131957436039341),(2055,8389042198),(2056,8302025743299115630788),(2057,8302007727800893079709),(2058,454911396824817684),(2059,74357239927539943622721671),(2060,1121527164602835041),(2061,193522435891277),(2062,9076883578784258384079),(2063,68723033915428),(2064,38386103597323469354081110995491799172),(2065,69823804983961882663182534),(2066,1076479072627450006),(2067,9261211365596405596307),(2068,995412629462950021),(2069,1013430326977396884),(2070,1139534415213011124),(2071,9076811514592278274198),(2072,75264524615086170844102863),(2073,69219231389185426411004063),(2074,8080646798916378140820),(2075,4026966045),(2076,8389042205),(2077,9335011866981293629492),(2078,1004424226965717044),(2079,8302016732799110881332),(2080,76472712479359560427216948),(2081,126455917715508),(2082,810716109157883956),(2084,4575269965172824358943),(2085,4888652519338559649412119413268620),(2086,633901773564526860451428474932)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693017 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204440586431a5d 0x13ac34b86b716da 0x15f2570c6f10dd6 0x281c51d8f711c96) (w 0xd6412487b10f72 0x2b8419283490682 0x36245f743498876 0x335471f866695c3)) (q (w 0x27ac21b8ae10c86 0x1ee450388351476 0xd6413d87b10f6e 0x245c4678325166a) (w 0x246c627843b124a 0x247436483490c36 0x24b429b8923208a 0x39e431b8bee8ccf))) (q (q (w 0x14cc2f448358cb2 0x33f66c488110c7a 0x196c5f683c90c79 0x24a449688351736) (w 0xfc05f8872906b 0x13ac5a88441070a 0xf2421386ed0c7a 0x9247ff8d490d8a)) (q (w 0x86c1198231045e 0x33f441a85cf00b6 0x41244578b2d0d4e 0x245c492891b189e) (w 0x411448e86c90692 0x199c49685371246 0x18e45f744419252 0x24b449483490882)))) (q (q (q (w 0x38b21a4c5371246 0x4f46ed89eb024a 0x1d345178a0718a6 0x205c406880b1362) (w 0x223c3e284fd16da 0x1b2448d8c4f0692 0x24a4822891d124a 0x50c1db8dda8693)) (q (w 0x205c406874d145e 0x223c3e284fd16da 0x110481d891a8883 0x34a2220c929125a) (w 0x1eaa2e7c57b086e 0xd643c482a90546 0x18f63dd89b106b6 0xe821a4c6b30691))) (q (q (w 0x1e840e4891b0302 0x45c45780e301ee 0x1dc0118c7d0286 0x1eac70a82cd0042) (w 0x21cc15482a3064a 0xd6c1ac8c5300aa 0x26c43a6863d1e52 0x249448b88cf0f76)) (q (w 0x11040b48929044a 0x248c1a49045123a 0x2a1a0c0c92d0a6e 0x119c5328a931b72) (w 0x4cc0988fde8743 0x1eac2d4463d8f42 0x199e66a86f50d0e 0xa8c333864315c1))))) (q (q (q (q (w 0x845d087ef0552 0xe8448d85cf0c7a 0x14fc2a784eb115e 0x205c436857b0afa) (w 0x11040b483490302 0x1a9c4928917119e 0x14dc491892d044a 0x24a421d9045123a)) (q (w 0x336c4298e788303 0x41346a78f368693 0x1ec21e857d09d6 0xe8640b87c9119e) (w 0x1e221a4c2bf0691 0x3dc220c1251c2a 0x50415382a10f56 0xd6c1ac8c530bea))) (q (q (w 0xe843dd89b10e9a 0x2cb41a4887300f6 0x24b4492891702d2 0x39121a4c923044a) (w 0x13f46ed89e706e2 0x31ec6938f108743 0xd6c1ac8fc70aee 0x1eec4d88a07101a)) (q (w 0xe843f887e7145e 0x22bc1a4888f09fa 0x1b2448d8c4f2092 0x14dc0c0865f0dfa) (w 0x1a9c4968925122e 0xe820c0d045123a 0x23f403e892d172a 0x23f432f85f30302)))) (q (q (q (w 0xd2644787c50302 0x13f41a486191251 0x60447e807d0f8a 0x6045df4349911e) (w 0x14de00681108743 0x246c2608e0b0741 0x24b4822891d0692 0x173e7db8d108693)) (q (w 0x19543ab85332081 0x2ec230cc8cf0ca6 0x1bf430c8d890302 0x15fc49683490742) (w 0x39e20c0c18111fa 0xd621a4c4450896 0x3eec7a343a184b2 0x247c49686ff02be))) (q (q (w 0x28c42f289210302 0x24b40c0891f0dfe 0x247426180dc82bf 0x1bfc0af892302a6) (w 0x57e4968181123e 0x2ce20c0c0ff1255 0x15245c4457f81be 0x152430a46198a7e)) (q (w 0x175c0348f3a8ccf 0x1fbe35285a71f56 0x17542eb806908ed 0x2e4c1028bbc906b) (w 0x2ef41028a029463 0x280e7eb8e78840b 0x145481780d10929 0x389475288091406)))))) (q (q (q (q (q (w 0x1aa42d38bf311fa 0x12fc07f89350c0a 0x13843514a8788ce 0x35606880d5096e) (w 0x136c81080d90d45 0x119c06a8495092e 0x407206ac5a70d52 0x18b46c044db8d52)) (q (w 0x39e4570cf9b09c3 0x3a9440480d509b6 0x169c47e89291c4a 0x233c07f86050bfe) (w 0x2e5657b857c9713 0x1cb25c4cb891269 0x190c2a78fed0772 0x307c2ea88af0412))) (q (q (w 0x169c35484ad0262 0x5042718c809763 0x409c27444e38242 0x122c7cd856702b6) (w 0x12620adc467091e 0x213c275874d1942 0x186c35686b913b6 0x56c72285b9125a)) (q (w 0x136c23384e3115e 0x24a47128ea51012 0xee453b448f8b4e 0x2ec42f785f9091e) (w 0x23f47128ea51012 0x3fc2d385ff0c0a 0x223a247cb89126a 0x13ac2818499020a)))) (q (q (q (w 0x1ae442389d70da2 0x16e4496861b0d5a 0x153c24744e39c8a 0x119c271815b115e) (w 0x2ec426d85ef0bf2 0x23f47128ea51012 0x169c2ff89290c0a 0x56e5c4893501fe)) (q (w 0x56e0ad8a87123d 0x405c24a8db91d59 0x2fcc5018515205e 0x123e25f86a908ce) (w 0x2da2053c427014d 0x30c2271c07700e2 0x105c07f89350d52 0x23f24edcfef0836))) (q (q (w 0x24d4302862b1dfe 0xfbc2298a0381fe 0x276e4ed8f0713e2 0x247c275842b14a1) (w 0x146448c8bd693e3 0x13ac2ff89290692 0x276e4f889db125a 0x6fa2bcc54f0af1)) (q (w 0x37449149f18132 0xd244948a518bd6 0x276c49585890b1a 0x24643e28b7e8693) (w 0xd2428a85191236 0x24ac0af86b909d6 0x2bcc48e434993b6 0x16344ed892b0692))))) (q (q (q (q (w 0x19ea1a4c91f0b12 0x57c35c82bf1296 0x281c368861b0602 0x1154406880b13ae) (w 0x13ac215857d08a6 0x1ae41e9856f07de 0x276c495834902be 0x2bc014814288a7)) (q (w 0x119c259402980e6 0x202a057c6a70982 0x10ac275857d1506 0x39e420b80af123a) (w 0x15bc2298535207a 0x57c36583ef0692 0x9e2229c9db1256 0x10ac27585491682))) (q (q (w 0x276c495815f0692 0x105c057853494ef 0x12c2543c3ef07a6 0x57c27584b18a3a) (w 0x7241aa863c95e7 0x15e409e88af01c6 0x12cc0b083a3022e 0x1a9c46786b302f6)) (q (w 0x57c2be88170e9a 0x29a4140835a82f7 0x249448b81170dea 0x205c3dd880f0d72) (w 0x57c2be880b140e 0x2b44192817a86ab 0x275c26e84550a72 0x114c579857d101a)))) (q (q (q (w 0x39e426c842b09d6 0x1b2c1a4856f150e 0x24ac1f7903d02be 0x5ee53b891d13b6) (w 0xbe45fe868b07cd 0x24aa1a4c6b90dea 0x4846f4415b82b6 0x2c742a58e6488a7)) (q (w 0x15a473c445589fa 0x4c440444dd8ace 0x15e62a7857a8a73 0x9fa229c54f08a5) (w 0x31643e7427f8792 0x152c21685729013 0x276e0408c788ae7 0x5ee2cf817b0b35))) (q (q (w 0xd9607b836508f5 0x388253bccd514f1 0x35341354a87873e 0x1c242478bee95e7) (w 0x57c49486cb0d92 0x123c7a38922891f 0x257e085895e891f 0xdaa5a0cd251245)) (q (w 0x2bc54987bf01a2 0x2e26626815e96ff 0x2a4c4e0895f0a75 0x57c3658b890a7e) (w 0x1b242478703123e 0x153c54c4bb189d6 0x45c0988a99915e 0x2bc54987bf06d6))))))) (q (q (q (q (q (q (w 0x14fc0594bbd919e 0x125c1c18bbd177f 0x1ae423384eb1762 0x1c0c48f8b4102be) (w 0x7525d8c6c9091e 0x50c12c811900ee 0x331c1ad8359027a 0x1243dd874d0eca)) (q (w 0x223c37b895f10da 0x2e24457850309de 0x38c1be853f09ba 0x36e4116849316fe) (w 0x249448b8b411762 0x57c35c8467119e 0x1b242478703123e 0x9fe13f838683ab))) (q (q (w 0xe7c512813317da 0x124c6dc86a7150e 0x140c5c4476588ce 0x57c3b2895f111e) (w 0x7543648703123e 0x2e223b2c53f091e 0x247c29f876509d6 0x1d9624786c90e06)) (q (w 0x257c08b8919194d 0x38c3b28a930f7e 0x12c473c476582be 0x13ac0af80af0732) (w 0x1764104873a8963 0x22bc73c841d0ca6 0x125425884dd09ae 0x247c0ea876502ca)))) (q (q (q (w 0x57c364848f0e06 0x4cc29c41d588ce 0x5660ac8c44883b 0x2f72247c54f0aed) (w 0x5429b44b18a3a 0x7560ea815a89bb 0x32d229bc51d1e45 0x13040ad45399a52)) (q (w 0xe0c65d415b83aa 0x36e45bf822c83ab 0x166239dc4670982 0x10b42a64765839e) (w 0x257e35c8f8a8a9b 0x375a5c4c2970cb5 0xfe41c24bb18b4e 0x19a47894bbd807e))) (q (q (w 0x3f825eec5d70472 0x15242024c1f8d72 0xc441348e1a880b 0x30c6078889684d3) (w 0x143628983c10a19 0x10a289c47115e9 0xcdc44a4af585de 0x16ec13a82f2988b)) (q (w 0x33ec479427583fe 0x165a63cc1dd03c6 0x253a335c6690cd6 0x1dfc1b44c818c0a) (w 0x3fec3f14cfd8b7a 0x33f667e82010fc7 0x23ca64bcc970d59 0x11b45aa48f383c6))))) (q (q (q (q (w 0x4c1c08ff896ab 0x20144404d498402 0x93432d48059222 0x155e2ab8a669103) (w 0x40e08181090fc5 0x375e48180571209 0x25ca6f4cf9b0b71 0x360270dc96300ae)) (q (w 0xb5a710c3ff07f2 0x303a725cb9b049a 0x392443583571d66 0x1fec3fa8b450f76) (w 0x13445804c0f8d72 0x1bd414086610822 0x213c3dd83570dee 0x1b2c6448845140e))) (q (q (w 0x2b4435c8d5d07d2 0x3ab642389d70662 0x3ae628a85211d21 0x2da277fc0f10285) (w 0x33ea037cc4100de 0x347e3158d811a3e 0x341a0f1c1e31e71 0x9ec5e34d0788a2)) (q (w 0x13bc5244f079742 0x292670185770af6 0x20ca1b2c3650905 0x1b4a419ce2b1432) (w 0x3c4e19a835704ba 0x3c8e28a85211081 0x2f7e19b8bdf06ad 0x116c0948b5705f9)))) (q (q (q (w 0x3cde0a781c296af 0x343a2dfc5bf11e5 0xb540ac4d0f8a46 0x383e2958e0e82b3) (w 0x270a6fcc6ff1bf1 0x11b480b49c38dfe 0x3cee26290129e73 0x12c27a3c4671f65)) (q (w 0x2e3c06444b188d2 0x2ae0f180aa8193 0x26fa004c1e30011 0x1a3c78241e3888e) (w 0x2e3e1cc9022937f 0x338a31ec6a90c79 0x1abc7744ce38c1a 0x2ade2d38ab68d5f))) (q (q (w 0x1e22a3c38d0a8d 0xbc437840798556 0xf861f08e1685e3 0x3f9237dcfeb0df5) (w 0x4943994e1781e6 0x36466488d908e67 0x1a774c0f91259 0x11e436c8e1d0c36)) (q (w 0x1e19889d706e2 0x11e62d28e190699 0x19f42eb82891679 0x14642af8a948513) (w 0x2a5619a8da68db3 0x355a5e9cbd3108d 0x11142144d57866a 0x38762f7889c9c33)))))) (q (q (q (q (q (w 0x22c00c80631569 0x3c1600987e2956b 0xd9e73d83670fa5 0x169c74c81fb1db9) (w 0xd9c0678e2c9cf7 0x11f41d484f31056 0x3924517845b1542 0x154437b40cf8bf2)) (q (w 0xd840674367878e 0x103c35c88471542 0x1ab44228a071396 0x39f41b340cf88b6) (w 0x4bc75780ce86c3 0x211c724893f06c2 0x281c20789910d72 0x116c35688451396))) (q (q (w 0x17bc72780571b92 0xd9e2a7872c819f 0x2a8635d84d10da9 0x39f64b4805712b1) (w 0x332a74cc16b1801 0x1eec27d86b91e26 0x332e43289d710da 0x50c0a081251d5d)) (q (w 0x34a41e384e31dbb 0x10d46824f5d8a96 0x2e8465b813c9a0b 0xf1c76e807700e2) (w 0x13e427684fb0f9e 0x1c7c757896e9f17 0x3ece76e807700e2 0x3eee29583470331)))) (q (q (q (w 0xde081803705e5 0xbe225dc3390975 0x2d447b7430b8616 0x3d427ebc2010706) (w 0x169c1338019073a 0x1c046c64f518d4a 0x5ae0b586f49b1b 0xa22649c1051925)) (q (w 0x1aa410081fb1af6 0x3f966c08d7f0b4e 0x17242e38d651b2d 0x39246548e3e9acb) (w 0x155409487f5181e 0x4fa607c6150aa2 0x82a03ac07501ee 0xb3c16686871e26))) (q (q (w 0xb3e2268e888417 0x38fe02b860112b5 0x14ac2d08c0903c5 0x3b2458541e3839e) (w 0x265a7f5c52b039e 0x3fe637f8fed9616 0x25ac2958ec91812 0xb3a809c1cf00ae)) (q (w 0x3fe42d042cf888e 0x14ac7649013059e 0x3eec4914ff9839e 0x3fb2809c0e301f2) (w 0x15c4b58ff90986 0x1c047048a8e9fdb 0x3fe426189971fda 0x379a7f6c05712d6))))) (q (q (q (q (w 0x383c5854de7829a 0x3fb47448561202f 0x25ac7fc84c3132e 0x157480b4fed80ae) (w 0x3fe426189971fda 0x265a7f6c05712d6 0x12fc0f186ff1fd6 0x8e20f1cfed12b6)) (q (w 0x16dc795807f0432 0x3e1c37483410602 0x1b0c75483d71386 0x3a4c16788570216) (w 0x16845068ec91926 0x18044cb86ff098a 0x3fb44ad81e312d6 0x78e29588e9039e))) (q (q (w 0x1d7419280e31df1 0x14fc36184df0dda 0x14ac454859b1d12 0x1bfc5068923098a) (w 0x15c4ad8e3f132e 0x6144e142cf92d6 0x1bfc46682cf1bf2 0x256c71f8997098a)) (q (w 0x21d2167c96b00ae 0x16840c28db70d1e 0x131429586ff059e 0x15c4ad8e3f132e) (w 0x256c4cb8df912d6 0xb3e4b580571c7e 0x158474488cd2005 0x23a4658873b045a)))) (q (q (q (w 0x130c37f803d0a56 0x289c1ad475d859e 0x26542cb82af0a7e 0x233637f863107e2) (w 0x15842cb87612015 0x1a6435b88cd1d12 0x614466cdb70de2 0xf40f1887f0a56)) (q (w 0x289e37f82cf0986 0x265449182af09c9 0x12042258325068e 0x22a42cd8e890a7e) (w 0x14ac0718a270b42 0x1bfc01e81e310fe 0x238a240c2cf0986 0x161c4f6819101ae))) (q (q (w 0x402a06bc4c30ac6 0x1a6406b8d990746 0x14ac1f883f30dd2 0xf2426186ff007a) (w 0x14fc07c8ef881af 0x1bfc261852b0b2e 0xd1c4918325059e 0x3bc20c8c75d12b6)) (q (w 0x12d403d82af022e 0x40c420b84e5932a 0x64406b8e890ac2 0xf40f1887f0a56) (w 0x120416784c30dfe 0x1bfc261803d119a 0xb3c0f1887f0a56 0x2a3c31b80ec81af)))))))) (q (q (q (q (q (q (q (w 0x35c4cb852b0de2 0xf246cc80528323 0x33fa029c6990d1e 0x14c29f8191064a) (w 0x1e62029c2cf0d6e 0x6441a080ed1f0a 0x35c4cb8f7511d2 0x1114272405380a6)) (q (w 0x3a242b085970ec2 0x21fc295803d00a6 0x2c2a029c2cf03c6 0x35c4cb80ed8e02) (w 0xc9478f405380a6 0x112c3789013132a 0x21fc29583f107e6 0x164c25f895b03c6))) (q (q (w 0x2a420c8c2cf00a6 0x14ac0c88e891d6a 0x178a167c0d7132e 0xf4c36184571dae) (w 0x3b42ce8191059e 0x14ac0f180d7132e 0x3e1c31587a88323 0x78e2f18b0b17a2)) (q (w 0x14c07688e90b2a 0x78a167c0d7132e 0x3b416781910b02 0x23a406b899700a6) (w 0xbe410582fc80a7 0x328c2de40d78006 0x70a076cf950b76 0x1e440a6818f04d2)))) (q (q (q (w 0x245430089028323 0x82e2af900483c7 0x1d644ba8563118d 0x14fc6b042cf8506) (w 0xb3c094879f168a 0x73c05e4341925a 0x1ec16e8885107a 0xfb4071813b00da)) (q (w 0x1484249849507f2 0x25921f9c4c308ce 0x68c04983f317d6 0x484546874b0ec6) (w 0x231c743879b0f3e 0x158c2ae8561059e 0x2512049c2c70a7e 0x17ac4cc41a388b6))) (q (q (w 0x16a21f9c9a9059f 0x1cec08b8525107a 0x24c16388fb0f7e 0x120648a82ff125a) (w 0x3a1c41a83fd0189 0xe642cc8d950cb6 0x12dc25a8dff0d3a 0x18f404081cd205e)) (q (w 0x45c4e943fd91f6 0x231c2f5899907fa 0x197c240896517d6 0x24b404984c30d4e) (w 0x3462049c91505fe 0x259403d82af1dd2 0x26a40498481110a 0x24e48a82ff13aa))))) (q (q (q (q (w 0x3a1c2348c8d0279 0x13142cc844d088e 0x20f44b28525039e 0x24b416385a90e82) (w 0x24c4ba812905fe 0x1ec47948885122a 0xa0c3cf874b139a 0x25d417f8341125a)) (q (w 0x37ca1fec9150126 0x2e2c45388c70a4a 0xa0c3cf8b451fc6 0x131406e89990682) (w 0x4a417f892d12ca 0x15bc7c8809312ea 0xa0a1a0c91507fa 0xd0477483ab0f3e))) (q (q (w 0x24b404989750252 0x2662049c91505fe 0x1d2c0a043418be6 0x82476f43fd8252) (w 0x21ac17c82fd0d0e 0x4a42d383fd0f3e 0x1f44cc879d0d4a 0x25d21fec0930be6)) (q (w 0x180c4d483fd13aa 0x205c20240938126 0x26aa1fec7430e9a 0x260a202c093019e) (w 0x3bf2202c4051da6 0x3ffc69883c9001a 0x22c69844818b4e 0x2ef40fb834c89cb)))) (q (q (q (w 0x169c23c8d810b76 0x16062f2898e88f3 0x1aa42b38f4d0979 0x117c716458788da) (w 0x1d06241847d08ba 0x33423aec71b1f89 0x141422147638a62 0x1f44da444389e6)) (q (w 0x1e760ad891a8f33 0xffe13b83ff0c81 0x1e723d4c3a317f1 0x141430b479d89f6) (w 0x190c52a46178c46 0x2194251838b0bb2 0x37ba41ec15f0fea 0x128c2d987fb0d9e))) (q (q (w 0xbe41c681ed0d12 0x1dac1e3823b1952 0x2d6c75785051c2a 0x11ec58180e901ee) (w 0x245c4928ba31472 0x7b60af89210252 0x38c45a2886b1ddd 0xbe434382cd1cd6)) (q (w 0x1fec4d8815f124a 0x15449085c30252 0x20f44eb87fb0e9a 0x246a11dc1290412) (w 0x1c0c4d8887503da 0x228437a891f10da 0xe2c2ec86430d72 0x57c11d84a3025e)))))) (q (q (q (q (q (w 0x206c51786a50b86 0x7b60948209107a 0x8ee19582cd0b51 0x30323b5c1291755) (w 0x2d5c080483d8252 0x50409e804d009e 0x1600080050252 0xbf417c805914e1)) (q (w 0x143a189cd1396 0xa8c19b82410e7e 0x20f44d0835b06b2 0x85a002c1290476) (w 0xa8c5e3876f13ca 0xbe44d0835b0d0e 0x273450387b905fa 0x8ec49287430e96))) (q (q (w 0xec40a0404d82be 0x2bfc4928005009a 0x3952027c15f0252 0x4aa02cc9cd1396) (w 0x2da410b8d71168e 0xd6c1518bc70ede 0x245c02780590f62 0x1402680230476)) (q (w 0xcd40948aff124a 0x11a481f404f82be 0x131429284950b32 0x2d6c5d7891b0a7e) (w 0x2ac45a281cf16d2 0xa8c3cf8873178e 0x13c5ae82fd055e 0x8ec48b8919066a)))) (q (q (q (w 0x13409e80e30046 0x1dac48f8925000a 0x136094815f15fe 0x187c2068aa1078d) (w 0x2de45af805913ae 0x1a1c3d887b31c4e 0x1402685a906b2 0x4a40af8917124a)) (q (w 0x3acc1ec8e30800b 0x1ae44e68a0705fa 0x13e1bf849a809b 0xf1a095cf1b1825) (w 0x2f8441e8e270a12 0x72c447891906b2 0x15542a888af02f6 0x4a430a86090a7e))) (q (q (w 0x57c48b8925098a 0x5ee00289290e06 0x26c42e2886d0de9 0x116c6b282fd16ae) (w 0x3abc1d542418252 0x21b41b083930763 0x1e6c3cf89b11c92 0x2fb40f6440d8d72)) (q (w 0xe2c20682fd0412 0x116c4948225122e 0x248c30a85550252 0x24940af86b90482) (w 0x1bd416687dc83db 0x21ac78982f906c2 0x1ec442a89b11c92 0x2d5c3fd87f5168a))))) (q (q (q (q (w 0x15540f684a300b2 0x1448b86b90c2a 0x5ec48d845b02be 0xada002c129124a) (w 0x2bfc47e417b857a 0x62002c00503db 0x72c60342b78a32 0x144ea891c86c3)) (q (w 0x216c22c8de0881b 0x13ac0c786d11192 0x2ef41c0861b02e2 0x2d442dd847906e2) (w 0x72c31e81fd0086 0x169c26186a70d96 0x1c40ce804c88f3 0x1ecc778823b13ae))) (q (q (w 0x1ae41ad81210f62 0x128e2838bde809b 0x223c23cc4792085 0x13445784a30ac6) (w 0x10344948925119e 0x56c48d815f0d72 0x1448e81ed044a 0x128e5ad8ab0809b)) (q (w 0x1ae4467856308f1 0x7b40ad891b02be 0x10344948005123a 0x198478d86d088f3) (w 0x219c4db86f50ab2 0x48411d8a6910b6 0x1dae15482a30d72 0x11e444789191b79)))) (q (q (q (w 0x2494026876b115e 0x246c2068929122e 0x57c002891d02b6 0x16206892917de) (w 0x2a62026c7090d69 0x246c27d8117083a 0x1448f815f02b6 0x107635c8bbe881b)) (q (w 0x26c41a4ca070691 0x11e640b880d1016 0x21cc15f81c913b5 0xcd41aa842b087a) (w 0x22bc5758be1111e 0x2cc29f854f096e 0x1ae40ad891b09f6 0x247c23686a702be))) (q (q (w 0x13ec5df4355800a 0x56c206891b02c2 0x247c353815f0d72 0x29421aac355000a) (w 0x1b2c1aa89290e12 0x1321aac00502be 0x140af86cb0cbe 0x21cc40987b88ed7)) (q (w 0x247c14e82bf06b6 0x3d0c1a647dd800a 0x1a7401a80330ef6 0xce0fe80ed0472) (w 0x88c4d88f0705f9 0x1b44019885f0412 0x34365861b0c5e 0x6943bd40338042))))))) (q (q (q (q (q (q (w 0x393434e8199032e 0xcc2e085bb177a 0x245c4928e790a6a 0x223c0fe83550d96) (w 0xcd41928ae915d6 0x2cc2a788af17c2 0x1dac49487dd0d72 0x57c48d84fb0d4e)) (q (w 0xce002891f02b6 0xcc31683810b81 0x1a9c3b5892903fa 0x3b62a780b28067) (w 0xce49180331a49 0xe6432990190c31 0x65e3538005123e 0x2e5c3f8874d1f65))) (q (q (w 0x57c27d891708b2 0xf3a0ccc005123e 0x1d143a18eaf1166 0x12dc08b8fb31b6a) (w 0x1a9c4908ba30332 0x1448f815f09f6 0x66648b8925078e 0x66431683811b01)) (q (w 0x152c0cb801307ba 0xd5462780b30a7e 0x13ec353876b1252 0x57c35c815b1236) (w 0xce0198005123e 0x3a42718ef51b21 0x1d344eb813d0282 0x2db440b880d0f76)))) (q (q (q (w 0x247c3ce815e832f 0x2dfc6884199800a 0x1e8482141a588ce 0x245c4678197022e) (w 0x1448f80330332 0x88e0af815b1236 0xf1c6708eaf1791 0x12400c83dd0bca)) (q (w 0x248c22c836d0736 0x238c25a83350a96 0x2cc62787a1096e 0x88c35c840d17c2) (w 0x2494467815b1236 0x664353815f122e 0x1448f83550066 0x247c0cc815f083a))) (q (q (w 0x1ae40764033800a 0xce01983008447 0xd3648e866702bd 0xce002891f0066) (w 0x1a8a1aac33713b1 0x247a06fc0df102a 0x3d021a6c005069a 0x247c115880b140e)) (q (w 0x10360af891b000a 0xf1a29ac80d1a09 0x1d3446d86199f66 0x249437a886d10ca) (w 0x190c0af86b9122e 0x152c48d88110ed7 0xcc260840d0a86 0x332a3cec005123e))))) (q (q (q (q (w 0x34147ae4813904e 0x26c43a68a3b18a6 0x249437a886d10d6 0x150c0af86b9122e) (w 0x190c442c005123e 0x10343ce89211b12 0x130448d8005123e 0x2f1a206c033069a)) (q (w 0x29ec0cb8ba11dea 0x325440b87bb11ce 0x65e5b6880d13ae 0x1e7620685a717dd) (w 0x66400280b3123d 0xd6a457c15f0d72 0xf3c50388b39936 0x203440587bb11b6))) (q (q (w 0x66448b8925102e 0x1ae401984c11236 0x1f7418043cf82be 0x10ac3b581990d02) (w 0x152c2a183cf190e 0x246c002891f115e 0x169c49080330982 0x2e8c01986b302be)) (q (w 0x24a41a684c11236 0xcc20685a70f3a 0xf3e46d8534869b 0x57a206c34d1681) (w 0x248c002891f1cde 0x34145fe4535869a 0x11e6627823b08f2 0x10d41b98b5b1651)))) (q (q (q (w 0x2f1c558812509c6 0x11e408d832b17fa 0x2cc19a88850c9a 0x249435c8be1189e) (w 0x248c002891f122e 0x130448d8199069a 0x57c0198535123a 0x1b446f18ce088f3)) (q (w 0xd942a18a9710ba 0xe5421a83a7189a 0x2ac21d3c6b9071e 0x281c3a08b5b1fa2) (w 0x202c1958335145e 0x1ae46438b21101a 0x1dac21d83a68ed7 0x246c1cac38f072a))) (q (q (w 0xcc2d581990982 0x245c0af8005123e 0x14d448e8479124a 0x161a68923081a) (w 0x47c75740339f46 0x1f3c27181430282 0x15ea0afcc5b078e 0x15340af4199885a)) (q (w 0x6020afc5451a0a 0x48c2524181800a 0xe9e2a48d9a869b 0x1c1c43982bf0cf5) (w 0x28ec48f81ed1a2a 0x2d4c30d86cb109a 0x190c42389d7000a 0x1036002892b0d5a)))))) (q (q (q (q (q (w 0x1aa42d38e350f11 0x23545f786491966 0x364c321840d1252 0x245c35c8ac116a6) (w 0x211c4eb884f1362 0x2a8c4268a3b0ae6 0x247c3568845140e 0x3912206c0051256)) (q (w 0x2e5c23d83710bde 0x24b4002892b1236 0xf7458044798cbe 0x245c4928a030bde) (w 0xa1432f80051256 0x1a2c34282f70dea 0x28bc42789b108f2 0x213451d8573108e))) (q (q (w 0x1ab44228a071546 0x14495891f02b6 0x24ac480840d125a 0x3b2c781440d800a) (w 0x284c35485a71762 0x17fc2fc893501fe 0x1449588cf1202 0x13ec27e888f125a)) (q (w 0x56c48d840d09d6 0x24b207fc91f03da 0x3fc48e8fef074e 0x3fe002892b123e) (w 0x7b6671827b1679 0x1bd2206c8b114e9 0x48454a44799376 0x76c501453586b2)))) (q (q (q (w 0x1ab442787bb1732 0x24ac07f8fef02b6 0x20cc1ad40ff800a 0x13cc58045458822) (w 0x151411f8c950a0a 0x281c78989b70822 0x21143dd89b113ae 0x1ab46c9884f108e)) (q (w 0x393c48e815b1236 0x249407f892d0d72 0x14495865f122e 0x3c22002c1810b86) (w 0x1401940ff824a 0xce07988a2800b 0x2a920adc6c70645 0x96472841818e02))) (q (q (w 0x2a8c4148e030af6 0x28ec1ac8c69193e 0x211442687bb140e 0x2b3a191ca63109e) (w 0x3f42a2c2c7065e 0x145c2938cee81fb 0x213c3dd85348a9b 0x3ff400c45358d5a)) (q (w 0x169c6bc46499e72 0x1f7625f90068f3b 0x1de636082cd0ef1 0x20ce30080cf12b1) (w 0x382439c7011555 0x9543ed84690626 0x28404f80991992 0x952442c8e5037a))))) (q (q (q (q (w 0x27c66484b1062e 0x23447280a10376 0x377461141bb811e 0x128422c8da4911f) (w 0x219c44744a1960e 0x14fc08b818d0942 0x62444281bb0386 0x5f40e4808d0112)) (q (w 0x159466444a1811e 0x4c43ed488f8abe 0x22c64b488af8266 0x70c44789770942) (w 0x2340e488850376 0x5f40c48089011e 0x15a42b38cc88377 0x3ed46b689848943))) (q (q (w 0x11a4235836d1992 0x25a46d286930d3a 0x239444789770942 0x15244fc85a8910b) (w 0xe1c81548c99bba 0x1262466c4471992 0x1741c387db01b6 0x23244bb88cd0186)) (q (w 0x6241928089011e 0x6fc4588117031a 0xc441a8809f110a 0x5f40c681bb04d2) (w 0x23c0e488e50312 0x2dc21440db8112 0xa4414b806b016f 0x4cc00c81c50736)))) (q (q (q (w 0x292c0c987db02a2 0x27c06d80890392 0x6fa0bec08f0942 0x12840be817f115e) (w 0x27c044808f0392 0x263c333897682fb 0x374a0bfc5310a4a 0x62668688a1053a)) (q (w 0x6ee223828d0185 0x1940dd818912ed 0x1f6c00c81b100ba 0x72404f817f1496) (w 0x544047808901b6 0x2de03080b68313 0x2dc03584170185 0x71414882970516))) (q (q (w 0x1f6c0a880190312 0x7240bf8a4b0326 0x27c06d8089011e 0x1d1a0bfc17d12d2) (w 0x17c14d41898a3a 0x6dc0d9856b016a 0x199c4c7405f813e 0x17c0c980b58a62)) (q (w 0x223c4bb817d12d2 0x36c0c48cc90846 0x17e0bf808f0392 0x17c3ed80b51495) (w 0x25a40bf888f12ee 0x22404781c902fa 0x56466e405f81b6 0x53c0df866712d2))))))))) (q (q (q (q (q (q (q (q (w 0x12843338968816b 0x14944c78977016a 0x9540a781930a62 0x22404688e500be) (w 0x36c0c48cc90142 0x25a202fc08f0392 0x128408b89771d16 0x7240e181bd111e)) (q (w 0x4340028179011e 0x17c08287db0132 0x34344b440b58112 0x36e44784a112ee) (w 0x16646f584c51319 0x3434321886d12ee 0x27fc4b484291362 0x12c408b81331992))) (q (q (w 0xc7406d81bf0582 0xa7405c828b04aa 0x5e40c5808f0392 0x1f6c04c810d000a) (w 0x2d4044805f020a 0x263205ac08d11ca 0xe1c23485ff1e76 0x111c2288cc91316)) (q (w 0x2d144368fa912ee 0x25a40c1879f1362 0x45c099805d13fe 0x5e404781c9037e) (w 0x1f6c04c810d000a 0x2d4044805f020a 0x25dc3b88968816b 0x1405a888f0942)))) (q (q (q (w 0x17e047805f021a 0x2c1c29f81291371 0x15c4c7827910ce 0x17c4ac888f12ee) (w 0x2d604784a112d2 0x2ae416a818d1821 0x332412a87db0d8e 0x2394050809f0132)) (q (w 0x2d4044808f011a 0x6ec76889768173 0x1f6c099805d12d2 0x53412a81171992) (w 0x70c79b81c502a2 0x2340e488e50172 0x17c4ac8089011e 0x3b4c4b440b9816a))) (q (q (w 0x111c03589770266 0xa2c05b80c3082e 0x239412a81450522 0xf9c1d883c680d7) (w 0x190c37a886510d6 0x185422385510852 0x3b4c4c789770d72 0x4cc4b4805708b6)) (q (w 0x9341608a53022e 0x24ec4c3840300d6 0x303c74d406b8092 0x1b64381898b1ffe) (w 0x1ae422d893b130e 0x33c4c68057131e 0x3a6a05bced312ee 0x262c32d8c0f0bbe))))) (q (q (q (q (w 0x1a7476a80b708a2 0x64c27480e30d26 0x9341848311063a 0x2d40e4893b130e) (w 0x263c35c845b02a2 0x3b4c4bb851900ae 0x332405c805f12b2 0x3c4c09540b7811e)) (q (w 0xbe43dc885d059a 0xfaa06dced50756 0x1df430f847b148a 0x3abc7168b69078e) (w 0x262c06d80e901ee 0xa2c061842b08a2 0x155405b825504f6 0x263c4bb86b90c2a))) (q (q (w 0x25a402b845b1da6 0x4cc02e806700ca 0x133c0a881bf022e 0x261c024806b1992) (w 0x23c04281c91276 0x2e405a805f12b2 0x902032c8e5011a 0x15c4c7806b8d72)) (q (w 0x22c7e688de810b 0x9a40a280c3088e 0x20c672818d067a 0x364044808f0442) (w 0x2144c286a505fe 0x3a7c04487db11ca 0x3b4c4bb80cf131a 0x36c671408392d2)))) (q (q (q (w 0x21ac78986f5050a 0x2141d587b910ba 0x3b5417c82fd059a 0x18542a885550106) (w 0x25a402b898f0d72 0x5340df81170262 0x261c03287db0f22 0x17c4ac81c91276)) (q (w 0x17e05c80b50112 0xc64070818b09d1 0x9543ed8471063a 0x27c04c81b51992) (w 0x2e402f81b90142 0x2340478089016a 0x3acc670405f91ca 0x26dc37a841114f2))) (q (q (w 0x10443308ce080cb 0x26dc37a83571aba 0x1e5c50387b310be 0x2db2041c78f151a) (w 0x3cf47b5408596c2 0x18403f84291212 0x111c05e888f00ba 0x14642948cc90142)) (q (w 0x4dc0b340b58396 0x239444780c10322 0x332405081cb088e 0x127402f85190a52) (w 0x3cdc0bd8bb4816f 0x6443ed80811212 0x2f4472888f0182 0x332405081cb088e)))))) (q (q (q (q (q (w 0x2e602f85190a52 0xc1c0a386a1006d 0x63c0a781b102f6 0x2ea400280b904d2) (w 0xd404080b712d2 0x14ac4c784eb0fb6 0x111c0608191017a 0x146466480a100be)) (q (w 0x23940e58529111e 0x13a01ac05f016a 0x10144b240378a42 0x356c657404f92ea) (w 0x42c08287e280bf 0x2de5d08d28816b 0x240c05cc6c91209 0x1d0c4e687588183))) (q (q (w 0x36e3458ba481b3 0x3b9c3a2868b1481 0x338a070c0f91ece 0x1a14059412b97fa) (w 0xa1a0a3c5491ad6 0x29bc326821318f6 0x180402b896082f7 0x1d6458889b682fb)) (q (w 0x60e4d88c5e82ff 0x9c1ef8125080d 0x15f40a1845f08ba 0x2c46ed8b1d027a) (w 0x213c3a684fd01e6 0x213451d8847145e 0x10940de40b18d5a 0xfec320418b8382)))) (q (q (q (w 0x143e28dbe831b 0x64613082e0831f 0x6c627d85031129 0x25aa0d9c48f1169) (w 0x20cc4b441b59c7e 0x6e600a8e58836f 0x2d442dd837d0c7d 0x196c59e41bd8b4e)) (q (w 0x18fc0e2c2430383 0x9061388b548443 0x2ec44df8d1f1ac5 0x9e668f8df684d3) (w 0x1654143c8350d01 0x16ec10088908517 0xf2458c863f070a 0x1754121821f0116))) (q (q (w 0xa362d38b3d0bae 0x3dda14dc83906b9 0xa7c6338a79085a 0xb041938dfc8583) (w 0x205c0f38d0518b2 0x1d2c3a68a8d0f72 0x1f407c81430e8a 0xb0616d835883cf)) (q (w 0x144c00e4309853e 0xe0c1fd8d8086a3 0xd762d38bb71646 0xae16e80e70055) (w 0x4a1d8cf7b120d 0x1a1c6ae43818702 0x54c37f896687cf 0x235c12382d687d7))))) (q (q (q (q (w 0x101e0498982848f 0x3672214c05712cd 0x28a46ae44718d72 0x1b1c26c88d68943) (w 0x144e508857689b3 0x15ae4b48b091175 0x20fa2cacd2717b5 0x1ae45bc45df9e16)) (q (w 0x19065d7806e8c3f 0x1bc2330c44d0b41 0x1a747a646c78a56 0xe642b08bf3096a) (w 0x1df60998a868e8f 0xb723c0c3350f01 0x15c44b43e787ce 0x2b5c6eb4791912a))) (q (q (w 0x20d62838b149067 0x8b241cceaf1ce9 0x15a425e483f8a62 0x350c002485d8732) (w 0x14a428c8012910b 0x22be03d8bf0911f 0x22c628f85330ea9 0x1762466d0291b71)) (q (w 0x26da467c6530732 0x237e2da88d594b2 0x16ec2bf89dd1a15 0x19a412a83430b72) (w 0x169c3528d790caa 0x239e0e581c291c7 0x23f602b8c550809 0x3df2120c00f0481)))) (q (q (q (w 0x2e6c32d8d310792 0x1bf413c49018b4e 0x246637f80dc922f 0x17a448dc21b1d81) (w 0xb4c08382f2923b 0x119c2608492923f 0x275c3dc8caa9243 0x248e19a87450e96)) (q (w 0x249628183370109 0x20fc532810b1ff5 0x24ae38486c89253 0x21541048a071dbd) (w 0x24b635c8ad115be 0x3c62250c4a11649 0x2c444ff4935865a 0x12e429f81170df2))) (q (q (w 0xb5446b44b38966 0x21b423c44b98d8a 0x2686007838488f3 0x92412a8bc30bad) (w 0x26c45178478936b 0x2fea23ccb330f36 0x27fc59981170412 0x26ee2fb897e9373)) (q (w 0x1a9414385890fdd 0x255a143c0dd0b4e 0x15c4ab44298852 0x190c0f64589875e) (w 0x215c2d041ed8b86 0x33c41ab48578a46 0x2c0426a877686af 0x2ba26ac41119c6))))))) (q (q (q (q (q (q (w 0x24023bbc3990ad2 0x40d2480c6a50cb2 0x19a438449d988d2 0x16b62d68b5093b7) (w 0x1bba4f6c9db0b75 0x146c2348dad05d2 0x234480642e98d86 0xdd448148d19122)) (q (w 0x280e298889693f3 0x2df2508c14d038d 0x1d406b4a13866e 0x21543a189b100eb) (w 0x365c02c87fb0f62 0x351a06bc45b0252 0x30945ae4a278252 0x28e619b816a9453))) (q (q (w 0x2262520c0131f79 0x2452528c407160a 0x1d4c0894a539d2a 0x11a475085d48227) (w 0x29be24a849b0d3a 0x12743348ff71a85 0x16c06e8d590bae 0x1f641b787e306d6)) (q (w 0x29c617f86a5100e 0xe0c20f88111b85 0x1a74233849b0116 0xbfc5388c71021e) (w 0x1a74698481195de 0x204417f86a518e2 0x29c41b78d3094e3 0x2bbc17f86a51022)))) (q (q (q (w 0x22341aa89149023 0x24821aac9091222 0x119c057877d04fe 0x373a538c00d04ff) (w 0x1a741c383f91836 0x724688849b14de 0x5aa537c00d021a 0x226419b8fc10c86)) (q (w 0x22e403c887b14de 0x4a420386090d72 0x241c4b3807d0b12 0x1626352881105fe) (w 0x29be3a987430e49 0x2a4617f8fe90252 0x2a4454ac6671229 0x2a4617f8fe9075e))) (q (q (w 0x2044006827f0b12 0x16ec36d89da84ff 0x125417382ef11ae 0x3d422c4c5a701ba) (w 0x38da4edc6531f36 0x2d4254cc6a10912 0x1bba552c49b05de 0x954384833f1532)) (q (w 0x276c552848904ea 0x162434c86a108d2 0x169c7d58bed043e 0x204400b80dd04fe) (w 0x9fe7cd8aa4843f 0x9fc548ca911b85 0x20441cf839d08d2 0x2a4213fc2ff043e))))) (q (q (q (q (w 0x204410f839f05fe 0x169c2c485d69523 0x87c034827f1522 0x6f210fc6a51022) (w 0x11a4121849505de 0xe740348f9b156e 0x23cc57785a719fa 0x9fe48c8aa51fe2)) (q (w 0xbbc17382470379 0x28e444b41bd892a 0x4a451442478d72 0x28a2173c837048e) (w 0x72c0e78589944e 0x122413a82c305ce 0x8242cc81bd0d42 0xf4c7da841b0c86))) (q (q (w 0x3ffc7d58bed1b82 0x306c48c840704fe 0x33f4552837d11a6 0x15bc57786a50b4e) (w 0x87c7f888f305fe 0x1eec1ab8804837b 0xbcc19286f510da 0x1fdc12180bf040e)) (q (w 0x1a42eb8f530c86 0x1a9460d8fff00c6 0xf241f683f9001a 0x126c350869d070e) (w 0x6f47f8810d1a22 0xbfc72384070d72 0x1a6006821f0ade 0x2d3c103cbcd1119)))) (q (q (q (w 0x3f0213fc86d0f76 0xd5e484896900fa 0x275c1ab8c0b0c75 0x5ac1ac86430f66) (w 0x81c1abc6b9066e 0x18ee09480788913 0x26dc29f81a506ad 0x15bc723840704fe)) (q (w 0x81c7f888f3001a 0xbfc0de80691fe2 0x2c02034c005043e 0x2a8437a83e91966) (w 0x27cc4eb8c8916f2 0x8ec3d887b3140e 0x1ae4001835917c2 0x100c192834304f6))) (q (q (w 0xbfc2e181290912 0x15bc2038ff111e6 0x25a44288970840f 0x3fc417f8207120a) (w 0x2904192856f080e 0x11a4233803705e6 0x31c408780410d42 0x3fc457780690fc6)) (q (w 0x1410f8e47037a 0x10630e8b78806f 0x2f3452989091222 0x14942b784070d72) (w 0x1a67f882ff0a46 0x2cf446b824d1a6d 0x1a943f18d4b05a6 0xb0c17341bd8b4e)))))) (q (q (q (q (q (w 0x169c71d86431836 0x2f42c442078d4a 0x81c0ff85bb04ee 0x109c7a682091e7a) (w 0x38ec60d839d156e 0x3e6c5f981bd1f6a 0x169c1ae8b19090e 0x1a942c6859100d2)) (q (w 0x148428a8ff105fe 0x15bc29184070a4a 0x25a431d887c80d3 0x1a603480dc837b) (w 0x259a0ffc0191e09 0xd5448342079fd2 0x33c438e421f979a 0x27cc3a142779222))) (q (q (w 0x9dc03e813b04ff 0x174688803b01c6 0x15a40e98135001a 0x45c29f8419084a) (w 0x119c1cc877b015e 0x146c296820703fe 0x1a942ee821f075e 0x36b201dc2ff00d2)) (q (w 0x36042dd848705ca 0x169c35286dd0dc6 0x1a401d80dd0e12 0x95417284d88077) (w 0x19a47fb8d7f1bd2 0x4ee3ce85a70caa 0x13ac09d8d8914a1 0x294c5f041d38a76)))) (q (q (q (w 0x29440898d43122a 0xec68980dd03a6 0xbfc01b806909d6 0x14fc057403b800a) (w 0x3a4435c83990166 0x44c1038d43122a 0x63414440af85fe 0x175459e84170486)) (q (w 0x11424b41138ca6 0x1a7c34e82f31a22 0x1d7c5f083250226 0x1a427580af080e) (w 0x235a057c6a505fe 0x934169846b1a6e 0x194c71d8b3d100e 0x1a944838fd70ebe))) (q (q (w 0x194c09d41138b4e 0x37405781131b12 0x51a057c06905fe 0x2bc80041138252) (w 0x14c4086851d0a5e 0x1401b80690076 0x25dc6a18908806f 0x3bb428c81fe8077)) (q (w 0x740ff40698a52 0x4ee0e78660815f 0x4ec604831f015d 0x11343b2413b839e) (w 0x63639b8096828f 0x169c1468f791df9 0x21c404a8bd503a7 0x3bcc29f88ad111a))))) (q (q (q (q (w 0x1a9430a8b091426 0x241420281291222 0x65a04acdd71206 0x101404a890709f6) (w 0x240c48889051bae 0x5ca04ac003121a 0x2548008b8300ae 0x65e00282ff006e)) (q (w 0xdc17f81730129 0x180c04a4173800a 0x7fe002803705fe 0x262c30b8ee12029) (w 0x35c1c583930902 0x18542a881ff1336 0x25400186a5169a 0x13c00286b905fe))) (q (q (w 0x116c01b81971232 0xdc04a8b8302e6 0x12d204ac00505fe 0xe045a841739e9a) (w 0x372c1dd41978402 0xec40a0874914fa 0x392c59e41ff8c6a 0xb4c23788d715aa)) (q (w 0x40bc0cb87e31c3e 0x1a9417f874711e6 0x2cf210fc5a711a6 0x235c72582d7049a) (w 0x1f8c77e82d3079a 0x9de35284810b4e 0x65c2dd83cd0441 0x87c25782770402)))) (q (q (q (w 0x1c24240874711a6 0x37417f86a50b4e 0xbfc01b80951772 0x191c396421f800a) (w 0x1417f8bb88443 0xf1c216872c84ef 0x313c0018fb31eba 0xd6c1528c668587)) (q (w 0x281c3dc8cd50df2 0xb5e00187430e96 0xb5c392811b0585 0xa7c66a81a085af) (w 0x1eec503835b06b2 0xdcc40b880b1b66 0x266c4b082d71a0a 0x1b2c6c486030c86))) (q (q (w 0x3dec10f803704ee 0x68610f80dd0dfe 0x58405f811703fd 0xa641b88bbd0072) (w 0x2d440f98d490fee 0x335c1c583991736 0x22b431e81730402 0x190c39683670a7e)) (q (w 0x2444483843b1b12 0x25447986a50342 0x87c37f82770b4e 0x1417f803701ba) (w 0xe4c2a88ee0812b 0x35c30a8b4d0c2e 0x25ec483901508b6 0x1ae4333897712ae)))))))) (q (q (q (q (q (w 0x14001804f040e 0x1ee4654835a82e7 0x1d0c3a58ba1139a 0xf1c31e8fb30042) (w 0x152c69488ad14f2 0x3b419a832b0a7e 0xf3c6278be10166 0x240c48a84fb0d72)) (q (w 0x368c6a188cb121a 0xc0b9849d0076 0xbfc6898ff1006e 0xb5a0b9c005012a) (w 0x68645688b5117e 0x8041c2863d07ba 0x19a46c08d7f03ba 0xbfc6c4854f0c86))) (q (q (w 0x21ea0f9c53f01ba 0xe408b81ad00f2 0x5843398675177a 0x8040cb85bb16a2) (w 0x14fc26d85a70c7a 0x3fc40f9890711c2 0x58606e82ff0d4a 0xa943a181ed1a5d)) (q (w 0x156477881410476 0x1ae40b088b90242 0x7cc203890700fa 0x1a946898ff10cbe) (w 0x5020b0c5a705fe 0x6ac44c41ad8242 0xdc417782eb106a 0x388427083f51afe)))) (q (q (q (w 0x65c3af863d0c5a 0x22e403a811704e6 0x26c43a689d7035a 0x26dc43688650f76) (w 0x255c4bd890700fa 0x344c7f888e1080e 0x58426d82ff0d4a 0x21bc60d81ae83db)) (q (w 0x15b40ac81ab06d2 0x1e8408b8c3e82b3 0x1d3451d857702b2 0x21b443582ab1362) (w 0xfd45de86f914ce 0x250c48a4159870a 0x9545d981591206 0x80417782e505d6))) (q (q (w 0x19a46c08d7f03ba 0x190c33886550cde 0x136c0b081ed1b12 0xbfc3528d131fe2) (w 0x5663ce85a701ba 0x91c6bf82ef11c5 0x199c6c486430cd2 0x13c3528d5901ba)) (q (w 0xdc002817302b2 0x238a0b0c0951a26 0xe2c44c8fab15ea 0x241c09480d71c2e) (w 0x5844b3895712f6 0x169c0ac8d59009e 0x3fc468980dd02e6 0x1a9417f8037012a))))) (q (q (q (q (w 0x3cfc6cb4037800a 0x219c4d88b0705fa 0x25609486f510da 0x1bd404a818310d9) (w 0x14a415b40958252 0x1d451381cb0326 0x1eec4d8874d13ae 0x255437a886d10ca)) (q (w 0x1ae404a890512da 0x5660798a3080eb 0x15fc03a8095048d 0x194c32a8d4b04aa) (w 0x1e743528d590c86 0x131c57a86b905fe 0x1d600285a7006e 0x169c352828b050d))) (q (q (w 0x328c5a841618e06 0x1d400682eb0b76 0x9e420381611a96 0x14352870305fe) (w 0x1d601b84c70b4e 0x12020b0c5a70b59 0x58417288d71c96 0x540e983cd08e6)) (q (w 0x1a942d382ff1a96 0x149c17586f082e7 0x19da0c1cb2f0c6e 0x95c37686590d86) (w 0x145c36f8f168357 0x360417282eb0356 0x346c0c1838516a2 0x352c00a800d02e6)))) (q (q (q (w 0xbfc3528d590b4e 0x277c02b8b8282e7 0x1acc0b9828d1bae 0x131c00286a505fe) (w 0x25203ac075006e 0x54444c40958d72 0x18b45bc875f066e 0x71c7bd8fe50c36)) (q (w 0xa441498b851172 0x12b425586b90412 0x3eac2eb8b3d170e 0x241c03e85a70d4a) (w 0xdc261800505fe 0x53c65089dc82e7 0x20d445c88990686 0x13843a68371035a))) (q (w 0x2ecc37a875f10da 0x195412a86b905a2 0x190c1d8879d09b6 0x169c352840702e6) (w 0x241c03e895711c2 0xdc261800505fe 0x2e7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,67),(2,1474612),(3,126038965866607537734197269),(4,77380587638373577205080233),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,18790662149),(20,10331401704357599756293),(21,6247229765882061438279230744231942),(23,11363505130768278126597),(24,128450877253388956818538501),(25,1080949679992774677),(26,564568668145663767486845976661),(27,136904701575220),(29,8412724203445163950166),(30,9445872500154771898583),(32,563017031214735420),(33,1031448573710205077),(35,59243416400319521383055493),(37,841883855432555732500256227348),(38,9298280544712867447000),(39,138552828133500),(41,1139537164662710374),(42,18790801415),(43,16979255381),(44,227054990180374),(45,1121523314164293729),(47,841831266974935055394060533766),(50,519972228317351986096842500730718748360748),(52,1080987620459790493),(53,68726389661781),(55,119996218165282677155143698),(58,75264155698214696578187316),(60,2751643665),(65,420609777176430525311543675719682338758700),(66,62128917282876),(69,117661570228358),(72,8449383495065305981060),(73,138555177050236),(74,9187519006123750178903),(82,127001713975383),(83,131402243891334),(85,77380587593330982384902301),(87,131956026753228),(88,4464589500730231504925),(89,67076719624284),(90,1080981019094589574),(91,32040113316021723254153220),(92,9445854479155769032744),(96,9445854454411254464552),(100,68727060881461),(101,51679127052307),(102,10404368998033204142103),(103,8120885333),(106,4685803661178187157829537433280644),(107,4612163447822349811753),(108,18858024991),(109,414377898384998420),(110,140754200355032),(111,75566940541929766276989083),(112,4612122914324044087318),(117,53330340913183),(118,67076719607839),(125,262463237744553761983627837444),(126,46732801343517),(127,18790645767),(129,1080963426908545158),(137,6510313559),(149,2271904725501417417617634327117868),(150,15237965434532391477332),(151,188022327492615),(156,1878069772278399068),(157,633897843965317322347839201425),(162,16040583354),(163,68010268698602297154052241),(164,46733271146546),(169,139103724535895),(172,562997787881709597),(173,8080529691580627828890),(174,137455463973027),(175,106395802780203537243062303),(176,127008962617508),(177,9076798002144061571207),(178,972894631594926228),(179,8191151593832687255694),(181,8188182588),(184,1135039063399170237),(185,623997043955529873795492610100),(186,116557896908809),(187,8191327264457945768071),(189,15681453008141989330991),(190,1139542655241158743),(191,68725785403423),(192,9335137999664482885840),(195,32988570238984),(196,66196547783641049131622548),(197,7637807818416556556438),(198,14462598659850004193286),(199,116560313417749),(200,11363685274753373151252),(203,8523427206229074026629),(204,193520556818511),(206,1711436586065731629),(207,9334710100518767632471),(208,64079267257213333443018782),(209,1531279404482338836),(210,616563056527164675221070561412),(211,131955757621334),(212,126458199416918),(214,18790735880),(216,954848891298914397),(217,12987462677880455790676),(218,1139537163924217958),(219,1139536064412590180),(220,9187491977934352736403),(221,4564054720894298257203219592708231),(222,1026938372449140777),(224,74357793383910847391580328),(226,74357793383910847391572136),(234,8449599695888791535749),(235,116561924366501),(236,1153054011194450085),(237,1139543211977056432),(241,6198664521646495924264),(243,3911146639523953680425),(247,10773348927599370633253),(248,10773348923201055662084),(250,9335137994716412084412),(257,810742502202318980),(258,414379000178483220),(259,8412724221587978780758),(261,77379554476576516424859807),(262,13909876463652198326292),(267,10847144907794660253702),(272,508960090515701839),(273,68725987049503),(275,76472970819351584565772492),(277,1585335794821480533),(278,1121517267924459668),(285,8389091350),(288,626472017155223446638296465541),(291,963856090553761878),(292,1040433780048076967),(295,20805214246),(297,32988570222600),(298,102266259734690),(303,93098061459272188368846852),(307,1085493419445952708),(308,633901773564576426993888075938),(309,9335178533710866424028),(311,9445872502354264948909),(312,102266662445202),(313,9076784491345179041942),(314,8449626698792509481108),(315,136905305653300),(316,633901773859769369270167437480),(319,18858360854),(321,20804460597),(324,609139345890752032264712487080),(333,4169459615996366520368),(335,21475221545),(352,1819630178432098350),(353,84628866134155150850883602),(359,138553901154417),(363,4058761131108621451305),(365,1819512527668027438),(369,1139548160517439581),(372,5132058767558347808823805551747237),(376,5192923327529778987907505672716469),(385,423386197285658653),(388,1819630178432098345),(389,170428396429334),(391,15495814494059871223834),(394,1117018066276122710),(400,16644964520),(401,113945723088179530551541791),(416,138553901154345),(417,851279847053607069),(418,9445872508950931742893),(420,567659615707264246613847332580274100076566),(421,1720437186975424543),(422,1540282755446259743),(424,74357276762474696936931475),(425,1564830),(431,80273342496835),(432,77379554463061318959358109),(433,9150598493085333971064),(434,841831266642862133021472489478),(435,60479649742879),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,124804368744580),(450,116561924366468),(451,125358017388676),(452,125358554259588),(458,2535563674878316944402875278745666),(459,15053002578593220976646),(464,21475237933),(465,126457663250566),(466,589328980125787105439928926342),(467,68727597703255),(469,1932092074602184724),(470,8120967255),(471,1139536064345866327),(473,56631157473327),(474,153937064271892),(479,15680241429891399680048),(481,18610368442077862137924355328336510980),(482,1139547611433017560),(483,15053020595190753755202),(485,923326993851793540),(487,563005485268770893),(488,932334193106534532),(490,20805115957),(491,986377388634980484),(492,210015110439015),(493,119860593524899),(496,2515281262251981731508037960089628),(499,114859316620748507757060116),(501,77682819084264536679022688),(505,138554573111420),(510,154487893975119),(511,138554371768461),(514,138546787311701),(515,138555176222816),(517,27717918814),(518,633901773564576426994425036968),(519,14094852772111974023247),(521,18790817799),(522,128452427041132916653998094),(526,122603935899740),(528,153937466613780),(532,1139533865390080096),(539,1585329197751640141),(544,51509653805871586026748073859455533060),(545,20771459326487225480858085001590751248),(553,8120967199),(554,7140250064340820585500926894383124),(560,188022595969046),(561,125909249695949),(562,14351972260597132320786),(568,8389492789),(569,981902380739747986),(571,11879637126),(572,4058698074115627458598),(576,623996137593215571046220480680),(583,193520556802079),(592,4612235516959581970468),(593,262468980437398880948345544710),(595,136354744402004),(600,9224371956382870790301),(601,74356907868128918664757301),(602,999917878962077846),(604,76473745609631424755228819),(605,1387177408264028189),(618,37726371511525987513354182232515752179013091967020),(621,1085494519158989007),(622,98966516703367),(625,218257487446025),(626,74357461319992925412982918),(645,2150173130585465956269840052797468),(646,12839492374438441811996),(647,1139540463332327612),(649,60479649857628),(666,563016480988872735),(667,66196547657539709675143308),(668,119696643127111071736283165),(670,193520556818449),(674,29140279599124),(675,53332153065494),(678,9335065932723589333078),(683,60478978392095),(693,8412679154801620844629),(697,193520556802127),(698,9335174030109158318237),(700,193520556703775),(704,138553766936679),(707,69823804997472680739668127),(711,72845344589573134576918664),(714,792315781208194134231807967285),(722,138554573168781),(724,4026941462),(728,126459139350649),(730,21475860533),(735,139103590449315),(743,564565947767651425617968291972),(744,153935184723973),(748,130857387475110),(751,51180957174882100489991904106203430932),(752,1080987062784270432),(753,15436906617),(756,1153060608063275196),(758,1080987062784229417),(762,18790645777),(768,139102516093015),(772,712735),(777,68725785681942),(778,8389378135),(780,84628718488138369597014082),(783,8389492796),(787,13429734148748914294828),(788,74357129229057803783684231),(794,11275468809),(798,69823657410009289765150852),(799,1135039063399170220),(800,983027764680769056539849072669),(804,74357239914028594649202823),(808,13503521126143398363182),(813,131957436039342),(814,131407076245678),(819,8389402711),(821,72846599242925462586622168),(827,9335034403677772824780),(838,14905478176595635576885),(855,9335174033409237024981),(862,208915598770235),(867,9445872506202488275101),(868,140754200223957),(875,1711436585126035516),(876,9445746396065931976861),(893,633901773749088904827306033340),(902,1751936540138848260),(903,5192910944804508034723052925460600),(904,10884840047670129213446),(905,125358553333801),(906,3449113),(907,4026695688),(908,129659803073003585993244677),(909,1823994134176776196),(910,3221405716),(911,1842008532686258180),(912,12545182136590219640870),(913,15385147558008749203476),(914,18790817814),(915,1751958533056086060),(916,2302000),(917,1769972931565568044),(918,60479649857616),(919,131956697907286),(920,123156577525856),(921,6912622599),(922,3318029),(925,9187478468785342161058),(926,3547409),(928,102762605791365006471888902),(933,3514649),(934,3547417),(935,3186971),(937,227064654078039),(938,981901280825409620),(939,77380587593326032367927453),(940,20804182047),(941,3514653),(942,792313664112018044867078832132),(943,1008926177124515936),(944,1035947775090065607),(945,9335020892328060952733),(948,3252517),(949,20771337624602265529684674628807049222),(950,136355549855864),(951,3252519),(952,6510272565),(953,3350823),(954,125358553571412),(955,9187518998433075159199),(956,229252201406490),(957,9076770979996205965462),(958,8523368657784919023751),(959,1031448573777313925),(960,15089999660526044921902),(961,14794766178158820032578),(964,170428396429350),(966,11252991316006586122306),(968,1139528367697264668),(969,4612100396326377136148),(971,3547445),(972,436900847075794964),(974,1085494519158710445),(976,69823657410009289765077124),(977,14942340130748496445506),(978,126034501605920164077404172),(979,14647120165776485146642),(980,609136020865056176677292982406),(981,307041168527758110209454997532),(983,80273342496875),(989,3547457),(990,3318109),(991,1121518367436087446),(993,3449161),(994,98966516178965),(995,3514697),(997,14757800630218742456338),(998,2150173131189928875084353894891550),(999,14610298737421724516418),(1000,15052948535398095282194),(1001,1878068121400131634),(1002,125359358795872),(1003,3318111),(1004,756685010740740136),(1005,1026900988382969956),(1006,9445746396066402181280),(1007,954843394345042004),(1008,1134987379439861884),(1009,131951194325124),(1010,963850593599782998),(1012,131955623239764),(1013,106398017173118718021640212),(1015,5192913424614001442187910292619424),(1017,14943123743886230568966),(1019,131957436039345),(1020,18790916101),(1022,9335079443514820132892),(1023,2515281262251981731506388558430236),(1024,1035908187637710950),(1027,1008886589873487968),(1028,980554900497293904612239704130),(1033,1000371311002005839429715533900),(1034,12081062043),(1036,9445872508950864920789),(1037,3416421),(1038,3449191),(1039,5192923329041194566386265514852509),(1044,25636356155),(1045,544983389372465174),(1046,3006759),(1047,4401810305995681375456423547379846),(1049,9335079439674046218326),(1052,2150158273491421298811214424612870),(1053,1860053722890649650),(1054,21542658055),(1055,9335174015816043831444),(1056,1117012568181407864),(1057,8781690634858308878470),(1060,1697925787183579189),(1061,9335065929974743187604),(1065,9445872508949925068945),(1067,633901773527669425848832401568),(1068,15053034108739421585474),(1070,74357461270451130555687062),(1072,3137845),(1073,991292),(1081,76473450434700799750308045),(1082,1153058410315129045),(1088,131957436039355),(1090,1026874047126208553),(1092,1139534415213011092),(1093,125359358738473),(1095,1013431426018943109),(1096,8707894651362471149736),(1097,15302156409),(1104,7382769751),(1108,9445746396616225054880),(1109,711649014467035166),(1111,436900846270316561),(1112,9335047913376740253780),(1113,210028196741167),(1120,309517049676330112222436499502),(1124,53332152909846),(1126,7969952822025702842501),(1127,1085494518219399334),(1128,42041886278495947597914215904890486952),(1129,9187519004481194483847),(1130,21542969438),(1131,9224493560170953719986),(1133,1878069770868924493),(1135,8389378101),(1139,68010268563462969030295694),(1141,114860497212376374477234253),(1142,125354929758238),(1143,125358553636948),(1144,15302197369),(1145,1966243),(1146,7564052382712339865754),(1148,123314344747336099095494722),(1150,1531277205459083284),(1152,42041886280972734444650170122310680744),(1159,14020088513050138288205),(1163,76473745654668521815834792),(1164,1139547610426384600),(1165,9076883578784056729769),(1166,5192923330552536308345290353926313),(1167,959370086870974611),(1168,1121517267924459716),(1169,154489773064237),(1170,68727060832285),(1171,2271793298505211346592742542278665),(1172,626472923480635260636018819185),(1173,9298280541413258748117),(1174,74357461319943989494251570),(1176,77380144799411771899838671),(1178,2292187139941215088357867507892277),(1180,138553766936697),(1182,51682885140499),(1184,8389599261),(1186,1531279404348096532),(1187,1711436585126027349),(1189,25637544058),(1191,1116972980930379896),(1193,423386198426435604),(1199,563003286043926557),(1207,18790645779),(1214,20804231206),(1220,1842020080779714564),(1225,1720442134777831503),(1230,1878056575655444533),(1232,116561924366483),(1234,8302003224201131188381),(1238,1540287703718486098),(1239,626473226892776360600414953525),(1240,3547447),(1241,2892057),(1242,4990044759107632541712051183304840),(1243,25636610142),(1244,11438021779274065297461),(1245,131956428546144),(1246,114860497212369227316109380),(1247,76473819441644812828483746),(1248,9187514498681872752846),(1249,1139547610023633084),(1250,423386198426435592),(1251,1387155418501259314),(1252,169330495422517),(1253,3383639),(1254,3383607),(1255,2547993),(1256,3556950036),(1257,5704687638),(1258,136905372737751),(1259,3416445),(1260,986407079945412756),(1261,616566986163335282963341025415),(1262,7564052382712138514580),(1264,130857387319462),(1265,18791194644),(1266,210014909112423),(1267,1531279404817883165),(1268,436895898468384797),(1269,210014305001551),(1270,77682782145739294280253604),(1271,53332488126481),(1272,67101286662872519467475079),(1273,27716730902),(1274,23019110422),(1275,15369609379),(1276,954855486757838888),(1277,1823994134915096582),(1278,1130524467246309524),(1279,20804182038),(1280,76473265944715673285705885),(1281,9335047914476721061916),(1282,1139543212245663908),(1283,3383679),(1284,3137917),(1285,5839167519),(1286,1153060607123431581),(1287,169330361147421),(1288,67102393467518591308030094),(1289,68725315903517),(1290,8744711522236567945300),(1291,1153060609405583580),(1292,170432422879279),(1293,463921344993206292),(1294,1531292598890307652),(1295,1121514519011033236),(1296,3137889),(1297,210562987049040),(1298,9076770979996205637767),(1301,226506979418206),(1302,47834460553269),(1303,3416405),(1305,1139543212245663940),(1306,3121273),(1307,972894631594008597),(1309,3514721),(1310,131955757457494),(1311,2629941),(1312,8043730788922128744582),(1313,210015110414430),(1314,3449173),(1315,25692699239112873404039188),(1316,7139717697535322645810782765695020),(1317,66498779238544706425299091),(1318,1585335794821341201),(1319,3579082728199984545812),(1321,1134999475543580712),(1322,25636610158),(1323,9335047913926496157736),(1324,3137857),(1325,3407993),(1326,563016477431971876),(1327,15385147560759206117436),(1328,8120664112),(1329,991280),(1330,1139529467276009619),(1331,7382745136),(1332,15532635927910914818070),(1333,3355836454),(1334,66524010545172),(1335,1040384846075338774),(1336,41376907169992315957571039317567520903),(1337,169330495365156),(1338,9445872508951536042172),(1339,7748152847443435870651825453908012),(1340,262470492037476332793191841836),(1341,194069977014277),(1342,3481929),(1343,1265562078530797588),(1344,1013428127954018461),(1345,27716755543),(1346,9445872513898734067869),(1347,8523368657784918950023),(1348,9335025395928627650708),(1349,8449599696438547423365),(1350,3416373),(1351,9445872508949925167261),(1353,1121518367436087431),(1354,1134999471584370728),(1355,3514709),(1356,71637304380335269904613557),(1357,3449209),(1358,414377899525832712),(1359,436895897663012893),(1361,25636380763),(1363,25636356147),(1364,9335052421375286984858),(1366,12987016795678822875185),(1367,1878047778421514269),(1368,1819512527466643500),(1369,9335178533710127866013),(1370,4503224832614691854913720053637270),(1373,1585320400853245969),(1374,77380587498748243787415740),(1375,2547772),(1376,563017031751532604),(1377,1391681012522254396),(1378,3407932),(1379,32988906012708),(1380,32988906012692),(1381,4026966036),(1382,990909030104334357),(1384,208915598639164),(1385,208923115102268),(1387,125358687567913),(1388,3121463),(1389,176480005660703),(1390,25568886822),(1392,72846304058987637320040653),(1393,2695449),(1394,3375164),(1395,4026941478),(1397,68727664812061),(1398,963862685744357416),(1400,563003285842878534),(1401,626473226634485921375244034180),(1403,23689609236),(1404,102770058275970783923052564),(1405,169328817643540),(1406,209460992057364),(1408,2271904730338006202848682145497134),(1409,1531292599561445461),(1410,8389361693),(1411,3449175),(1413,16108011641),(1414,53332622934047),(1415,14021056788619625930829),(1417,67076517937190),(1419,436895897662758920),(1421,1139514621721690274),(1422,1585320401457291293),(1423,4612235510914550038588),(1424,4612235510914415722556),(1427,1878069772278399036),(1429,9076811516241478590614),(1430,1139531116677685405),(1432,27716730918),(1433,20804182054),(1434,1139514621251829917),(1435,8389361717),(1436,1108009767241474203),(1437,95668787273862),(1439,436899746758688776),(1441,277330607474187983474303238160),(1442,3514711),(1444,1387155418031472676),(1445,25637642334),(1446,68725315903567),(1447,21475860509),(1448,127008962543780),(1449,208915598770268),(1450,9335160511064878801074),(1451,47834460635174),(1452,9445854497301470036180),(1453,1824004582758588422),(1455,27716730967),(1456,2891836),(1457,53332622934076),(1458,8389042196),(1459,8389304373),(1460,1787965337157812228),(1461,29058572326),(1462,193521630584924),(1463,77380550699847784177729740),(1464,15435964483),(1465,47834460635165),(1466,972895731307806868),(1467,9335133486711153532949),(1468,68727664902204),(1469,1139543212245418021),(1472,117659019386966),(1473,131955757334569),(1474,2550390792),(1475,8523404687681584226503),(1476,131957436039359),(1477,188023401275423),(1478,277331515939669825596911108140),(1479,8523413694331284504783),(1480,1585335794821480477),(1481,1531292598621872157),(1482,436899746758705172),(1485,131957435981998),(1486,2793783),(1487,72845455265533977341075592),(1488,218257487486980),(1491,563000536660877332),(1492,68725651447861),(1494,1531305793096949828),(1495,188022797295635),(1496,1139537714687090857),(1497,9076816018191838306482),(1500,16107995304),(1501,1860040527677202491),(1502,14228693133),(1504,1711498158918287452),(1506,6641584539998488272936),(1507,1783483730447679532),(1509,102770058244436240212721684),(1511,131951865143324),(1512,15436415097),(1513,13909408032113662918716),(1515,68727597662268),(1516,1153060607593504956),(1517,1819630178902294581),(1518,349852148866651581191082690796977967628424),(1520,8389361724),(1521,18791604244),(1522,1139536614974136484),(1523,4169401060405453291540),(1524,2531609),(1525,5704687647),(1526,1121523316177813670),(1528,436900846270316552),(1529,8523409190731657134287),(1530,20804059167),(1531,2550317064),(1532,9076811514592278274246),(1534,33551491928950896100589612),(1535,9076766473643772076103),(1536,210015110225951),(1537,77380144799411771631329440),(1538,77380144799408473029337248),(1541,14020088513050473963580),(1544,75564874335441879278280861),(1546,5131994375935777747448446611333268),(1547,9445872508951536099516),(1548,1080981565830127687),(1550,11363649242107861958661),(1551,20737663086),(1552,1116979577060253781),(1555,72846082459336082153635976),(1556,125354795540508),(1557,1139540462862303355),(1558,71939277558301698171330705),(1559,1117019159479066665),(1560,963856087936049173),(1561,1135033560404377661),(1562,3547184),(1563,77380587570812985120424005),(1564,15384967400829514850324),(1565,1153060607593439420),(1566,123314603042287727034376258),(1568,153934379589637),(1569,6510272553),(1570,954848891298807869),(1571,968373436358566035),(1572,117108928127037),(1573,123314344747337198942650434),(1574,68725987065948),(1575,6510305365),(1576,626466879220458553219195666564),(1577,2539539),(1579,193520556793885),(1580,193520556793941),(1582,436900847076155412),(1584,50583239385108),(1585,626464157218677831915835392145),(1586,207993875794555023565875363844),(1589,563017030140936221),(1590,8117540287063797440669),(1591,9335025395928627847325),(1593,9150589481488032718968),(1594,5030646713494869977243921834754168),(1595,1153060607526084765),(1596,139103724937379),(1597,210027525054511),(1598,20804157471),(1599,3137817),(1600,1116972980930379817),(1601,1153060606586691772),(1602,23690199062),(1603,1585335794821406800),(1604,208924121587772),(1605,1711436585461653564),(1607,564567156693471044646867304605),(1608,208915598762076),(1609,990910679572783251),(1610,208915598639163),(1611,68727597793372),(1612,9150553421901131186296),(1613,210014908588079),(1614,169333179981877),(1615,210013029539887),(1618,1139542110049312935),(1619,4026712084),(1620,170427591024662),(1622,153937332477957),(1624,1139534415213011140),(1626,119696643127111072944242717),(1627,20605184100368234123130393486312914948),(1628,77380587498732848476881044),(1629,990910129817288852),(1630,2621629),(1631,1720568579890094159),(1632,207993875794555024665588318212),(1633,108312969494662),(1634,18790817812),(1635,21475860539),(1636,1026940575633997924),(1638,270245118055989268),(1639,60479716868155),(1641,210014908981327),(1642,25636487227),(1644,72845418376549429549342860),(1645,8892371093253319286929),(1647,16107503737),(1648,2271899778577775274351287710793772),(1649,33854018585804027250196524),(1651,9445872508951535780027),(1652,67077121941551),(1653,23689609224),(1654,1819512527466668073),(1655,981902380337037398),(1656,92368641335345),(1657,208919893876828),(1658,7859209291242790887558),(1659,1116978477884440637),(1660,136354743648297),(1661,1139543212379906212),(1662,594280438199043157025853948038),(1663,8188051516),(1664,20871856222),(1665,7748142940296344128765738736795692),(1666,193520556744781),(1667,77380144799411771899355281),(1668,8707903660213745164501),(1670,6510272560),(1671,1139534415615606868),(1672,8412688192243149996164),(1673,1139547611097522392),(1674,193520556802065),(1675,9076883578782177681577),(1677,1139536614974202029),(1678,563003285909987388),(1679,9335137995816192155860),(1680,1026940575633998021),(1681,68916815471344631917691028),(1683,14942340134597927993410),(1684,14610298741271156064322),(1685,995342251456626696),(1686,53332622876701),(1687,27716960366),(1688,9076838540037124849798),(1689,15436906723),(1690,60479649480735),(1691,138555311235258),(1692,9076798001593970114583),(1693,8781690634858510205062),(1694,66498484090639526938181777),(1695,62870636662092569238446220),(1696,72845455265533977341075596),(1697,1026920227353051177),(1698,53198639737299335484866695),(1701,74357756490422700509298822),(1702,130307430326404),(1703,1477290084553752584),(1704,136349106503689),(1705,170431214927919),(1706,51509735027119074660946957828498800644),(1707,175930249420817),(1710,1711436586065690677),(1711,4564077015301645584507787325751447),(1713,9445872513900143747292),(1715,114856402354971225879183420),(1716,9445818459157528420528),(1718,6913007703),(1719,609136020532996765652402487430),(1720,188023401275411),(1721,136354877866085),(1722,9335178527112722612397),(1723,990912328840544404),(1725,116562259910788),(1726,9445818463006959673489),(1727,129757876101284),(1728,129757876101316),(1729,9076770979996407218326),(1730,6678478045741919027240),(1731,7859128219301800099880),(1732,1121527164602982497),(1733,1720437186371412047),(1734,9335137998564702724284),(1735,3579091739248268337174),(1737,8389599342),(1739,188022327492678),(1740,1130525566757953671),(1743,1153054011597389945),(1744,1540287703248683030),(1745,123156577427552),(1747,544993833457647638),(1748,138554572243065),(1749,1040457422433755271),(1750,9224480049372071608498),(1751,29140413816854),(1752,3539065),(1754,414377899525849108),(1756,990910679573217413),(1757,436895897662758934),(1758,68725181480989),(1762,153937466794013),(1763,51680402202650),(1764,138553901154425),(1766,74357461301979076927676551),(1767,62870046294216368882516103),(1768,125359358943328),(1770,9335178530961348853917),(1771,1139528367697362984),(1772,77380144799411770892746909),(1773,1531277205324726301),(1775,1139534415213011077),(1777,1711436586065559597),(1778,8523409190731656716435),(1779,557140118928181498678174949518),(1780,8707894651365021622478),(1781,210014841978902),(1782,262472003526792244406432153644),(1784,140754200232147),(1786,131956697071719),(1787,77380587629366377950445736),(1788,1139547610023633044),(1789,21475270685),(1792,1022438075987951764),(1793,193520556818509),(1794,1139543212782297220),(1795,175928101806101),(1796,1548409),(1797,1139547611097399511),(1798,77380144799411771899379857),(1799,9335137992517186986129),(1800,116558701961237),(1801,18790662161),(1802,252559716987521837668862312452),(1804,72846562295392469364818062),(1805,1139547059529613432),(1806,126454307168284),(1809,9076838540038265684103),(1810,1040455773166313607),(1812,9335178530960543547549),(1813,13503521126143398363185),(1814,32039855016569794759639046),(1815,8707894651364618895557),(1816,262474118076930293647676858374),(1817,9076811516241478590662),(1820,227064654274647),(1821,1108016365720846471),(1822,5838962741),(1824,7748189990480797316851808225034271),(1825,68010121075103512023670824),(1828,15385147574503235821645),(1830,116561924366485),(1831,15503138903),(1833,815249400095998013),(1835,25300754502),(1836,9187491977934352736390),(1837,1878047778421571637),(1838,1842030525804879918),(1839,227056064118871),(1840,28320028682343657189770625020210788924644844011538),(1841,423386198426509320),(1842,841883855432596268745663037460),(1843,63475284052849770200481939),(1844,11438089342065642848309),(1845,1711436586065633325),(1846,1261030437128667143),(1848,115461750888668854173417566),(1849,1396176914292989974),(1851,66526963810396),(1853,8523427202928861323396),(1854,1139536064413335652),(1855,59847953106111429574983815),(1856,1139543212245418148),(1857,136354743648359),(1858,1878056575655624724),(1859,1135026966690889852),(1860,1035947774888738918),(1861,53332152852502),(1862,1878056576125411410),(1863,1085493419445690537),(1864,981897982156013608),(1866,756690507694317608),(1867,1008905279020638229),(1868,68725315698719),(1870,1080962874132307989),(1873,1139547611433017559),(1874,1040457422299537541),(1875,3468379732013882720276),(1877,981897982155915292),(1878,1697925785841057845),(1879,1842018981268070406),(1880,56494339979131811446129349467662991366),(1881,210014909112367),(1882,76473450434700800018735264),(1883,1720550987703746607),(1884,8302030245798761267240),(1885,62125964107796),(1886,1116978477548609557),(1887,1139534415614607388),(1888,9076883578784056729766),(1889,9150598491985956544632),(1890,9150598490336890331256),(1891,76473708756679523212951740),(1894,76473450434699699634307231),(1895,125359358877792),(1897,6510272597),(1899,9335178533710396661980),(1900,77380587539282836839481501),(1901,131956697989216),(1902,1842126184927215624),(1905,5071211535724672348083226269925556),(1906,47834460618781),(1907,4612122914325990129684),(1909,9076838540038198575241),(1910,1013431426018943123),(1912,3221405704),(1913,7583481873),(1915,14966300759),(1916,51681073471508),(1917,8892407117650882560162),(1918,76171182104325592301797508),(1919,153935184896008),(1920,126459139850336),(1921,609139345632452554493869236386),(1926,127006881923183),(1927,563012079855247380),(1928,1819512527667970077),(1929,1711543788650840109),(1930,7768410486155936720075274322067462),(1933,2535563671855448907461402672087084),(1934,42540326499454122677642869551572164728),(1936,77380144799408472895103136),(1937,9150598491986426708088),(1938,9187519004480455884934),(1939,127001042673703),(1940,21475762193),(1942,1116979577060319319),(1943,9335169517714511872120),(1944,1139548710609133732),(1945,9335137994716412084388),(1946,125358352932996),(1948,9076811514592278274183),(1949,9187491975735597891741),(1954,131952670466088),(1955,1013428127954141332),(1956,1842034377115516977),(1957,136355549839480),(1958,9076838540037124849815),(1959,270245117116448776),(1960,75264524642111616764641415),(1961,9076879075184429351078),(1962,136354877866025),(1963,136355548954665),(1964,136354877866097),(1965,76473745654668521815842913),(1967,125355600699432),(1968,16107004005),(1969,1035953273653952553),(1970,9445818463005819134127),(1972,810742502202318983),(1974,9335174030110769184956),(1975,126458870366249),(1976,210023567122598),(1977,433311053604868139712348897324),(1978,9445872513899338244253),(1981,131956428505129),(1983,16108011561),(1984,169330495365149),(1985,126455112409128),(1987,77380587539285585618550941),(1988,125358553489492),(1989,84628718519667965504897090),(1990,756690505009790997),(1991,77379554490089513927573649),(1993,5192923329041010049397686181052573),(1994,8449626696043126374533),(1995,76473450434700800018342033),(1996,29058850869),(1997,1031444175731146949),(1998,68916889267328125742186644),(1999,77380587593330983257678030),(2000,131955623403604),(2002,6308945927),(2003,9335052420825128099997),(2004,210029672931415),(2005,1121527164602982598),(2006,153935184994309),(2007,125358687854678),(2008,9335137994716412027049),(2009,224868919058498),(2011,810733704968315012),(2012,76473819383094722090934476),(2013,76472859940697968619978892),(2015,16108011688),(2016,130857386565640),(2017,77380587593326032837787810),(2019,193520556679197),(2020,175924880678941),(2021,1819630178902294557),(2023,1842008535035191302),(2025,32038969464750270773895174),(2026,1540401503775940630),(2028,1139535514053419196),(2029,544758907139085351666620579974),(2030,999917878962077875),(2031,609133602681357510002217107588),(2032,20737638510),(2033,463918593931976726),(2034,596759038729724023150615363765),(2035,1139533859148005463),(2036,8412679167448890220630),(2040,1121528813870391512),(2041,16040042617),(2042,2211045119104011747347490360803356),(2043,15839568035),(2045,80273342496881),(2047,9076879075184429613254),(2052,175929444237329),(2055,8389042198),(2056,8302025743299115630788),(2061,193522435891277),(2063,68723033915428),(2066,1076479072627450006),(2068,995412629462950021),(2070,1139534415213011124),(2071,9076811514592278274198),(2072,75264524615086170844102863),(2073,69219231389185426411004063),(2075,4026966045),(2076,8389042205),(2085,4888652519338559649412119413268620)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693017 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x241c0b989171ef5 0x1403a84c305fe 0xbfc6d14075806e 0x5ce03a8977000a) (w 0x2fda0c1c0370986 0x82434e81ab9a72 0x3ea0d7c5d90baa 0xa7c6298413195a)) (q (w 0x1eec4d8874d198e 0x194c74840fb8006 0x16746ec851916de 0x1b2c77b81cf08a2) (w 0x4bc41c41d38e06 0x272c58181a31b2e 0x1d143a18a2f11b6 0x2442097c45b0006))) (q (q (w 0x21c20f6c00505fe 0x7b417f888d03a6 0x4bc70985fd0bee 0xdd47728129000a) (w 0x38c0f28e52825f 0x68c2d98c89058a 0x28bc40d89d70fa6 0x1844305837508b6)) (q (w 0x219437a41a38c1e 0x4bc308860d0346 0x12097c6cb000a 0xbfc48241a385fe) (w 0x1409781d38bfa 0x101c02b81d2825f 0x3832097c005025e 0x72c0de853f006a)))) (q (q (q (w 0x9dc381856b0c2a 0x10145178b931136 0x25a40d1890900ae 0xd43a28140806b) (w 0x4a40d1890900fa 0x1d40b9812f12d2 0xbfc48140358306 0x1403a80350e26)) (q (w 0x1d604a888a806b 0x1f403a86431f81 0x13142608967120e 0x1417f8037006a) (w 0x18ac6848df680eb 0x101c37e82ff075e 0x259c002897f00ea 0xdc01a84c50982))) (q (q (w 0x1417f873080eb 0x1d401b8035098a 0x152c2a183c6806b 0x281c7d98b0f136e) (w 0x202c3a68a2f13ae 0xc6438817101a 0x1dd44b040758876 0x1d0c3928a94812b)) (q (w 0x28343a98129006a 0x15bc01b849d098e 0xdc3598005006a 0x5ce3598a0c825f) (w 0x56a097c1a3025d 0x95423482d11672 0x352c32a89db0686 0x3fa42d3879d1b12))))) (q (q (q (q (w 0x1435284c111ba 0x1bca0adc035006e 0x72431a814318fe 0x277429f856d01c6) (w 0x2ce425e86b711ea 0x3d441a186430d46 0xb445d984db0032 0x1954002879d04aa)) (q (w 0x131c1cf8f4d1b12 0x1a9401a856f006e 0x34d40d041838b4e 0x30443598683053a) (w 0xfb41ee81830d32 0x136c7a8801907ee 0xb445d983430c86 0xdc097815b098e))) (q (q (w 0x143ce82550ade 0x169c01a8d890caa 0x2ce473341838d4a 0x34c425484ad06d6) (w 0xb445d981970306 0x1e742d386a504aa 0x56c26384db000a 0x19542b78037025e)) (q (w 0x2d420c1c0351b12 0x440ee89f7070a 0x60e097815b0306 0x1d2c50387b91165) (w 0x29e41e38fb30e86 0x2cc19a832b0a96 0x1ae41e78c4f17c2 0x243448a890309f6)))) (q (q (q (w 0xc0c18d431212 0x4bc0ad8035000a 0x28bc4e687208307 0x1eaa0cbc7450e86) (w 0xd6412d8c7b0f12 0x26c43d28a0706b6 0x205c406880b0f76 0x3ecc1e38d05086a)) (q (w 0x1a5c375861b032e 0x1bec2ea820909d6 0x100c5c38653119e 0x3a444868c4f13f2) (w 0x31dc6a189090182 0x245c37e83470aea 0x56c26381830d96 0xdc00280030d4a))) (q (q (w 0x4bc0b480350ade 0x198c66a87aa8183 0x1eec1ad82a30552 0x3e2c5b68085102e) (w 0x85a0adc9eb0006 0x1dcc1858789024a 0xa8c15483c714f2 0x205c1ad83591a0a)) (q (w 0x56c3a5874d0f72 0xc4e68a0713d6 0x312c2bd415b989e 0x1d0c4058fb31a0a) (w 0x2444627843b02b6 0x56e001890d1206 0x3ecc20983970775 0x205c407874d0f86)))))) (q (q (q (q (q (w 0xef4682843506e6 0x190c4cd896105ae 0x350c03e8d890c06 0x1400185c302b6) (w 0x143658173006a 0x1bd20adc169006e 0xb5c35c8d051442 0x190c4cd89a912c2)) (q (w 0x2e0c6c486030982 0xd401b80051a86 0x130403a89028307 0x241448689151222) (w 0xdc060815b0306 0x3060d1812f006a 0x68c01a8d891771 0x120438480b8825f))) (q (q (w 0x2fdc094815b0306 0x8240df81c90c6a 0xc6c21384231e9a 0x5145c48b9b1ea6) (w 0xa5c13b85a706a6 0xd42b786a5025e 0x99a05cc1a30182 0x11b4263412f93ba)) (q (w 0x64520415b88d2 0x50a0d0c3510307 0x23d407181c90c6a 0x56c0d08267025e) (w 0xdc35285a711ae 0x2e41a980350ade 0xc4400282d10346 0x4be060831b063a)))) (q (q (q (w 0x130448183cf0585 0x350c103803b121a 0x26c43a68c53025e 0x194c0a286f510da) (w 0x15bc01b80050c86 0xd406081a30172 0x8441b2412f8d72 0x3ecc3a28197145e)) (q (w 0xcd42a58a79078e 0xf3c5f080b30656 0x27e44818c4f09f6 0x81c01d890d0982) (w 0x1ae40978d891a86 0x15bc01b80050006 0x235a097c0350346 0xc745d983dd0342))) (q (q (w 0x190c0a282d705a2 0x136c2d38d8912ca 0x268c4ba8d430982 0xdc00286a5122a) (w 0xd405c81a30182 0x18d40d7412f825e 0x2e1c3298cdb0ad2 0x31dc2638d431d22)) (q (w 0x1bf42ba817304f2 0xdc00286a5025e 0x2e41a980350ade 0x245205cc0c10346) (w 0x2d7c0b987430e4a 0x4a42a48667098e 0x140d180b9093a 0x2e601a856f006e))))) (q (q (q (q (w 0x3060948a6f0069 0x138a097ca830069 0x1d0c4f1814101ca 0x4a400187cf025e) (w 0x4be05c888d121a 0x5162a084f11b1d 0x51409785010225 0x4a4060888d0a8e)) (q (w 0x25d2060c0350172 0x190c4b88f5b048e 0x3fa44828d890c06 0xdc00284c70182) (w 0x30605c80350ade 0x311421a889f05ad 0x28ec1ac857d066e 0x1bd4436886b0f76))) (q (q (w 0xb5a089c6b90362 0x2594097cb1706e6 0x1f408988a71346 0xd46c486430172) (w 0x266c09788a28227 0x2e4089891712c2 0x190c03e80370982 0x12746a186031b12)) (q (w 0x44e01a80050182 0x245452986b902d5 0x4be6c489170c86 0x1dc5d0880d1011) (w 0x36ec5178435085a 0x27e44f389e9162e 0x14001812f0076 0x13f4486849d0ade)))) (q (q (q (w 0x240c01a80b9111a 0xdc06084c10226 0x4be1db84828077 0x20343a68a2f0286) (w 0xec4888b6d102e 0x2234079803509fa 0x130408989030172 0x293a01ac0370182)) (q (w 0xde1ba8a9d0772 0x29da01ac1a30069 0x27ac15482a30cca 0x316421b857d06b6) (w 0x219440687b30006 0x34344058aac8077 0x4a42a488a113e6 0x3061208c508173))) (q (q (w 0x38c2089c2a1178d 0x50c1968c7b0452 0xbdc1ac832706b6 0x27fc01a4145858e) (w 0x65e197903682e7 0x3d40f583251e9d 0x246c70a85e900ee 0xc04112875704f6)) (q (w 0xc35285c30dfa 0x14c451e803505b2 0x49417b8197112e 0x15bc26381730236) (w 0x54c4b488dd058e 0x1cba0b9c03505b2 0x85a0d0c2d902a6 0x2abc13e87450e22))))))) (q (q (q (q (q (q (w 0x6be07c80030a8a 0x345c677855f1569 0x207c3ab8ecd0c62 0x6bc3c8852b0396) (w 0x314c08b81250342 0x2b5c1ba89ff05ee 0x259c26289551066 0x1d6445b817307d6)) (q (w 0x237416386a50b86 0xd416c815312d2 0x25c448d875682e7 0x13ac2f487910bee) (w 0x25142418325141e 0x20cc07c8375133a 0xfac4b384c512aa 0x54c4b488dd0d4a))) (q (q (w 0x28bc546803505b2 0x1d5c48e83008343 0xd416c86a50dfa 0xc942988a3d0363) (w 0x23740cb8359112e 0x131c01a82d902a6 0x27343d881a10ade 0x54c4b481730f36)) (q (w 0x9c20b9c03505b2 0x235c7ff83130372 0x1b0c26f8ed70dda 0x16143f784230cee) (w 0x5cc26386ff0b4e 0x686352803505b2 0x71c4e68759116d 0x38ec031878f1712)))) (q (q (q (w 0xc9472c89c900ce 0x3b5c06f86ed1ffe 0x25542d386770d86 0x54c0b984c70dfe) (w 0x684352803505b2 0x19e20f8e6880c7 0x273403383d517d9 0x1bb419289c90f1e)) (q (w 0x54c4aa85a70d4a 0xc020d0c03505b2 0x95432c85d70436 0x237403181a10d8a) (w 0x131c2d386ff04de 0xd416c815302e6 0x21947b840638d4a 0x8bc1b883251872))) (q (q (w 0x22446c086f10dd2 0x9bc031863702c2 0x54c4aa80f90b4e 0x131c37f803505b2) (w 0x38bc6c0406382e6 0x8bc48041a18b4e 0x27340338bed0baa 0x1a940f28a730f1e)) (q (w 0xb640a989550b4e 0x62c45b4067806a 0x235c3ac82710632 0x1fc423981371362) (w 0xe14241800f001a 0x37c0338b5106e2 0x347c2a681a10dbe 0x13ac28b85270b16))))) (q (q (q (q (w 0x255426380f900c6 0xd416c81530d4a 0x2cea031c1730b4e 0x19645f6822f1ed2) (w 0x33bc31c8067883e 0x146c2968d8116a2 0x13144b38d890916 0xd416c815300c6)) (q (w 0xb6403340df82e6 0x3a942724067806a 0x36b209bc5a7001a 0x33ba0c5c4690d86) (w 0x9c40c58de90c6e 0x5432d824d0317 0x4dc101822f1e4a 0x54c352826f00ce))) (q (q (w 0x4de2d3803505b2 0x4da0dcc46b0971 0x259c7ad8d890d66 0x54c0318173098a) (w 0x37e06f803505b2 0x12e41b4821d1701 0x107c32c8bed04aa 0x3d6c4b88d8911ba)) (q (w 0xb640a984c512ce 0x169c5f2877f006a 0x5cc06f8b51090a 0x54c5c0413780c6) (w 0x26d20dec03505b2 0x6f444082491dd6 0x25c406f8be5026e 0x13144b38d891eb6)))) (q (q (q (w 0x23740b985a700c6 0xd416c81530d4a 0x18e41248bec80c7 0x2aa40d08c510956) (w 0x169c03184c1079a 0x9c400788150d42 0x1ba206fc03505b2 0x37c05786370d66)) (q (w 0x34bc3a140df8d36 0x1544ae8e30826f 0xbdc5a48259064e 0x26c43cb835b06b2) (w 0xb1c37a886d0f76 0x12a446b86b7026e 0x196c7ff822504f6 0x18dc0b088d103ca))) (q (q (w 0x170c06f8b55015e 0x130401a82d90d4a 0x18c2d38d890c86 0xec517874080ab) (w 0x2ba01dc89f1146 0xea06fc51f0a66 0xee4e98197024a 0x258444a832f0109)) (q (w 0x190c289854b0076 0x37c0c784eb1b12 0x130401a82d900aa 0x9a413c403b80c6) (w 0x31e403184c10dfa 0x22e4508889880ab 0x12ac5f581970fc6 0x3ffc14c8f95095a)))))) (q (q (q (q (q (w 0x95442187f71712 0x1a945d88dab0492 0xec4ab8c790b4e 0x18c26184c100aa) (w 0x304057403b806a 0x18dc0e288908183 0xb64352803b0182 0x169c03184c1006a)) (q (w 0x1a940e0403b80aa 0x2262060c24d0b4e 0x362427480df032e 0x2ce47ff865b0956) (w 0x130c01a86a508da 0xec362824d0b4e 0x12e206fc06300aa 0x36040fe836908de))) (q (q (w 0x37c057863702c2 0x18c01d80c11b56 0x11fa01dc05518f2 0x1acc37640c1973a) (w 0x1b141638ae7064a 0x18e463c829504aa 0x2fb410483c90342 0x1a942618b870baa)) (q (w 0xd403184c10b4e 0xabc43b40df8076 0x2fc23c8a6b12c2 0xe406f84eb08ee) (w 0x7f45a88371177a 0x824163846f0fc6 0x109c20d864317da 0x2e1c2ea89011b56)))) (q (q (q (w 0x1542d386a50986 0xec01a82d90982 0x7240ba40df80c6 0x4f40a080f9031e) (w 0xbec0e1879f0e96 0x12f418c8117026a 0x37c59c84b911ae 0x109c12a8dab0d8a)) (q (w 0x82414a89010846 0x6845f685d50c72 0x15401d83c9170e 0xb6435285a718f2) (w 0x13042618035058e 0x130404a803b80c6 0x336c43b405580c6 0x13ac45881b31a2a))) (q (q (w 0x65c19288950362 0x255c46c82c715ce 0x2ccc3cf8a3b0986 0xd403184c100aa) (w 0x1d5459688b4812b 0x207c192863101d6 0x65c44a88b10362 0x130c4ab82d90602)) (q (w 0x1bf401a84c111b2 0x15404a8209119e 0x1ec695405580c6 0x336c68b887b0eae) (w 0x3e4a04ac8e1170e 0x2543af80df8a66 0xbda04ac8e1165a 0x1e6c08d8125035e))))) (q (q (q (q (w 0x25444c8aaf13a6 0xb1c2e18beb1172 0x26fa04ac22501f2 0x18cc3188b8707b6) (w 0x1bb437886fb0d86 0xdc56484eb064a 0xdd404a80f9058e 0x18c26084c30d4a)) (q (w 0xb6418086fd00aa 0x27bc43e4095806a 0x6c466484eb19b6 0xc9444d8b2d01be) (w 0x2fac45d8ac9032e 0xc0404a88e512ee 0x130c16382d90dfa 0x15407c803b00c6))) (q (q (w 0x2fa460e4095806a 0x1e6a06fc0770ba2 0x2da417c845f1d0a 0x1cb20b9c0031742) (w 0x1f3c5e3842d0c9e 0x2e847b081a19a52 0xc01b80df09f2 0xcb41938c4f13a6)) (q (w 0x6be16380f91592 0x2fc43a587b90b29 0x6845d084e30ba2 0x6c621d811b0006) (w 0x6c427c8373149d 0x6bc4c3898b0876 0x274c6278327065a 0x6be07c82c71592)))) (q (q (q (w 0xd401d8055012a 0x1e7c3a5813e80ab 0x2e840b989ff00e2 0x5ce07c82c70006) (w 0x130c04a80551db5 0x37a01dc03b00c6 0x344c3f4405581ea 0xe7c78640638076)) (q (w 0x14fc1b486f9144a 0x119c39d89211b72 0xec68988f30d4a 0x26c44368a3d012b) (w 0xb640a982c705ee 0xec5328d13006a 0xec06e40df8a62 0x6f61cf8a708367))) (q (q (w 0x28f20e0c3271591 0xb640a987e3037a 0x29942b780351a26 0x6f62d585310076) (w 0x36e434e84671e49 0x14c40de803b001a 0x37e03180df0412 0x6f628d852d015d)) (q (w 0x4842a78c850af1 0x37c0cb8bce8387 0x37e01a803b1a26 0x22e443689b10eb1) (w 0x2994298877d012a 0x119c0cb88991252 0x6cc37f83eb12fe 0xd416c80df00c6)))))))) (q (q (q (q (q (q (q (w 0x3e6a031c03b1a26 0x2484403809581aa 0xc040de8dab1d4a 0x25dc23385a7171e) (w 0xb640d986ff07d6 0xec68988f3006a 0x71629f87be81bf 0x27420e9c1970069)) (q (w 0x38c54381eb822e 0x74c44d883f1252 0x119c01d8d131316 0xd416c815312d2) (w 0x93400a818a83db 0x169c7ff865b0116 0x8740dc87e4802b 0x5432c8f5304aa))) (q (q (w 0xd416c81530d4a 0x169c01d8d1311e6 0x248200acea51762 0x36ac0de87e3012a) (w 0x3a9400a8467171e 0x7b42d38d890602 0x23cc01a82d901be 0x22d200ac03b1a26)) (q (w 0x1cb41b3853f0c7a 0x1fdc02d8f950876 0x255447986a51ffe 0x169c689896102a6) (w 0x190c01a82d90602 0xec48c89571b12 0x22e031801512b2 0x1d2c05f81750281)))) (q (q (q (w 0x8c43cf87e3007e 0x11bc08b8b510466 0x109c0338bed1372 0x2e3c81284230836) (w 0x2ec46d5808b0732 0x24644ab83011b12 0x544aa89590b4e 0xd416c815300c6)) (q (w 0x30200ac03b1a26 0x2d4410482fb06e2 0x19c5f68459022e 0xb1c1cc8b8f204a) (w 0x2ec42d3801501f2 0xec01a82d90602 0x29cc3428fe0807f 0x26840b081e5148e))) (q (q (w 0x3e423a82c706e2 0x1fdc7ca87e30c86 0x362401f8fff00b6 0x36ac2d386a5002a) (w 0x344c01a82d90602 0x14fc37c40638076 0x20543c784e9140e 0x79405788d714e6)) (q (w 0x2d4431b86e30db6 0x1f8c23780631b02 0x3ffc3fb805b1f2a 0x344c3528dab007e) (w 0x362432185a7002a 0xd416c80dd0602 0x38c4599405b8076 0x196c3c7827b139a))))) (q (q (q (q (w 0x170c0f2806714e6 0x2ec411280151a26 0xec01a82d90602 0x38c413d8f5280c7) (w 0x6c2033c5c30412 0xdc4033847909f2 0xc9c092806316a2 0x3aec627814913a6)) (q (w 0x89402d896d12e2 0x169c6c486430602 0xb640a982c70d4a 0xd407c803b1a26) (w 0x1ecc0a2405b802a 0xd2031ca070e96 0x5401d8d13035e 0xb64180405b80b6))) (q (q (w 0x102a04ac0350117 0x18f42eb878f0a7e 0x7940fe822f14e6 0xfc7d540af8b4e) (w 0x2bc0b0875f0732 0x2cb468988f30d4a 0xb641f58beb1172 0xd400a81971132)) (q (w 0x2540d986ff00b6 0x1bfc4bf8ecf0076 0x16c01d8d130366 0xee16a8350802b) (w 0x2d9c4aa403f9e06 0x14847cd8d2080b7 0x2cac39d8d5f0a2a 0x3fc447986a51c66)))) (q (q (q (w 0x37a2057c46717e6 0x36ac3f0866901aa 0x169c7528d8909b6 0xc0406e801511f6) (w 0x306260803505b2 0x23343bd87770269 0x1304352800f001a 0x36409e400d88ce)) (q (w 0x2a1c463811701b3 0x38c08287e10efa 0x130400a80351a22 0x1c2206fc00d08ce) (w 0x130406f80dd0182 0x1c22060c56f002a 0x4dc16140df9236 0xb541ee88d70d6e))) (q (q (w 0x190c2d386a50076 0x3bf201dc0c71b12 0x95474781f702c2 0x38943f080df0076) (w 0x15bc3528b8f012a 0x544b289a311f6 0x25201dc0dd0b4e 0xec237836d1b56)) (q (w 0x27b201dc01511f6 0x37401d809503fa 0x542b785a71b12 0xc9c19681a08077) (w 0xdc0a48c4f09f2 0x15407c800302e6 0x544d18037858e 0x263a04ac98f006a)))))) (q (q (q (q (q (w 0x25944d1803b006e 0x259201bc035002a 0xee0608015012a 0x1e5454689cd00c5) (w 0x174c25e40638f1e 0x19b40ad85671f2a 0x5842dd83851d0e 0x18c53981e516a2)) (q (w 0x79c08b8125122a 0x194c5f588c713a6 0x15bc00186a50b86 0x544b280f91346) (w 0x36242d38037006a 0x38b427c8478806f 0xc9c2a580670362 0x524396811b024a))) (q (q (w 0x1a9475d89d3189e 0x10ec01a80f9058e 0x190c01b89a90c06 0x259401d85a71b12) (w 0x544d188a70182 0xee57b8c86806f 0x18e01b8b670069 0x354649852f0039)) (q (w 0x19c1b584b280cf 0x3fda033c4670c86 0x248204ac8f30cd2 0x3e6c7558de907f6) (w 0x254033801f01aa 0x119c75286c9171e 0x169c01a86a50982 0x79456340679b56)))) (q (q (q (w 0x186c30f40958b76 0xd419881fd0b76 0x18b401f40c18b4e 0xfe2d384db1d1e) (w 0x31405f81c9014d 0xa74157823710ee 0x10ec14d816107e2 0xfc4b08efd0b4a)) (q (w 0x169c00a86a50c36 0x1f7c46c8d890c86 0x225406080951b56 0xcc403182c700ce) (w 0x36242d38037006a 0x74c01a82d90602 0x407c2d7861e807f 0x19e01a8331058e))) (q (q (w 0x13ac5f0409592b2 0x2b24071822d0183 0x18c198803f012a 0xd40e98037058e) (w 0x158c0bf8886806f 0x130c01a80af0a7e 0x39ac26a86f4807f 0x18e4db85051d6e)) (q (w 0x2a5c42f84830d72 0x1e543cb87b310ca 0xdd44e4899d0f1e 0xfc44a818f0bee) (w 0x170c44f889b0662 0xd416382d90006 0x31e2618ff0812b 0x258206ac2c70291))))) (q (q (q (q (w 0xcc45b389590082 0x5420386b9018e 0xcc47874041806a 0x38c0bf88c3018f) (w 0x3fc4116853f0ac6 0x2540208525015e 0x5420380350986 0x1bdc4308afa8083)) (q (w 0x694688853f01c6 0xcc42608467001a 0x18a04ac6b9006a 0x1e4c3d9886510be) (w 0x27244ce878f0f2e 0x197c04a895701f2 0xc2e186b91376 0x25dc4bd88e1058e))) (q (q (w 0x5420380350662 0x3c4a020c0411132 0x1e5c04187b310be 0x272428284f3151a) (w 0x18e35c83310006 0x324c1808dab06d1 0x255c260800d1242 0xcc449684eb00c6)) (q (w 0x1a94470897b1132 0x5420382c705b2 0x1042d385ab006a 0x3a9464987e2801b) (w 0x13ac4698ff1007e 0xb1c2d38331125a 0xfe35284c3006a 0x3bf40b081e5203d)))) (q (q (q (w 0x3fc400a8035058e 0x2b72041c4c30b4e 0x186c5ee86d30412 0x2d440b085bb0072) (w 0xcc401f808303fa 0xd400a82c70d4a 0x1ae426180dd0b4e 0x101c020800d0602)) (q (w 0x5401a82d9006e 0x18c5d4400d83a6 0xd400a897512da 0xde00689550b56) (w 0xafc228894b0d01 0x24144b886850e06 0x25a456b85f7128a 0x2a5c2fa8879006e))) (q (q (w 0x1e3c3ca8a070e96 0xcc44aa80f91392 0x540068975006a 0xcc430e861e806f) (w 0x13147f88971006a 0x3400a8975006e 0x1bd40738f14807f 0x89435c86431e1e)) (q (w 0x1f9418080491c76 0xfc4b485a71516 0x13146498ff112e2 0x1a9419880370a4a) (w 0x225c16382d90006 0x54006897503a6 0x29642da4037806a 0x362432186b90dea))))))) (q (q (q (q (q (q (w 0x344ba803712ce 0x25d201bc035002a 0xdc4b4801500ce 0x2bf4369400d801a) (w 0xfe0788339006f 0x5401a8e8b080d 0xd200ac00d0252 0x3400a8129201e)) (q (w 0x565048c8a801b 0xd62378131096d 0x3efa020c6a717f1 0x14c46fb4067801a) (w 0x24c4888dd7075e 0x2d144358c010696 0x34485849d1716 0x2560068f828107))) (q (q (w 0x1b045e340af9222 0x37e7cd849281bb 0x3d409f41059d72 0x84c17e413580ee) (w 0x84c10a84a2826f 0x2f4426d88f0828b 0x56e2b886f68293 0x3e720b0c54f0645)) (q (w 0x32ec0ea837f0a6e 0x5d60e490290112 0x3e346ed83b50af9 0x244a0bfc88d09fa) (w 0x390a0c5c90b001a 0x294c6de418f93b2 0x244a0d0c6cb111a 0x48465341a58d5a)))) (q (q (q (w 0x13cc4e68348835f 0x318419a87450e86 0x4840d7823b027a 0x4345298ca6835f) (w 0x1b2c090900f000a 0x120d8c90301c6 0x6bc48541b39502 0x23fc29a8913001a)) (q (w 0x6be0d880e3121a 0xcc40d8c10d0009 0x242a0dcc6cb14a6 0x24443828645001a) (w 0x7562b0903083a7 0x21ca0f3ccd91d21 0x3e6c6c041ed8896 0x2d9448a41f38c56))) (q (q (w 0x1304233816501c6 0x7fc5b3890283ff 0x2ff469741ff922a 0x3ecc19a832b0e86) (w 0x150c2a583c717c2 0x23fc48184fb189a 0x1ae4006890b121a 0x434635888c840f)) (q (w 0x119c4e081650a7e 0x341ee83c9040e 0x204a0b2c0050d72 0xcac5fe86f50bca) (w 0x13ec35c8be1066a 0x81e62685431a4e 0x594260890309f6 0x243447f865f03fe))))) (q (q (q (q (w 0xf74006890b122a 0x2bb45c84165815e 0x22341ac87b91476 0x43600281b9021a) (w 0x24140068d6d1215 0x16d20b2c16503ff 0x297a108c74b0f72 0x2bb41154007800e)) (q (w 0x241447e8a2f101a 0x8a66c281a0843f 0xe6c114422b8266 0x9cc7488569096a) (w 0x1ae407688ad0456 0x245427d8b67000a 0xd62114c6a702ca 0x8ae3df853f11aa))) (q (q (w 0x12117cadb06b1 0x22b40998d87201e 0x6e41158117045e 0x8a648a82291206) (w 0x87c48182110219 0x38c48289e301c6 0x5440bc81e6821b 0x36140e48099037e)) (q (w 0x13040d0890282f3 0x68648a810d0452 0x7240bc809902cd 0x45c5e281a11b0a) (w 0x27bc43881af115a 0x1304071890309f6 0x24540b2810d0452 0x2bc48184fb083a)))) (q (q (q (w 0x245408682290982 0x248c670813882cf 0x11744fc842d0e8a 0x36d401d813d0d0a) (w 0x2bc32f81671dce 0x13ec071890d11fe 0x43411484c11206 0x10d4527403b922a)) (q (w 0x240c27d803b06e6 0x38c08682290982 0x1c43b5403b922a 0x34485890d11fe) (w 0xe541dd40af89f6 0x10d440787c3015e 0x23fc1e783731a0a 0xef4006890b121a))) (q (q (w 0x81a057c91509f6 0x3448584fb11fe 0x2bc48a890d00ea 0x15a474840af9206) (w 0xe0c7af410d89ae 0x1efc54981310fb2 0x245411188ad021a 0x287c0b2800d1216)) (q (w 0xec057822d09d6 0x2be16980048077 0xec4828aed0c29 0x3bb408a4131922a) (w 0x9c208ac525111e 0xbcc002413985b2 0x44616c811082cb 0x12084c1090009)))))) (q (q (q (q (q (w 0xbb40024107820e 0x43e087800482cf 0x120bcc1f90009 0xcf400241a185a2) (w 0x79e19f8004835f 0x120fcc1fb0009 0xb6418241fb8402 0x80e16c82028403)) (q (w 0x12103c2eb0009 0x2a14002421f868e 0x8a61a180048447 0x12115cb1b0009) (w 0x311c002422f98de 0x8ce64780048463 0x1211bccb90009 0x36140024241994a))) (q (q (w 0x9261a28004848f 0x1212bca0d0009 0x2acc002426799ea 0x9de16c8e9684e3) (w 0x3a7213cc2d90f89 0x346c002428785b2 0xa3616c8ee28517 0x120a9c2d902a5)) (q (w 0x3f0c002429585e2 0xaa67ed80048537 0x173a155c2d91f6d 0xb6481642b785b2) (w 0xb4667e80048587 0x1213ac2750009 0x40c00242d39cf6 0xb5616c84dc8207)))) (q (q (q (w 0x1216bc2d90819 0x3eec00242e59fca 0xbae3b1800485cf 0x12176c91f0009) (w 0xba400242ef8f3a 0xbc654c800485d3 0x452002cc6d0009 0x945e5411585b2)) (q (w 0x344ad4025804e 0x30844b9402792c6 0xbce0928e6c85b3 0x1f3217dc5f9036d) (w 0x1bd44db82ff8822 0x1ec77f43018d72 0x6a600681a8860b 0xa8e10982a314d5))) (q (q (w 0x25aa188c6af0d69 0x592189c02700ae 0x37a0d7c1a1035e 0x1e0218cc4bf08ce) (w 0x1c54320431b8656 0xc763d887b51396 0x205c62b8e031a05 0x1d0c3a683fd140e)) (q (w 0x24f218fc29f1f92 0xc7c037432381ca 0xc8c4a6899f063a 0x2a344eb83e680df) (w 0xc7e3918846863b 0x2b02191c6b91c81 0xd6219ec6b90672 0x13443e6433f988a))))) (q (q (q (q (w 0x72c6ec43438a12 0x21142f7812c868b 0x1ab2096c9550d5a 0x24bc47782d31d5a) (w 0xbbc78142d392b6 0x7e47d08109035e 0x4b435488d905a6 0x169c42787bb067e)) (q (w 0x24bc3568ead12b6 0xcfe302890285a7 0x17bc19f82d311dd 0x377c7028cb085a7) (w 0x15c202433f9b1a 0x2a345178af8868f 0x25c21c80288693 0x1ce4694871f0562))) (q (q (w 0x11943d387d10f0a 0x27fc18587aa812f 0xc2e3dd89b106b2 0x5aa1a5c2c71b5d) (w 0x25d21a8c5a90d0e 0xd4e198832f1406 0x1b546ae83e90c4d 0x349c52443558662)) (q (w 0x342f9896a86af 0xd962f3896886bb 0x25d21b3ccbf14f1 0xcbc19888970d8e) (w 0x17944b5437f864a 0x541ec4381801a 0xe562f58970802b 0x13ec5d38331000d)))) (q (q (q (w 0xe5e0b086ac800f 0x60e23584690305 0x8aa1cdc9d71acd 0x23121cec6e51eca) (w 0x30bc4d343b18c12 0xede3858ed8876b 0x78a04ac0951225 0x170c5e841e3868e)) (q (w 0xef4727890a877b 0x5245708e90877b 0x142a1eacbd111e2 0x3f7a1ecc5530ab2) (w 0x15746dc849501a2 0x1aa475c902f1e72 0x2f4466f814907aa 0x34625f84671196))) (q (q (w 0x24120a4c1cd0b31 0x241a068c0d1077a 0x78e0f180d1074e 0xd9a1d3cd551c61) (w 0x13fc277825d198e 0x2b446ae8eb714c2 0x213c3dd86b90662 0x213451d8845140e)) (q (w 0x13bc2bb425d8d5a 0x2a8c67043678a86 0x24121dec6cf0ae6 0x9721eac1e307aa) (w 0x34448388ff121a 0xf9e2978d3c84bb 0x161a1eac3d519bd 0x10f41dd8bd10716))))))))) (q (q (q (q (q (q (q (q (w 0x78c48288710c6a 0x27c21f5c0d1120e 0x7240ba87d90266 0x1ab442687c707d6) (w 0x35dc25883710d2e 0xf4c28e856702a2 0x78c482823107aa 0x22b20bac25d0362)) (q (w 0x23fc4868175072e 0x22320bac0d1120e 0x5d651a81751282 0x5844568b2d07a9) (w 0x5d448a88ff121a 0x34448381e3120a 0x65c44640d18d5a 0xba467d40d181a2))) (q (q (w 0xf5431586a902c3 0x5d448a88f117a2 0x24142ff891101a2 0x10ec39640d183c6) (w 0x344033891282eb 0x244c2608e0b03c7 0x6e400a425d81a2 0x15740828d231212)) (q (w 0x119c006890b0ac2 0x275448889150982 0x244c12e803b120e 0x294c0b5401581a2) (w 0x74c00a873b0a4a 0x241c35c89d510ea 0x1a9c12e803b122a 0x5606889131196)))) (q (q (q (w 0x17d204ac0d10129 0xdc407183bb15c6 0x60c1c88493092a 0x10ac22588710c6a) (w 0x40c42cd8597039a 0x54482800d1216 0x3444898703098a 0x25448880c1020b)) (q (w 0x14940828fbe8183 0x244c00680c114a6 0x3d12060c6cb01a2 0x3040498523020a) (w 0x344489800d1216 0x114404181d08183 0x24140f187030b2e 0x34448984c5002a))) (q (q (w 0x63a041c0c1115a 0x33c40dc8a53089a 0x1eec262855706b2 0x544828c0110da) (w 0x24440688913122a 0x166c37f870303a6 0x244c26280830b32 0x20e06088ad01a2)) (q (w 0x149448a8a531d31 0x30445680830a46 0x244a041c015120a 0x241c00a80d103fe) (w 0x108c33c40838106 0x18ac6fb8a570832 0x25448886fd0106 0x24141d780d11226))))) (q (q (q (q (w 0x3bdc0414095802a 0x25448a8015120a 0x197c2e18fbe802b 0x25637e8df68107) (w 0x26dc4338a9b0349 0x275401d89068183 0x241422d89ac8077 0x1ab448980950076)) (q (w 0x544818a9b160e 0xd1a068c0831222 0x544818905136e 0xec5e88912820b) (w 0x34443381050b86 0x87a082c0831222 0x39c43438325138e 0xe8453141838de6))) (q (q (w 0x380c446818317fa 0x1ed447f8b1d18b2 0x219c414862b101e 0x1ab4427879701a2) (w 0x244408280951226 0x60e00a89030106 0x60c4838b4b04d5 0x34443381050c56)) (q (w 0x17d2041c0831222 0x3419040d181f2 0x60e041890b020b 0x35040ad8b351855) (w 0x21c42bb857b02fe 0x232c483856d0a7a 0x211c517884f0e9a 0x213451d8845140e)))) (q (q (q (w 0x242c00689130d5a 0xa6a0adc0151206 0x76c0c082d7051e 0x63e2d384630e02) (w 0x5fc31e81c902b5 0x57c29e88ad10e2 0x118c0c78907099a 0x1d345178a3b079a)) (q (w 0x213c423884d070a 0x36043568bbd008a 0x375c3158cfb09b6 0x169c47f88cb121a) (w 0x54481800d1226 0x56e041890b0306 0x56c48a800d0181 0x244a041c0831216))) (q (q (w 0x2454060c00d1b26 0x1c52d415b8c86 0x186c172832082ff 0x1ab44238007192e) (w 0x13ec006891302b6 0x1e00a8903122a 0x22b42b784cd0c79 0x16e467d80450a9e)) (q (w 0x542ff89110c56 0x1c2d3800d1226 0x1e46580830a7e 0x56e2ac8b011b25) (w 0x139c0ad88e71159 0xa44149824f0d46 0x26c44468b3b04f6 0x11b442785070a0a)))))) (q (q (q (q (q (w 0x3a443568c97099e 0x197c315862d122a 0x23fc486861b020a 0x244c2e180830a7e) (w 0x241c00a8903001a 0x17541cc8e3b000e 0x1aa42d385d70412 0x3414483208107)) (q (w 0x16e42dd80451af6 0x1aa42d380150106 0x20c32180c08107 0x3b5c19040c1922a) (w 0x211450386f50d6e 0x241c00689130d5a 0x3040418643000e 0x10479c83a2800f))) (q (q (w 0x3e0a020c6a70986 0x25401d4083800e 0x2e342088cd48077 0x17bc48940c199c2) (w 0x242c04189110076 0x15641e34007800e 0x33c482403b8aa6 0x20e00a8903000e)) (q (w 0x54481806b068d 0x20c489800d1216 0x102003c007120a 0x2dca020c00d07a6) (w 0x19c4ea89050722 0x242c44680151206 0xcbc565406b801a 0x13ac74a8bd68107)))) (q (q (q (w 0x4160358913000e 0x33c48284db0641 0x54481806b1226 0x245429385171d22) (w 0x244c5e88007020a 0x27547df406b80d6 0x91c0248740820b 0x54481890d01c6)) (q (w 0x378c2f5862682b7 0xdcc71686bb128e 0x209c51789d708f6 0x365c0748b5b0fea) (w 0x60e1c8845b1436 0x26c40c1821505f9 0x116c0948da10ff6 0x16ac47f890d120a))) (q (q (w 0x14a428c8e910806 0x2454183800d1216 0x1c275806b0a56 0x3408280151206) (w 0x23ac1de406b860e 0x275c5038a3b0bfe 0x211c422884d145e 0x2f5c64b86ad04c6)) (q (w 0x13ac2d588ff121a 0x244c00a80071206 0x1ac48386cb0262 0x1ac6828906820b) (w 0x3c42098c0151206 0xd64693835b18f6 0x24344468131163a 0x213c4d887bb11fe))))) (q (q (q (q (w 0x213451d8845140e 0x244c03589070d5a 0x2f42098c0151206 0x7ec0b28fdd0732) (w 0x8c408681770fb2 0x2434266815f115a 0x1d341a3890511fe 0x22c0ad821f109e)) (q (w 0x28ec2b98847145e 0x241c48986ad109a 0x13ac00a890300d6 0x4c428f85331d22) (w 0x1e0828915000e 0x87c446406780ce 0x81c2e08371153e 0x19c3158f6d064a))) (q (q (w 0x41448a808b000e 0x54481806b120e 0x120c1ef804a800f 0x19e5d68164802b) (w 0xea035c6a70789 0x17940c5403b8636 0x1e003890911e2 0x2f9a082ca13068d)) (q (w 0x15947c7410d89fa 0x21040068e888263 0x60e4ea898c82b7 0x21020c5c5f3004d) (w 0x1794189418f8aba 0x39f42fc8e1a834b 0x265c12489be8373 0x23dc4c685e51e96)))) (q (q (q (w 0x25ca0e9c6ed0c02 0x7ee4b481e38bf2 0x6e40d1852303a6 0x1bfc0dc41d38346) (w 0x18047a541b983a6 0x1c0437f81b903f6 0x180447741b983a6 0x155432841d380ae)) (q (w 0x9ec4f983511faa 0xc940d188f70456 0x20c44e589cd0252 0x20f438a89e313f6) (w 0xc1ac87b10f6a 0x68c45241fb864a 0x197c0d18f4a83ff 0x87c0e981ff03f6))) (q (q (w 0xe040f141b98372 0xc420dcc1b912d2 0x148c0e9c4c50dfe 0x26340a98d7283c7) (w 0x74c4b941e383c6 0x6e429181e303a7 0x386c00681a48373 0x69617d81b91cfa)) (q (w 0x2af43768c831f71 0xebc0e941b98a46 0x17cc18941d38a46 0x1c0e98e1b001a) (w 0x18c433f41d3834a 0x1c30281d283c7 0x1c0413441d3834a 0x17bc2ff81b502fa))))))) (q (q (q (q (q (q (w 0x1c02b860111b2 0x2b2a0bec1d30c0a 0x389400341fb81c6 0x48406c41ff8bfa) (w 0x3eb438d830881b3 0x20403f894e848f 0xab405d8249800e 0x28dc36a40bb853a)) (q (w 0x98e094882a84bb 0xbe408d81250e19 0x26c43cb825f0ece 0x26f212fc6ad109e) (w 0x97a134ca2f13ae 0x34189425f858e 0x8942f385fb062a 0x36c17c42899cfa))) (q (q (w 0x16ec34b86ea81b7 0x22a148c62b0dfa 0x11141ce408b844a 0x18ac14880950a9a) (w 0x894045828911ba 0x341b2896a8513 0x6046738efa8527 0xa24222839d03b2)) (q (w 0x254291854d0116 0x1bf446e82930c56 0x21e204ac00d044a 0x1e543a580d11afa) (w 0x25540d1837f1392 0x1c0d2862b1f62 0x3db204ac6fd012a 0x2e8429c41a5840e)))) (q (q (q (w 0x50c09e8fc700ee 0x1a0ecc74b1476 0x247cf42078346 0x30c456440099ac6) (w 0x68c16383530513 0xa4e1ae80070a62 0x1a3c3588d630621 0x20ea16bc2930dfa)) (q (w 0x2e843d881e901ba 0x11642d48359158e 0x93413d828d01bb 0x168c699893312da) (w 0x25a402a800d12d6 0xb5c6a681a3058e 0x1bf4374835d000e 0x2cd414441e98526))) (q (q (w 0x1c0d182c711ba 0xa4c37e86ed06ba 0x4e406e86a28513 0x93413d81e9001e) (w 0x34cc499896d0512 0x154006896b0b46 0x68c16382d712d2 0x1f2a007c35d000e)) (q (w 0x2c503883b1546 0x16a41ac811b0f62 0x168c02a800f0d6e 0x1ccc23a893312d2) (w 0x2544b3800d12d6 0xd7400381a3058e 0x2e8407389d08017 0x9ec16d8bc70e36))))) (q (q (q (q (w 0xc9c19688970eae 0x25a40058055065e 0x68c16387330012 0x2374499896d0526) (w 0x1c006896b0dfa 0x1a3c5ac400986ba 0x25437e86ed0017 0x5ec730400f8012)) (q (w 0x1fb44d88797140e 0x17c16387f10fce 0x100c4e981250236 0x225c299851f19de) (w 0x3e41978327065a 0x344b5893312da 0x3c275800912aa 0xd7400381a3064a))) (q (q (w 0x17c7b6896880bf 0x2a02fc009064a 0x8d46b4400b8dfa 0x1bf41fa83ef1d02) (w 0x16e41b88a9e81bb 0x25544b38b590d22 0x2ac28f8cee8273 0x358c06e8139112e)) (q (w 0x25437e862b0016 0x17c004835d000e 0x1d1454b8e648017 0x3e44e483490f2a) (w 0x147c67784030346 0xd74003896d0a66 0x25a402f800912aa 0x2da055c4eb0016)))) (q (q (q (w 0x376653837906f6 0x4e60798a9f18ba 0x25b427580ab112e 0x17c04a89671266) (w 0x244aa800b12d2 0x25b427e81388157 0x259c00489551266 0x2c4b4805f012a)) (q (w 0x225c06a821e8017 0x17c055800f0016 0x25ac1ca800912aa 0x2f4c3564009801a) (w 0x2470489728017 0x15342228d9e801f 0x1c04315800f03ea 0xc6a007c00912e6))) (q (q (w 0xd9c1e388631166 0x213c3dd86b9149a 0x213451d8845140e 0x154c53c405f8d5a) (w 0x7e400340958ab2 0x4e62fc87da8157 0x16a43d98687164d 0xb644b1417b86b2)) (q (w 0x7e60068f7e83d3 0x25e411ac5eb12fd 0xa262f58978849b 0x17ac013428d801a) (w 0x97457d42938d56 0x59212eca8d13ae 0x159c3af426784ce 0x39741ac42d78ad2)))))) (q (q (q (q (q (w 0x5d44d342d9853e 0x1bd42088ce282eb 0x25a2174c687154e 0x17fc2fc8971001e) (w 0xc2668089fe85f7 0x265a188c00d12d5 0xc0218ac5eb0bfe 0x33c43b4321940e)) (q (w 0x228a1a9c8791106 0xf042ad43658bd6 0x15742b083da86cf 0x23a40068c8086f7) (w 0xdfe1b480070be6 0x253c1c0c5ef1001 0x19aa1cac7e313aa 0x325c35485d709d6))) (q (q (w 0x28143f081df072a 0x186c3f189d5129e 0xdec661836f0b76 0xda44fb8385097e) (w 0xdee2fc894e83bf 0x1f8c0ef87db13aa 0x1c0c32e867883bf 0xda412587e3001a)) (q (w 0xfdc1f683c906f6 0x2002125c37d0fb6 0x23dc1cac00d0bca 0x92e1258386872f) (w 0x38c1bf80370345 0x186c24a8c490d72 0x28147fb86930fc2 0xdbc3f1870310ea)))) (q (q (q (w 0xde12583691986 0x211c7fb89d715a5 0x67c3f086ad1892 0x1ae401f419f86d2) (w 0x186c00f834f02ca 0x3fdc29284910fc2 0x23dc2628037140a 0x330c1b787e3033e)) (q (w 0x1f9412881e1048a 0xde125836903be 0xdc01fc9f70709 0xde01b838906d2) (w 0x12520cfc89306d1 0x68c69b833103f6 0x119c0ae84c104a2 0x1f8436583690d4e))) (q (q (w 0x20042f38e0b000e 0x67c47b800d0982 0xe243ed83690fc6 0xe543ed415d8fca) (w 0x253c05285b0833f 0x201c1b4815d033e 0x312430f4037806e 0x1f841b48ff70c36)) (q (w 0xdbc6618037140a 0xfc1b440a58fc6 0x224a01bc0a5006e 0xe5c3f080370b7e) (w 0x1f8401b85bf0fb6 0x29609c894e807f 0xdc1b78a330fc5 0xb6a09cc7e10272))))) (q (q (q (q (w 0x17940ad415d8766 0xf441e583d70272 0x1f8c51987db007e 0x4e63f0803706de) (w 0x5da01fc01b007d 0x6d418941778ad2 0x68e2b182d6833f 0x2b820efc00d1381)) (q (w 0x14a40a341e18792 0x4c60e68130828f 0x2e320fdce49068d 0x23cc16842458c16) (w 0x9463068b008497 0x6ea168c60b19c1 0x2d341a340a38146 0xb5e198831c8377))) (q (q (w 0x3ada189c4fb0885 0x5641a3431d8d72 0xd3e373839c82b3 0x1a012c0f70049) (w 0xaec00342b98572 0xafe15f80068577 0x1a15ac2b5000d 0x20400342b38566)) (q (w 0x1fe03f80068103 0x1a0bcc179000d 0x86c00342198432 0x87610e80068437) (w 0x1a0fbc1f7000d 0x8e400341fd83fa 0x80e1128202800f 0x1152112c225060d)))) (q (q (q (w 0x182c032423981e6 0xd6412c8da680cb 0xda6090830786b6 0x12fc08881150925) (w 0x2ac2de41159e8e 0x213c3a6813486ff 0x1f7c356811704be 0xdfc3548115097a)) (q (w 0x68c2f786051002 0xdc1b7835f100e 0xf441e5836d06d6 0x5fc1bf41158b56) (w 0x4d609c836f006e 0x325c2758acd14d9 0x37a42de861b03ca 0xf5c1b681350fbe))) (q (q (w 0xdfc09c811507a2 0x22ac302836f006e 0xcc435c84a0822b 0x16e430d837f0272) (w 0xdc1b785bd03ca 0xf2c08a815b0be6 0x1f7a08ac3d107ae 0x12f40ef811701c2)) (q (w 0xf441b6836b0272 0x1752070c56d0d4e 0x4e41b786a91fe6 0xdfa09ac36b0702) (w 0x1d7c0ad85f301c2 0xf2c1e883d713aa 0x253c1b785bd03ca 0x4540cd80370fc6)))))))) (q (q (q (q (q (w 0x1a1c42440e1826a 0x1f6a08aca5d0d5a 0x186c08a413586fe 0x17e409a411583ca) (w 0x4d6302836f006e 0x4e20bfcb670271 0x13ac09c833117c2 0x5fc3ef80371242)) (q (w 0x774070417f86f6 0xdc0bf87db0b7a 0xc7c35640e186de 0x1c0c6f8417f8662) (w 0x13ac0bf894f092e 0x44400f849b01e2 0x68e01b87e30272 0x1f8c3818df11e75))) (q (q (w 0x1bda0efc0370346 0xfa4164831d1bda 0xb7417082610d9a 0x1eec3cb82d7140e) (w 0x1ab44278847108a 0x38c0ef894f02fe 0xcc40d185250936 0x4e401b87af06be)) (q (w 0x9120d1c0e10fca 0xfa4164831d0bbe 0x281c16e82e104c2 0x1eec3a6879705ae) (w 0x1ab44278847108a 0x1ebc1af833102fe 0x3843f281391ff6 0x5fe0d184c5129e)))) (q (q (q (w 0x2960d184c50149 0x12641b681dd0b79 0x38c1b78037014a 0xcf400f40a582fe) (w 0x253c05284eb0a4a 0x7e09c81a3098a 0x201a052c5e50fb5 0x1f9409c801f0cce)) (q (w 0x28b43f2401f81c2 0x7c3ef833101c2 0x17cc400401f8272 0xdfc05240e1801a) (w 0x7c1b7803701c2 0xde4a7800d1002 0x7e01b801f0269 0x39ac052cc9b1685))) (q (q (w 0xb3414282e881c3 0x1bd473582f905fa 0x73c61341358d72 0x5fe0448139857e) (w 0x26420d1c7291db9 0x2c320eec99f001a 0xad412a41df8a9e 0xcc457d425f8576)) (q (w 0x25cc1c8834c8577 0x63e2b0818e85d3 0x17020eac4c303a9 0x404218ec62d06fa) (w 0x4541bf431f88ce 0x1ab208ac5b90b7a 0x37a470080e3041a 0x18b405581b51b92))))) (q (q (q (q (w 0xf341e4831d03c2 0x17bc290837d063e 0x4544d4420d8c0a 0x25c44ca86010b4e) (w 0x17bc2ff8605041a 0x456290837d063e 0x26ac106c3311c79 0x16f430186370156)) (q (w 0x7842d389a70b72 0xdf418f8973079a 0x78626281150a42 0x160c14c8297038d) (w 0x19f4341865d01a6 0x23c15f81110556 0x10842fa88c51106 0xcc417087950e96))) (q (q (w 0x26ac071844b0792 0x37a434b8e0104d6 0x10040f281fd0156 0x269c225831d0c5a) (w 0x7844cb83150be6 0xf341e4811512e6 0x1314290837d063e 0x4461598d3e81a7)) (q (w 0x360a08ac65f1615 0x7f43bf41c79ade 0xe0c5ba41e18b4e 0xa661428e30852f) (w 0x26c44eb8a070269 0x4d64278847108a 0xda19ec3371b79 0x42e41f8a650216)))) (q (w 0x360a0e3c467038d 0xa4202ec05d00c2 0xb7c4c1832503ca 0xa4616382bb05ba) (w 0x351216ec97d19d9 0x2df80fe 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,67),(2,8117540287063797243956),(3,792724804889280552),(4,139104932773974),(5,4612231004565539422268),(6,2040039),(7,9335137994716412035158),(9,119860593524869),(10,841883855432555732500457570324),(12,119860593524871),(14,119860593524883),(15,9798992004),(17,18790662149),(18,12545173125540526235653),(19,116556286443604),(20,10331401704357599756293),(21,6247229765882061438279230744231942),(23,11363505130768278126597),(24,128450877253388956818538501),(25,1080949679992774677),(26,9076798002144061153427),(27,80273342496888),(29,309517049860788540262383468575),(30,9445872500154771898583),(31,89619191332988),(32,136904298946775),(33,1031448573710205077),(35,59243416400319521383055493),(37,841883855432555732500256227348),(38,9298280544712867447000),(39,138552828133500),(41,1139537164662710374),(42,55528894382085),(43,16979255381),(44,227054990180374),(45,963886876879142965),(46,9076770979996406718599),(47,37783396452457891471310865),(49,4612163454969712386101),(50,63473172402020505893931246749439442988),(51,841856052795360005665344487476),(52,1080987620459790493),(53,1139547610023657687),(55,982999349021063523815769055261),(58,563012082942615637),(60,2751643665),(63,79723788034088),(64,79723788017704),(65,3557007380),(66,62128917282876),(69,434217),(72,8449383495065305981060),(73,138555177050236),(74,262472003120918834389696479263),(75,7730872592671565745624687847400505574738253490739368451163509265268883462),(81,557135586046667267725002342535),(82,7748182559818357654923888069771280),(83,131402243891334),(85,125905154768936),(87,12013690932),(88,4464589500730231504925),(89,67076719624284),(90,1080981019094589574),(91,32040113316021723254153220),(92,7584096343),(93,5030433766649328198130347639971889),(96,519970068058180081307268407388601273663532),(99,68727060471828),(100,68727060881461),(101,51679127052307),(102,10404368998033204142103),(103,8120885333),(104,153937332576273),(105,1031448024290336973),(106,5704745013),(107,4612163447822349811753),(108,3557023764),(109,1396166467724165140),(110,2150185511194969101626606468169748),(111,69219120722233432773116110),(112,520014597520597047355877880620281747537936),(117,53330340913183),(118,67076719607839),(125,15975443376065713897513),(126,46732801343517),(127,18790645767),(129,1080950232232017972),(130,5839167517),(131,117107988783156),(132,86321663090740),(133,626472923480635260636018819192),(134,4169401056556021424148),(135,117107988668468),(136,62870599701049876713406504),(137,14610298719827592052753),(138,15436030065),(149,2271904725501417417617634327117868),(150,117661972242516),(151,1531274456545263625),(152,9445746396615620681873),(154,13909408043109920317462),(155,170431214903318),(156,72846082373759442560811048),(157,633897843965317322347839201425),(162,262474421304599456974683562005),(163,8302034751047588880529),(164,68010268698602297355395217),(169,139103723774005),(172,47834460397597),(173,981897982155620454),(174,122105418954743615830007858),(175,106395802780203537243062303),(176,5132058769069689559795526331441204),(177,9076798002144061571207),(178,846774597487591476),(179,12684795956),(181,8188182588),(184,1135039063399170237),(185,1787984583107977220),(186,9150665990448586956894),(187,972895730904850567),(188,90718635196456),(189,68726724984854),(190,1139534415145148503),(191,72846082373759442292351016),(192,9335137999664482885840),(193,8892357587952531865700),(195,32988570238984),(196,66196547783641049131622548),(197,116556286296105),(198,14462598659850004193286),(199,9150598493086072537208),(200,11363685274753373151252),(203,434205),(204,193520556818511),(206,1711436586065731629),(207,1139537163924963430),(208,12550823988),(209,1842018981268291592),(210,76473745654667421162971188),(211,131955757621334),(212,136903559880790),(213,74357129229057803178786824),(214,18790735880),(215,842263300809064500),(216,117108525670452),(217,1013428127953821748),(218,1139537163924217958),(219,1139536064412590180),(220,77380587534781988810170556),(221,5839167567),(222,1139542661952872654),(224,32439150198804),(225,6510215199),(226,1121514519010656351),(227,74357424381469331945603206),(233,139103523578070),(234,9187564039927376830671),(235,116561924366501),(236,15827783850134039928852),(237,1139543211977056432),(238,8053940326),(239,6510313503),(240,1040457422299242536),(241,77380587593335930254631088),(243,139100906020916),(244,1117010369560428664),(245,10133872660),(246,9335137992517187469517),(247,10773348927599370633253),(248,10773348923201055662084),(249,76473450461726245939486926),(250,9335137994716412084412),(251,125905692565544),(252,16712073257),(253,1878068120661958733),(254,125905155432488),(255,1040455773166035045),(256,2031669),(257,774709854475821097),(258,414379000178483220),(259,16710533160),(261,77379554476576516424859807),(262,8389320757),(264,18858614837),(267,10847144907794660253702),(268,96218475716648),(269,127005338427432),(270,127004801294376),(271,139100905775156),(272,508960090515701839),(273,9445872513898733871156),(274,2031657),(275,76472970819351584565772492),(276,851275997957562420),(277,1139514621251829812),(278,1121517267924459668),(279,9335025395928627650612),(280,968361341596360756),(281,564567156693471044645457993780),(282,131956428562528),(283,77380587498732847335899188),(284,871612556682229075378531115037),(285,8389091350),(288,1139542110049198132),(290,33853944789819433645621292),(291,792366253861023410319310077958),(292,9150242665829321605160),(293,72543998803594133030092852),(294,131956832206944),(295,20805214246),(296,277332120254960645426268094510),(297,32988570222600),(298,102266259734690),(299,1153060607123234868),(302,1032507282617525139290985037877),(303,1085469776657268776),(305,66526292648006),(307,527422607731875327527758118964),(308,15385147566806989971524),(309,9335178533710866424028),(311,9445872502354264948909),(312,9335178533710127669300),(313,9076784491345179041942),(314,8449626697142906290228),(315,1008859098793811989),(316,85767611654165),(319,18858360854),(321,20804460597),(323,1080925488924762133),(324,126458870505568),(325,1139536614974136372),(326,136904230969440),(328,762646328724427350998402899988),(329,136903425663060),(330,5192923327529778987907505672716340),(331,8449581681490282053765),(332,274854729018971232707811794950),(333,77380587593326032367927348),(335,21475221545),(337,62129319591983),(340,544758907139085351665345282100),(341,702644564997996597),(345,97318524297256),(346,132503030849576),(347,564565947767651412423493058613),(348,97318390079528),(349,169333179719700),(351,132503030603816),(352,1819630178432098350),(353,1139534415213010997),(359,138553901154417),(360,277331515718263861816842534956),(361,116556622143572),(362,85771907293237),(363,1878069771338424340),(364,1842148176568950825),(365,1819512527668027438),(366,14906365385719207501862),(367,53198639737299335484858408),(369,1139548160517439581),(370,596759038729724023150615363636),(371,76472859846120726573711412),(372,103372308125947652242915359),(373,9335020892328060756020),(374,959370085729984564),(375,1085494519158644788),(376,71637304380335269904613428),(377,153934379515911),(381,1139534415145148502),(383,2251609938311388875172779078991902),(384,7748189985644835847037650700091422),(385,423386197285658653),(386,153935184896017),(387,1441218408326119446),(388,67076517961750),(389,130870795243220740352475158),(391,15495814494059871223834),(392,136903559790678),(393,2535578531065224425210870703341584),(394,16644882545),(396,69219305198682468769243342),(397,1842040974185308206),(398,1085493418573537444),(399,1013430876867567812),(400,8376944683358037630180015489957918),(401,945823972746265076228264656927),(414,8389304349),(415,9335137992516717682876),(416,138553901154345),(417,20771337607270500553677534112361201693),(418,77380144799411770892738717),(419,8322211925),(420,15384998935372755279892),(421,3557007382),(423,626470505813431943620986159156),(424,7382466582),(425,1117010369560313872),(426,940944446718709459339522252844),(427,67299307004308901388319978416165470252),(430,136903559659561),(432,77379554463061318959358109),(433,9150598493085333971064),(434,131951865159708),(435,105784551419031453856014366),(436,1441218408326119455),(447,1031448572635545640),(450,116561924366468),(461,126038966186406545745215548),(466,589328980125787105439928926342),(467,3456759796463128533637020750392283929677709316),(469,1932092074602184724),(470,8120967255),(472,136350046027863),(473,56631157473327),(474,1117024664419237929),(475,5132063720527356960465788486303901),(479,15680241429891399680048),(481,18610368442077862137924355328336510980),(482,1139547611433017560),(483,15053020595190753755202),(487,563005485268770893),(488,932334193106534532),(492,2150173131190039546540496714457116),(496,2515281262251981731508037960089628),(499,64382863906313925882445969),(505,138554573111420),(511,138554371768461),(515,138555176222816),(519,14094852772111974023247),(521,18790817799),(522,128452427041132916653998094),(532,1139533865390080096),(544,51509653805871586026748073859455533060),(553,8120967199),(560,188022595969046),(568,8389492789),(583,193520556802079),(595,136354744402004),(600,9224371956382870790301),(605,1387177408264028189),(621,1085494519158989007),(625,218257487446025),(645,2150173130585465956269840052797468),(646,12839492374438441811996),(647,1139540463332327612),(649,60479649857628),(666,563016480988872735),(668,119696643127111071736283165),(670,193520556818449),(675,53332153065494),(697,193520556802127),(704,138553766936679),(711,72845344589573134576918664),(714,792315781208194134231807967285),(724,4026941462),(744,153935184723973),(748,130857387475110),(752,1080987062784270432),(753,15436906617),(756,1153060608063275196),(758,1080987062784229417),(762,18790645777),(768,139102516093015),(772,712735),(777,68725785681942),(778,8389378135),(780,84628718488138369597014082),(787,13429734148748914294828),(788,74357129229057803783684231),(798,69823657410009289765150852),(799,1135039063399170220),(804,74357239914028594649202823),(808,13503521126143398363182),(814,131407076245678),(819,8389402711),(838,14905478176595635576885),(862,208915598770235),(868,140754200223957),(875,1711436585126035516),(876,9445746396065931976861),(903,5192910944804508034723052925460600),(906,3449113),(907,4026695688),(908,129659803073003585993244677),(909,1823994134176776196),(910,3221405716),(911,1842008532686258180),(913,15385147558008749203476),(915,1751958533056086060),(917,1769972931565568044),(918,60479649857616),(921,6912622599),(922,3318029),(925,9187478468785342161058),(926,3547409),(928,102762605791365006471888902),(933,3514649),(934,3547417),(935,3186971),(937,227064654078039),(939,77380587593326032367927453),(941,3514653),(942,792313664112018044867078832132),(944,1035947775090065607),(948,3252517),(950,136355549855864),(951,3252519),(952,6510272565),(956,229252201406490),(957,9076770979996205965462),(961,14794766178158820032578),(964,170428396429350),(966,11252991316006586122306),(969,4612100396326377136148),(971,3547445),(972,436900847075794964),(976,69823657410009289765077124),(977,14942340130748496445506),(980,609136020865056176677292982406),(981,307041168527758110209454997532),(989,3547457),(990,3318109),(991,1121518367436087446),(993,3449161),(998,2150173131189928875084353894891550),(999,14610298737421724516418),(1002,125359358795872),(1003,3318111),(1006,9445746396066402181280),(1009,131951194325124),(1013,106398017173118718021640212),(1017,14943123743886230568966),(1020,18790916101),(1022,9335079443514820132892),(1023,2515281262251981731506388558430236),(1036,9445872508950864920789),(1038,3449191),(1044,25636356155),(1046,3006759),(1047,4401810305995681375456423547379846),(1056,1117012568181407864),(1061,9335065929974743187604),(1065,9445872508949925068945),(1067,633901773527669425848832401568),(1068,15053034108739421585474),(1070,74357461270451130555687062),(1082,1153058410315129045),(1090,1026874047126208553),(1092,1139534415213011092),(1093,125359358738473),(1104,7382769751),(1108,9445746396616225054880),(1111,436900846270316561),(1120,309517049676330112222436499502),(1124,53332152909846),(1127,1085494518219399334),(1133,1878069770868924493),(1135,8389378101),(1142,125354929758238),(1148,123314344747336099095494722),(1159,14020088513050138288205),(1168,1121517267924459716),(1170,68727060832285),(1171,2271793298505211346592742542278665),(1173,9298280541413258748117),(1176,77380144799411771899838671),(1178,2292187139941215088357867507892277),(1180,138553766936697),(1186,1531279404348096532),(1187,1711436585126027349),(1191,1116972980930379896),(1193,423386198426435604),(1199,563003286043926557),(1207,18790645779),(1220,1842020080779714564),(1225,1720442134777831503),(1230,1878056575655444533),(1234,8302003224201131188381),(1238,1540287703718486098),(1239,626473226892776360600414953525),(1240,3547447),(1241,2892057),(1243,25636610142),(1249,1139547610023633084),(1250,423386198426435592),(1252,169330495422517),(1253,3383639),(1254,3383607),(1255,2547993),(1256,3556950036),(1257,5704687638),(1258,136905372737751),(1259,3416445),(1260,986407079945412756),(1264,130857387319462),(1266,210014909112423),(1267,1531279404817883165),(1273,27716730902),(1274,23019110422),(1278,1130524467246309524),(1279,20804182038),(1280,76473265944715673285705885),(1282,1139543212245663908),(1283,3383679),(1284,3137917),(1285,5839167519),(1287,169330361147421),(1290,8744711522236567945300),(1291,1153060609405583580),(1292,170432422879279),(1294,1531292598890307652),(1295,1121514519011033236),(1297,210562987049040),(1301,226506979418206),(1303,3416405),(1309,3514721),(1311,2629941),(1313,210015110414430),(1314,3449173),(1317,66498779238544706425299091),(1319,3579082728199984545812),(1322,25636610158),(1329,991280),(1330,1139529467276009619),(1331,7382745136),(1332,15532635927910914818070),(1338,9445872508951536042172),(1340,262470492037476332793191841836),(1341,194069977014277),(1342,3481929),(1343,1265562078530797588),(1347,8523368657784918950023),(1348,9335025395928627650708),(1350,3416373),(1351,9445872508949925167261),(1355,3514709),(1358,414377899525832712),(1359,436895897663012893),(1361,25636380763),(1364,9335052421375286984858),(1368,1819512527466643500),(1373,1585320400853245969),(1375,2547772),(1377,1391681012522254396),(1378,3407932),(1381,4026966036),(1384,208915598639164),(1388,3121463),(1394,3375164),(1395,4026941478),(1397,68727664812061),(1400,563003285842878534),(1401,626473226634485921375244034180),(1405,169328817643540),(1409,1531292599561445461),(1410,8389361693),(1411,3449175),(1413,16108011641),(1417,67076517937190),(1419,436895897662758920),(1423,4612235510914550038588),(1424,4612235510914415722556),(1429,9076811516241478590614),(1430,1139531116677685405),(1432,27716730918),(1433,20804182054),(1434,1139514621251829917),(1435,8389361717),(1439,436899746758688776),(1441,277330607474187983474303238160),(1442,3514711),(1447,21475860509),(1449,208915598770268),(1451,47834460635174),(1453,1824004582758588422),(1456,2891836),(1457,53332622934076),(1459,8389304373),(1460,1787965337157812228),(1461,29058572326),(1462,193521630584924),(1464,15435964483),(1467,9335133486711153532949),(1468,68727664902204),(1469,1139543212245418021),(1474,2550390792),(1477,188023401275423),(1482,436899746758705172),(1487,72845455265533977341075592),(1488,218257487486980),(1492,68725651447861),(1495,188022797295635),(1497,9076816018191838306482),(1501,1860040527677202491),(1502,14228693133),(1504,1711498158918287452),(1507,1783483730447679532),(1516,1153060607593504956),(1517,1819630178902294581),(1520,8389361724),(1521,18791604244),(1524,2531609),(1525,5704687647),(1528,436900846270316552),(1529,8523409190731657134287),(1530,20804059167),(1534,33551491928950896100589612),(1535,9076766473643772076103),(1537,77380144799411771631329440),(1538,77380144799408473029337248),(1541,14020088513050473963580),(1546,5131994375935777747448446611333268),(1547,9445872508951536099516),(1548,1080981565830127687),(1551,20737663086),(1556,125354795540508),(1558,71939277558301698171330705),(1561,1135033560404377661),(1562,3547184),(1563,77380587570812985120424005),(1564,15384967400829514850324),(1565,1153060607593439420),(1566,123314603042287727034376258),(1568,153934379589637),(1569,6510272553),(1574,68725987065948),(1575,6510305365),(1577,2539539),(1579,193520556793885),(1580,193520556793941),(1582,436900847076155412),(1584,50583239385108),(1585,626464157218677831915835392145),(1586,207993875794555023565875363844),(1593,9150589481488032718968),(1594,5030646713494869977243921834754168),(1597,210027525054511),(1598,20804157471),(1599,3137817),(1602,23690199062),(1603,1585335794821406800),(1608,208915598762076),(1610,208915598639163),(1612,9150553421901131186296),(1613,210014908588079),(1614,169333179981877),(1615,210013029539887),(1619,4026712084),(1620,170427591024662),(1622,153937332477957),(1624,1139534415213011140),(1626,119696643127111072944242717),(1627,20605184100368234123130393486312914948),(1629,990910129817288852),(1630,2621629),(1631,1720568579890094159),(1632,207993875794555024665588318212),(1633,108312969494662),(1634,18790817812),(1635,21475860539),(1638,270245118055989268),(1639,60479716868155),(1641,210014908981327),(1642,25636487227),(1645,8892371093253319286929),(1649,33854018585804027250196524),(1652,67077121941551),(1653,23689609224),(1654,1819512527466668073),(1657,208919893876828),(1659,1116978477884440637),(1660,136354743648297),(1661,1139543212379906212),(1663,8188051516),(1666,193520556744781),(1667,77380144799411771899355281),(1670,6510272560),(1671,1139534415615606868),(1674,193520556802065),(1678,563003285909987388),(1681,68916815471344631917691028),(1683,14942340134597927993410),(1684,14610298741271156064322),(1686,53332622876701),(1693,8781690634858510205062),(1702,130307430326404),(1703,1477290084553752584),(1704,136349106503689),(1705,170431214927919),(1706,51509735027119074660946957828498800644),(1707,175930249420817),(1710,1711436586065690677),(1713,9445872513900143747292),(1718,6913007703),(1720,188023401275411),(1721,136354877866085),(1722,9335178527112722612397),(1727,129757876101284),(1728,129757876101316),(1733,1720437186371412047),(1737,8389599342),(1740,1130525566757953671),(1744,1540287703248683030),(1747,544993833457647638),(1748,138554572243065),(1750,9224480049372071608498),(1752,3539065),(1754,414377899525849108),(1756,990910679573217413),(1757,436895897662758934),(1762,153937466794013),(1763,51680402202650),(1764,138553901154425),(1766,74357461301979076927676551),(1767,62870046294216368882516103),(1768,125359358943328),(1770,9335178530961348853917),(1775,1139534415213011077),(1778,8523409190731656716435),(1779,557140118928181498678174949518),(1781,210014841978902),(1782,262472003526792244406432153644),(1786,131956697071719),(1788,1139547610023633044),(1789,21475270685),(1793,193520556818509),(1795,175928101806101),(1796,1548409),(1797,1139547611097399511),(1799,9335137992517186986129),(1800,116558701961237),(1801,18790662161),(1802,252559716987521837668862312452),(1804,72846562295392469364818062),(1805,1139547059529613432),(1806,126454307168284),(1809,9076838540038265684103),(1812,9335178530960543547549),(1813,13503521126143398363185),(1814,32039855016569794759639046),(1820,227064654274647),(1821,1108016365720846471),(1830,116561924366485),(1831,15503138903),(1835,25300754502),(1837,1878047778421571637),(1838,1842030525804879918),(1839,227056064118871),(1841,423386198426509320),(1845,1711436586065633325),(1849,1396176914292989974),(1851,66526963810396),(1855,59847953106111429574983815),(1857,136354743648359),(1859,1135026966690889852),(1862,1878056576125411410),(1873,1139547611433017559),(1875,3468379732013882720276),(1879,1842018981268070406),(1880,56494339979131811446129349467662991366),(1881,210014909112367),(1882,76473450434700800018735264),(1885,62125964107796),(1886,1116978477548609557),(1887,1139534415614607388),(1888,9076883578784056729766),(1889,9150598491985956544632),(1890,9150598490336890331256),(1891,76473708756679523212951740),(1895,125359358877792),(1897,6510272597),(1899,9335178533710396661980),(1900,77380587539282836839481501),(1902,1842126184927215624),(1912,3221405704),(1913,7583481873),(1916,51681073471508),(1920,126459139850336),(1928,1819512527667970077),(1929,1711543788650840109),(1933,2535563671855448907461402672087084),(1934,42540326499454122677642869551572164728),(1936,77380144799408472895103136),(1937,9150598491986426708088),(1939,127001042673703),(1940,21475762193),(1942,1116979577060319319),(1943,9335169517714511872120),(1944,1139548710609133732),(1945,9335137994716412084388),(1946,125358352932996),(1948,9076811514592278274183),(1949,9187491975735597891741),(1956,1842034377115516977),(1957,136355549839480),(1959,270245117116448776),(1961,9076879075184429351078),(1962,136354877866025),(1963,136355548954665),(1964,136354877866097),(1969,1035953273653952553),(1974,9335174030110769184956),(1975,126458870366249),(1977,433311053604868139712348897324),(1978,9445872513899338244253),(1983,16108011561),(1984,169330495365149),(1987,77380587539285585618550941),(1988,125358553489492),(1995,76473450434700800018342033),(1996,29058850869),(1997,1031444175731146949),(2000,131955623403604),(2002,6308945927),(2003,9335052420825128099997),(2004,210029672931415),(2007,125358687854678),(2009,224868919058498),(2019,193520556679197),(2020,175924880678941),(2021,1819630178902294557),(2023,1842008535035191302),(2025,32038969464750270773895174),(2028,1139535514053419196),(2033,463918593931976726),(2035,1139533859148005463),(2042,2211045119104011747347490360803356),(2052,175929444237329),(2055,8389042198),(2061,193522435891277),(2073,69219231389185426411004063),(2076,8389042205),(2085,4888652519338559649412119413268620)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2693017 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfa1a6c64d14a9 0x3b0201fc011002e 0x7400f435f8436 0x145c009c0130032) (w 0x76c0eb40198a4e 0x1a5c12f85b9140a 0xfc53a8d63062e 0x24c200ec62b0d96)) (q (w 0x8543a041d78ac2 0xdae60b8a04862f 0x1b2c01f80ab069e 0x80e0228202807f) (w 0x1ea21b6c0ab0b81 0x3c84009436f9e72 0xdee25f8c050fba 0xe0610585650025))) (q (q (w 0xe1e0fb862f1afd 0x7de31c81f70b75 0xf1a1c4c71b17b5 0x39741e343959e92) (w 0xc6298388872f 0xb140bc8164873b 0x4cc17c8103003e 0xda20bcc231022e)) (q (w 0x20405e43a18006 0x1da441240898112 0x4a05ec35503e2 0x1a7c03341f18142) (w 0x19e2e085bb06e2 0x5c00f43558c36 0xe6a008c01b0022 0x1ab4005884706e2)))) (q (q (q (w 0x5e19283548017 0xf1c76e80ad14c5 0x213c3a680030866 0xae4062401b8d5a) (w 0x6a056c1c9011a 0xdc4134401b8872 0x4cc73f40c58c36 0x9a61cf821d00fe)) (q (w 0x58a15cc3f702e1 0x2eca1aac7e3099a 0x2d6c4b7439b8342 0x18a21d1c0030e36) (w 0x1ec49343af8266 0xf061d088c2877b 0xf2e03f80810fc5 0x1a1e6c51b0025))) (q (q (w 0xe8445c43d38156 0x388a1eac7bb12f6 0x100c00943d7843a 0xf7e7cd8cba87b7) (w 0x2921e0c99b0781 0x30a02fccc700be 0x7c60e4858f03e2 0x163c0f884490025)) (q (w 0x183437a41f1857e 0x143c50243eb8c22 0x806355820087db 0x150c21a82d9078d) (w 0x29e053867c85b3 0x8820e0c2c90381 0x10c41ca42218a96 0x3be449a872d14ce))))) (q (q (q (q (w 0x273c6a943ef8382 0x28bc01243f19f66 0x68c3d98ba1151a 0x1f3c1ca8bdb0e3a) (w 0x13e427688f90f46 0xfba012c0f90382 0x13e427680250a96 0x10cc5a1402581f2)) (q (w 0x152c39683b314ce 0x2a3c1ed8a788347 0x7c21edc325065a 0xfbe03681f18392) (w 0x2b2c1928bd907b5 0x443ab827b0382 0x9f45b543db81f2 0x193c37c8a6710da))) (q (q (w 0xfbc44143fb8a96 0x2dea1f7c5f50286 0x30e4170898d06e2 0xff654680f9133a) (w 0x30d2200c3590f66 0x15ec03d88170562 0x349c216878717e2 0xcb416d8a790e56)) (q (w 0x267c32f81c10802 0x1cb203dc0f9129a 0xb6e2a5842d0c96 0x26346ba862b1401) (w 0x2cd467485e50d6e 0x181a200c01104f6 0x1e8c38f882100aa 0x4941fd840111f2)))) (q (q (q (w 0xb1c4e9807b0236 0x25344cf84f909da 0x7da03dc4eb0cbe 0x18ac3778a010d2e) (w 0x10060088b35131a 0x88447c8e5d01a9 0x269c21d894d133e 0x441db440380f6)) (q (w 0xedc13d8402876f 0x1ec2b784eb1e96 0x17947b6898680f7 0xf6c06a81dd064a) (w 0xf6e00186fd08ea 0xfc647c83f114f1 0x266c4ca8bfd0346 0x68e00684f909da))) (q (q (w 0x342f589910049 0x35419683270346 0x1ec1ed8003058e 0x9627584ed09f2) (w 0x2d8203dc0f50785 0xfec401857b1cba 0x1ffc288854b085a 0xc9c13e807a8347)) (q (w 0xd6c1f7853d065a 0x1d3451d88c506b2 0x371c08d81250f76 0xc24589886d10d6) (w 0x150c35f8aa309a6 0x1ee163865f099e 0x14f419683271685 0x1eec51d835906b6)))))) (q (q (q (q (q (w 0x150c551886d10d6 0xf6e1408ce28787 0xfee4a6899f0345 0x1cb440585c71661) (w 0x1f0c1dd44039c06 0x2b9c1ac85c90f6a 0x16e40228c98880b 0x1a3c34b84bd140a)) (q (w 0x1d846a88405135e 0xad432b867d0892 0x17944c684010c56 0x31cc1638467132e) (w 0x6aa022cb2d1082 0x233c3548d510412 0x21040228cdb0732 0x70c4628b2d18e6))) (q (q (w 0xf741f2843508ce 0x116275802512c6 0x1b2c022807b07f5 0xc22022c02502d2) (w 0x12ac554407b8a7e 0xdc24a83df02aa 0x176c1cc839f016a 0x169c1db86a90436)) (q (w 0x269c7a5831503c2 0x13ac4b18467008a 0x285201bc0250ade 0x4c32b867b0bca) (w 0xf740e188b5165a 0xb6c1e181a307c2 0xad4001802712ba 0x1bf43ab86c904f6)))) (q (q (q (w 0x5a436584eb0cbe 0x1160088037004a 0x9c0aac5eb12c1 0xf8420181a28357) (w 0xb1c1d982db0786 0x5a4365899b132a 0x13ac39d853f001a 0xe720d1c0110006)) (q (w 0x205c03b87bb1362 0x17ac2bd8bf11322 0x1240d1853f0876 0x1304116810b01c6) (w 0x3402281ab0e76 0x442758025006e 0xd640ec87b8804b 0x138c1ca8252806f))) (q (q (w 0x1163e782cb0592 0x25344cf80f1006d 0x94024c8a5065e 0x17947b6889a8217) (w 0x9e444e8acb064a 0xda0d1c00d09fa 0x22544ae832f1c22 0x22720d1c0030346)) (q (w 0x3427e825386ca 0x940d181ab0346 0xb540e341a38216 0x13041168db90556) (w 0x1a9c0d181c788ce 0x13ac012810b001a 0x42e09085a8804b 0x403c46f80f5016d))))) (q (q (q (q (w 0x267c0d1c3311596 0x944d584ff129a 0xb2e2b7892a8593 0xb2416584fb0355) (w 0xb1c08542cb804a 0x26a400682ce8217 0xb2e01282c90596 0x14fc37b825d10c9)) (q (w 0xcc4233873b0982 0x68a167c0110d72 0x13ec497895d09fe 0xb5616484eb059e) (w 0x15a42b383dd0025 0xb6c46383c30ffe 0xb1c04180d90766 0x1cec116853f01c6))) (q (q (w 0x268c4a884eb08ea 0x20e008800d1332 0xb6c0e0832d07e1 0x13e407c82c701aa) (w 0x197c041896509da 0x344cc89a312a2 0x9416482cb05aa 0x20e2b49032804b)) (q (w 0x3663dd874d048d 0x1a5c50282030b71 0x92101c62b1ac6 0x340e340258116) (w 0x1bf410141c78d4e 0x14e02989788407 0x1b24164c9d512ad 0xb0c4bb42cb8dfa)))) (q (q (q (w 0x25fc346810a85ab 0x20c1e288b912f6 0x42e29f84c10d4e 0x42c16185e105a9) (w 0x34029873b1242 0x3a8c4ab410b8022 0x1ef416586a70216 0x9427586cb0a1a)) (q (w 0xcc477c410b82d2 0x48480742c38a7e 0x4c2258361116a 0x130c0ea87030082) (w 0x101a165c2cf12ae 0x1cec11680e30586 0x3244b042c38022 0x101c16582c3004e))) (q (q (w 0x42e01284eb0216 0x342101c2031115 0xc9443d89c917d2 0x1f52161ca8f10a6) (w 0x4c32b867b0c56 0x2fac45c8b2d0586 0x1d5c1218203056a 0x4400680530dfa)) (q (w 0x13ac11a86a71d46 0x1a161c00d00a6 0xb0c08541fd83fa 0x18dc00942c3804a) (w 0x1ae261806a8597 0xb0e3538ea30585 0x1e3a05ec3770179 0x66c15d82cf8642))))))) (q (q (q (q (q (q (w 0x9dc49b897b093a 0xbc38f42bb880e 0x46442c8a8d1872 0x329c2ac87b3023e) (w 0x22e42388ef906b2 0x141427983310576 0xbe13b8937080e 0xba15dc0c9080d)) (q (w 0xbe012810b0586 0x112c2cb853f11bd 0x75438180410026 0x1884503806483ab) (w 0x130c0ea40658f62 0x266c16789c883ab 0x127406480030662 0x31a167c19b03aa))) (q (q (w 0x34167899501f2 0x64419140c783aa 0x1ec43d98a07151a 0x230c23883590382) (w 0x3241988949050e 0x70430e80648323 0x265407c847106b2 0x1ae40638191127e)) (q (w 0xbc0ea8331001a 0xb0c20384f30a0a 0xbe01284eb0216 0x101c0e3806b12ad) (w 0x19481c889480cb 0x1a5c1374065838e 0x17f431989770dd2 0x25e42f686fd0406)))) (q (q (q (w 0x52c0b740c7801a 0x138c11e825b0ea2 0x1d6c6a98143077a 0x3f408d89cd0e96) (w 0x2724666878f0f2a 0x24dc32f82c717d6 0x8d4197800d12f2 0x13d42838407018e)) (q (w 0x3427589791132 0x1ac20340c784f2 0x324451406b818e 0x1ac283889d13aa) (w 0x942758065018e 0xdea017c02f001a 0x222419f8701030a 0x33fc1f483d880cb))) (q (q (w 0x25344cf88c508e2 0x16a2035c6b90662 0x45c29f82c70d1a 0x269c3de8a8702c6) (w 0x2994032850d003e 0x5a44cf86cb1bbe 0x26044b184bf08ce 0xc543548025005e)) (q (w 0x26044b18065134e 0x12c2063c02f004a 0x1114420836f0d1e 0x1ac2b189a50896) (w 0x258c25f81690b86 0x31c4d580251302 0x36e431e40fd805e 0x3f44cb806b0ac6))))) (q (q (q (q (w 0x12fc233816909d6 0x26ac012898112c6 0x1ae008802f018e 0x220c804825d0f65) (w 0x1ac4d387050276 0x12fc23384eb0d72 0xcc4012898112c6 0x1ae01780c71356)) (q (w 0x72c1a28eb50025 0x396a063c7010ac6 0x3d3c3a281e5186e 0x7d431583250286) (w 0x3e403e85fd131a 0x2f8c2c740fd8e02 0x383c0e782bf031e 0x42e07c80d11106))) (q (q (w 0x265c354835f0ead 0xff419285e50bd2 0x744c6810b0e8a 0x4423a870101fa) (w 0x1ac09dcf5701fb 0xbc27580251302 0x1d2c3dc8f288297 0x11fc34289e482df)) (q (w 0x1d143a18a2f140e 0x2e8427183770286 0xa8c0e08bc70236 0x3e41638ebb13a6) (w 0x32646f3801e8323 0x3f43b640898112 0x944c084eb00d6 0x158c04441c1805e)))) (q (q (q (w 0x2b412a40898396 0x6540a6814f0796 0x28459a8013011e 0x9a47628089013e) (w 0x2260088b2d0396 0x224441816f01a1 0x2fac4624089934e 0x3f40a581c10112)) (q (w 0x1ac012898109d6 0x2194180408f805e 0x12740cd8063133a 0xcc44a6899f004a) (w 0x26ac035850509e6 0xb42012c02f011e 0x2a341708261133a 0x11c41ac85590f66))) (q (q (w 0x197c01288c51df2 0x13cc19880f9129a 0x23c4d5806b0a0a 0x17dc0314025805e) (w 0x269c4d5806b133e 0x96017808f004a 0x3c4197853f1df1 0x75c0094063914a)) (q (w 0xf638081ed007a 0x2292035d0391149 0xbc012808f832e 0xbe21e88ae804b) (w 0x7a056c1c31189 0x119c3548dcd03c2 0x10b451189928297 0x138c5d08140829b)))))) (q (q (q (q (q (w 0x5be3548dcc829f 0x6562ae85610631 0x2c5a0cbc55914f1 0x2bea0e0c37700ee) (w 0x147400941c79586 0x10d469441d58a5e 0x79603b838883af 0x2e540a180ff0236)) (q (w 0x205c3a687bb0876 0x4941ce41ed96da 0x1eec4d880f513fe 0x269c0f68b6d102e) (w 0x944cf894d1302 0x126024898083eb 0x15cc13e8435072d 0x2a8c1ac835b0afa))) (q (q (w 0x281c3dc88171666 0x1d0c3a5874d139a 0x28ec21a857c8407 0x2d8c5d087b91a52) (w 0x318a11ac5a906b2 0x220c2a184351ee6 0x34542bb857d0ae6 0x8f6008894d133e)) (q (w 0x2ccc63d8125074d 0x26c4503835b13fe 0x8f440b880b0f76 0x39c11a832d064e) (w 0x2cb41f780e301ea 0x80c59b89ab0a62 0x267c01281df118a 0x96e4c082c7129a)))) (q (q (q (w 0x80c4628b2d07dd 0x25344cf802517d6 0x258c5b389ab01f2 0xef212dc98104b6) (w 0x4f40a182810232 0x205c3dd874d06b6 0x153c247832d0a26 0x96c02440eb81d6)) (q (w 0x10b416c41f583ea 0x1d343dc88170afa 0x1f43cc81430e96 0x25344cf802504b7) (w 0x123a134c1f51302 0x28ec11e426f99d6 0x91c19683270f72 0xb1c10182350826))) (q (q (w 0x94298894d133e 0x10b43dd82d8847b 0x2b445908b1f10be 0x8f44d583310d72) (w 0x8f64a6899f004a 0x9bc40b811f01b1 0x1f411e88c5091e 0x39c4a6899f004a)) (q (w 0x12413480e301ea 0x96a024c1f51302 0x9407c894d133e 0x7d44c0804912c6) (w 0x36600882548093 0x20ba0fac0110451 0x4411542298022 0x8f600883d08457))))) (q (q (q (q (w 0x3e1a123c0110f41 0x443ab42558022 0x9a60088ed884b7 0xa6a137c0111829) (w 0x4415442798022 0xa1e008863c84fb 0xd3a14dc0110e75 0x4413342a38022)) (q (w 0x46008825e84cf 0x12da0e3c6b9038d 0x12fc6ef82b700c6 0x97e024896308ce) (w 0x58c154c6a90629 0x12fc4448195016a 0x14ac4d3896308ce 0x2244cb41638092))) (q (q (w 0x267c5f58191118a 0x23c29589a7129a 0x22418a41918092 0x269c024808f0a56) (w 0x23c0c881628113 0x1adc03d8d988323 0x12fc5658121135e 0x2314024888901c6)) (q (w 0x2d46a68f35134a 0x1244448ddf1962 0x47c08c81e480f7 0x1fc46da8a9d0f76) (w 0xdd40448483118a 0x9403d896301f2 0x23c4d3894d133e 0x258a03dc191131a)))) (q (q (q (w 0x38c0e340899752 0x119c1988025092a 0x2240248525097e 0x23c03d80899356) (w 0x65401e407b804a 0x220a047c4bf0a46 0x11140688683057e 0x741fe8f2f0e8a)) (q (w 0x1c04315808f12c6 0x26aa08cc07b0092 0xcbc08c806b80d6 0x1a3c5794119914a) (w 0x97c6ef8cb10a46 0x3e0208fc04912c6 0x6464f387f10f2e 0x26340c8811f00d5))) (q (q (w 0x1ec01288a50232 0x194380801c8233 0x12401280890a56 0x42a044c11900f6) (w 0x258c07c837514fe 0x42e024802500ca 0x47e4d58025166d 0x464044898d0216)) (q (w 0xd243a2407b80f6 0xed2044c963198a 0xaac0318247007a 0x12fc4448ddf0a46) (w 0xcbc044806b0092 0x1ec01288a501e2 0x14ac09d8162807b 0x33e403d8049007a)))))))) (q (q (q (q (q (q (q (w 0x3f44b1406380f6 0x124295806300ca 0x37a01ec11f007a 0x119c3bd8273037a) (w 0xb6c07c83168093 0x20344d88a2f1666 0x362a031c57d102e 0xfac23e804b0b2a)) (q (w 0x1eec3a68a2f140e 0xdcc40b880d1016 0x10ec5b88a4f0afa 0xf426081aa8097) (w 0x12e07c804a80cb 0x313c1e3406b801a 0x10b403dc2031f66 0x266c044c063086a))) (q (q (w 0x19403589951292 0x93401e800d004a 0x19601e84c3001a 0x7b2035c5f71309) (w 0x22742338a8901c6 0x205c49f87bb1bf6 0x344c8899516da 0x2654025895b009a)) (q (w 0x12e2b786a7001a 0x9401e80650bd6 0x1a9c0f58048809b 0x9407588c31bea) (w 0x8b2024c949007a 0xf402480e316ee 0x12404489608093 0x12c02689491336)))) (q (q (q (w 0x126012803d00ca 0x1242f58b371351 0x19401e80250096 0x12e2f5806a8093) (w 0x203408b81c50aed 0x8f2026c723027a 0x20c01a806b82ee 0x347bf8048806b)) (q (w 0xf141444049807a 0x19402486a7001a 0xf144bf40df807a 0x19401e80df0d4e) (w 0x2cdc20340658092 0x12401e802501bf 0x1484009404980ca 0x2662032c561032a))) (q (q (w 0x14fc0ae40eb966e 0x1dc3df82350e36 0x27440a181170236 0xb1c39989a30406) (w 0xcc4108804c81fb 0xd47cd404d81fa 0x229c0ef89d9118e 0x3c450f8b37052e)) (q (w 0x1304353804d01c6 0x37c00680eb0006 0x3db201ac4c11c16 0x2cdc06a8999064a) (w 0x1c5a026c00d12b6 0xc4ae823500ee 0x203454b87ea81ab 0x27241a487950e8a))))) (q (q (q (q (w 0x8d206ac2c701aa 0x35407c80f512ba 0x22206ac003058e 0xcc400189651346) (w 0x13406a83251eda 0x192c37a404d806a 0x3fc23e87410d0a 0x1e54503874b152e)) (q (w 0x25e44bd82910f1e 0x255c13b800d13aa 0xd64ea8035009a 0x2cdc006858101d5) (w 0x3172026c4c11c16 0x3e4527817303ae 0x26144ad837500aa 0x10d403d4055858e))) (q (q (w 0x15416d8f8900c6 0x26442f2898680ab 0x134001800d00aa 0x382c06f404d806a) (w 0x130c78040558982 0x13401a800d1c16 0x101c5d482c8806b 0x1240268055006a)) (q (w 0x3d62012c025007a 0x25cc01ac9ab02a6 0x11425d403d804a 0x2f6a022c33101e2) (w 0x1e8c2858045147e 0x1267cc885e808b 0x152402283e91aba 0x269c4cf894d09a2)))) (q (q (q (w 0x185401289730d72 0x269c01e802512e6 0x1164d3803d16ce 0x14434586030055) (w 0x10bc20a84a5093e 0x944b9894d071a 0x275c583819d1816 0x290c432886710d2)) (q (w 0x1143238555183e 0x269c01e83310d72 0x522015c02512e6 0xd44d3403d86c6) (w 0x2b4201ac02512e6 0x944b983310092 0x3a9a015c0350056 0x3e942a383c71f9e))) (q (q (w 0x1161d58794806b 0x1261e484450e1d 0x13670989b30a79 0x2a344e58a0f1359) (w 0x202a028c7450e86 0x50c2718cb51cbe 0x474078854900a2 0x35b44b940519fc6)) (q (w 0x1dc10885d080ab 0x13fc1e380351312 0x1ae42a48d1d029a 0x7c46a840358662) (w 0x9240f8406380da 0xd6578803480f7 0x944cb80551301 0x54c33389aa80ab)))))) (q (q (q (q (q (w 0x260402a802512e6 0xcbc078871680ab 0x148c29f8f971aa2 0xac02a80251c36) (w 0x3e9c1a28f1c8113 0x386c2918089114a 0xac02a8701004a 0x25cc4d58f2d0a7e)) (q (w 0x283c24f4089804a 0x1d143a18a8d1396 0x19740f1836281ab 0x4c415f8f97173e) (w 0x220c03681cd08a2 0x3c406a83050286 0x1c0470d8523114a 0x265c1c8802b00aa))) (q (q (w 0x944b989ab02a6 0x3e9c42040df8112 0xad40ed80eb86c6 0x148c06f825b0092) (w 0xac02a87011c36 0xb0206fc0251356 0x96c3dd871b04f6 0x22943fd807701ce)) (q (w 0xba47d289c512a6 0x37c46281230606 0x386c291899f129a 0xe4401580550e02) (w 0x25cc4d58153132e 0x50a03bc089004a 0x25cc45280f101aa 0x34c74140d5804a)))) (q (q (q (w 0x72c02480eb1e42 0x2312024c7010a46 0x1f406a80491cc6 0x265c1c8808900ee) (w 0x25cc4d581531c36 0xae02a80250056 0xac012820d12e5 0x2b447fa86d28057)) (q (w 0x98405e40498d72 0xb5c61c899d05c2 0x1561988a8d13ae 0x2c8203bc2511485) (w 0x2272044c3390a06 0x257c12940bd8bd6 0x3560948fe281a7 0x34e015800d01a5))) (q (q (w 0x25c444b843b0111 0xfca044c9750d72 0xac006854901a6 0x3712044c0250112) (w 0x10ec2bd88170e9a 0xac01280090a92 0x25244cd805081a7 0x2400680d3132a)) (q (w 0x34129802b004a 0xac006824d0056 0xac006824d0112 0xac01281a880a3) (w 0x2415d896a8113 0x15bc015800d004a 0x34c094834a81a7 0x3544b8405180a2))))) (q (q (q (q (w 0x340128051132a 0x3405e40518056 0x146028802b1146 0x1c6a05ec00912e9) (w 0x272c5ed8baf0ff2 0x205c40587bb0e9a 0x10ec2a48fa50af6 0x34e0068991127e)) (q (w 0x3562f5800d12f2 0x37e13482b3000d 0x9401580d50179 0x346b6899481ab) (w 0x35401280bd12fe 0x61442b40d58056 0xf2c06f40e78372 0x3dd479d84570b6e))) (q (q (w 0x1a4c50b88a90b42 0x1ad40c282190d1e 0x14ac07389c304aa 0x2d42628a650dfe) (w 0x354049808b1bf2 0x14a05ac02b00a2 0x144006856f02aa 0xd1c05a80d50126)) (q (w 0x14e012802b017a 0x17ac04480d30055 0x24e015800d0512 0x25240298c190069) (w 0xac00689951336 0x24c4bf802512e2 0x94064896a806b 0x24e029802b001a)))) (q (q (q (w 0x15541418ad90091 0x344c886150aa2 0xc198856f02d2 0xd404984750192) (w 0xd6029802b00a2 0xd4012820d12e1 0xa4c015403580a6 0x4a40224051806a)) (q (w 0x144022c0f9193a 0xeea028c08900a6 0x49c3e78e2d09c6 0x35c46d0840f0626) (w 0x1f043fa886501a2 0x252460c80550e8a 0x141435c845b1336 0x25c407c879309e6))) (q (q (w 0x258400689950662 0xac0298025006a 0x344ca85f300a2 0x2cda01ac02b00a2) (w 0x532028c1a309fe 0x14405e40538a96 0xac012893312da 0x1a4c12e8ac480a3)) (q (w 0x259c38184c510ea 0xcc401a86b900a2 0x944aa802b017a 0x2f423a805a80a3) (w 0x146028802b004a 0x1fc32b84490749 0x96c0f88013013e 0x14c415f88531f4e))))))) (q (q (q (q (q (q (w 0x22e443d853f080e 0x384c252820d1132 0x941c88fe31716 0x25e43a58129006a) (w 0x26c44368fa9001a 0x144141879f168a 0x21b47d489570056 0xa0c3cf89b1168a)) (q (w 0x3cc46b1405580a2 0x21d42918a1680b7 0x747f18ebe8113 0x74c3158089033e) (w 0xac01a800d004a 0x101a00ec0510252 0x15bc015801d041a 0xd1a00ec05100aa))) (q (q (w 0x7600e8051008a 0x1bf41068771080d 0xac0288035003a 0xe046018012803b) (w 0x962628f210416 0x9200ec08b0039 0x113c00940258396 0x234825867a8057)) (q (w 0xd612182bd0c5e 0x762012c7030049 0x6d44cc40458006 0x1560b7801e80a3) (w 0x72044cc7b1c29 0x2cb4063401d8402 0x1a0c36280108117 0x23c6a68f3504d6)))) (q (q (q (w 0x1c0465885231bbe 0x37940a5409385f6 0x260a04fc4bf0ac6 0x6643d140b59fce) (w 0x31e7e38c571a4e 0xf32064c4db03e5 0x13cc18040d18a5a 0x28400c40d38a0a)) (q (w 0x6241f3801281ab 0x39e4328a5481bf 0x3ae00e821f1c51 0x364078c01d0735) (w 0xd7c1bf8f9b01eb 0x1aa42d382ef09b6 0x25d46e480f9803a 0x14207ecda90c0a))) (q (q (w 0x3f424e85ef1c9e 0x3fe248816481fb 0x2bc17686e11b59 0x7407f86ee815f) (w 0x1a5c34f8e0901ff 0x2ac315836d140a 0x74057410b803a 0x2bc1eb824a815f)) (q (w 0x2c2c35485a71afe 0x42c00e84670156 0x1fc1e9410b81fa 0x46600e82b50432) (w 0x2ac67d85ef00a1 0x14600e80fd0216 0x87c11786a102c9 0x69a08ec01d0362))))) (q (q (q (q (w 0x42c07e860100a2 0x1aa40b080c880a3 0x152064c01d0c56 0x15623383830106) (w 0x5da028c60500a1 0x43c00f80d1091a 0x3aa041c01d020e 0x81a068c53113fa)) (q (w 0x341a040fd803a 0x42e02889ab01fa 0x2a8c7e3814f0f9d 0x3bc50387151476) (w 0x1ec43da87b901ca 0x22941928359006e 0x1a7c16d80eb01fe 0xdb450289970d2e))) (q (q (w 0x267c4d3862b01f2 0x3f400e80030156 0x59404186ec81d7 0x20e00e86950d1e) (w 0x3bc2808125196d 0xc9401b808506a2 0x19140ba85430106 0x197c4cf86a9132e)) (q (w 0x10ec0e188c50442 0x20e00e8257114a 0x3aa042c10f052d 0x14408580fd062a) (w 0xdfc057805481ff 0x20c07f85a71afe 0x119c38581c3118a 0x197c2b780030156)))) (q (q (q (w 0x3f408580eb0876 0x1922041c01d00a2 0x253c1be89a70552 0x12fc658808f020e) (w 0x20c4c088891bbe 0x42c233805101fa 0x3247aa4083803a 0x3d5c04180510216)) (q (w 0x3dfa047c08300a2 0x23c00684c11c16 0x2172041c0830216 0x1d4c515408f8d52) (w 0x35b44cb8cfb134e 0x2be00e80ab0a92 0x32600e80ab1e65 0x28a075c5230eda))) (q (q (w 0x64c06f826f0796 0x87c08e8a4b0452 0x28e00e81cd0a46 0x253c42585931b9d) (w 0xbb411b82f10796 0x73429180c90156 0xb7c69d40ff803a 0x86c15981110c86)) (q (w 0x3fc192822b06a2 0x148c06480a30122 0xdfc0f080ab1afe 0x740e685a70516) (w 0x253c04c80ba8147 0x6c4083871d0122 0x78405580a301c6 0x220c0e685a70516)))))) (q (q (q (q (q (w 0x148c06489a71de6 0x4a430488c5003a 0x25cc057898101d6 0x24602889ab0106) (w 0x28e00e81b101a1 0x2f1c7e986c119fd 0x1d347e4829f0286 0x1bc65a88170f76)) (q (w 0x25344cf85491f4a 0x18ac05188a500fa 0x25cc2b784cb1eae 0x24402889ab0106) (w 0x111432b818080df 0x1a6436182951f36 0x18ac3808ed704f2 0x26ac03789810a46))) (q (q (w 0x2447ab801d00a2 0x1be07e805180a2 0x746fc81671385 0x346218f6e8123) (w 0x20c05e806f0122 0x353a028c10b00a2 0x16f2037c5d90856 0x1443658d7f0572)) (q (w 0x11a041c01d0156 0x46400f83830102 0x6bc0e4803501b2 0x7405581b10462) (w 0x25e407c897e806b 0x334c02f835a808f 0x213c3dd80031e26 0x2114503884713ae)))) (q (q (q (w 0x264402fc6b90d5a 0x2462f7805101f2 0x144048899b00bd 0x259a023c5ef008e) (w 0x144023896d00be 0x38e44bc40478bfe 0x1ab442286670bde 0x338a023c04700a2)) (q (w 0x186c06c86bd04f6 0x6bc4b58d7f070e 0x2ac02881b30362 0x3e470e4091803a) (w 0x10442f78091112e 0x1ae44db86f51e26 0x211c4eb884f0f76 0x1443568845140e))) (q (q (w 0x1ab442787bb169e 0x27c585409180a2 0x1eec04889710782 0x11e02386ad109e) (w 0xa62042c01d0109 0xbf430682cd0726 0x1bd417c80591e26 0x1eec09486b90bde)) (q (w 0x211c4eb884f1362 0x1443568845140e 0x2302023c5ff008e 0x24655183592036) (w 0xa4150872b0319 0x1cf41ad8cc71aae 0x171437a40298f76 0x1f2443683bb013f))))) (q (q (q (q (w 0x17d4660802d0052 0xd44418d51087a 0x11d40908125118a 0x1ae4029899f0006) (w 0x229402880f9132e 0x2b2014c01d008e 0x11c6a883b9006a 0xa40a0402d81f2)) (q (w 0xa602388a5005a 0x1ee440b834d0121 0x1d0c3a5874d140e 0xa2016c6b900a6) (w 0x1b2c383802d15d6 0x3e44cb899f0006 0x11c4c080510d72 0xb655f8bf48053))) (q (q (w 0x1b46a882bf07a5 0xa44d34035803a 0x1541bf4029808e 0x229411883150b4e) (w 0x1440e188c5124a 0x11c4c080290876 0xd0c36b4029803a 0x2cac34885bb0c36)) (q (w 0xc02881170242 0x99401840538ade 0xd41b880e304c2 0xc7c24a80c10e3e) (w 0x142442c8209042a 0x5ec17e84eb09ee 0x275c629805317c2 0x1ecc3db89cd140e)))) (q (q (q (w 0x33fc325864d0f62 0x16ac35c816b06b2 0x12fc233899f0006 0xcdc055831d031e) (w 0xa40d988a500a2 0x25cc4d380f9132e 0x9f2018c01d008e 0x2fcc71d85d51e46)) (q (w 0x19144cb85a70d52 0x119c35c816b0c86 0x22940288337097e 0x25cc014801d0366) (w 0x142014c031008e 0x11c4c080290cce 0xc940c480628063 0x1ec43a183590282))) (q (q (w 0x182446280590396 0x14e00e81b10252 0x14c67b805915c9 0x1441c880538252) (w 0x15602380310052 0x8740b286950bb5 0xbb4452894f0362 0x5ec1c58325066e)) (q (w 0x186c00e812900a6 0x265c2d38d7f03c2 0xa4055805100aa 0xc600e8031008e) (w 0xefa029c0470eda 0x1d2421f82af0c86 0x1840a088830bb2 0x874003806d0796))))))))) (q (q (q (q (q (q (q (q (w 0x18fc176826d0496 0x20c1bf861b07ee 0x1b2c02985a71afe 0xa409480ab00a2) (w 0x740238031134e 0xc61f182d08053 0x752014c2250051 0x119c002823100d6)) (q (w 0x3b445e4047803a 0x119c002804709d6 0x2bac44e4005803a 0x3dbc35c85f3000a) (w 0x130404280fd001a 0x30ca002c0510052 0x1b2c5f0833706ca 0x6cc032829b09d6))) (q (q (w 0x14400289d50082 0x1600e8029001a 0x10600e82070051 0x14020835d0051) (w 0x11e0fc8028800b 0x25e430480251179 0x104333800d0be6 0x9600280510052)) (q (w 0x8ec20882a507b5 0x1f40b581870c26 0x4a401285f31866 0x10400680050d96) (w 0xa432f80510d72 0x140238040800b 0x741718066800b 0x965028697197a)))) (q (q (q (w 0x5c5a940298c56 0x3932005c01d0016 0x382400bc1651fb2 0x2854502836d0d3e) (w 0x142d582d312ca 0x10600e80ab0cbe 0x1b42be8edd11f1 0x82434083d30856)) (q (w 0x33543c48cbf0c86 0x17c38387ab061a 0xa7450c82590162 0xd6c1f583590052) (w 0x1eec055865f0ade 0x28bc427874d1362 0x28ec4228a07108e 0x7402086ad109a))) (q (q (w 0x32fc71540298006 0xb741868cd5041e 0xfac1ad835919da 0x89401440419062) (w 0x4c2b483548053 0x8dc34786370212 0x87c1118ec71876 0x740028231165a)) (q (w 0x1460028fa0808f 0x85c03986450561 0x1dbc5b4878b1dba 0x32fc6948d2711f2) (w 0xc344148cd50f12 0x96427d84f90f56 0x1e2c1584053803a 0x6c7578b5b187a))))) (q (q (q (q (w 0x39dc2be854b002a 0x286412c812500a6 0xc1c1ac8c530162 0x1eec1f5835b18b2) (w 0x28bc427874d1362 0x28ec4228a07108e 0x14400dc6ad109a 0xd6c156804080a7)) (q (w 0x104c65683a30083 0x1d345038a3b00a6 0x211442687bb1362 0xa402886ad109e) (w 0x150c01840298006 0xc665f85770afa 0xfb2028cc590c31 0x13ec4d5862b043e))) (q (q (w 0x2ac002896309d6 0x2f040334053803a 0x15600e8a2f13ae 0x31ec05284390255) (w 0x21941ad8c870dea 0x1543d9879b101a 0xcd46268c4f0a96 0x2ac5f083250656)) (q (w 0x144b1801d0d72 0x14e4d38053133e 0x28141b6869f002d 0x14c4d5862b043e) (w 0x744d380050156 0x21b401886d0802f 0xcd407d881710be 0x102018c6b917c2)))) (q (q (q (w 0x1d2c4e68a070f72 0x34140288d270e86 0x5a020c5770ae6 0x5e0148003044a) (w 0x31ec5e38ba101b5 0x21ac199832906b6 0x76401b87b90f3e 0x258c27e899f0382)) (q (w 0x144b18ebd000a 0xa40018017114a 0x153c13f813c802f 0x8dc46280e30242) (w 0x13ec4d5821f008e 0x25cc2b7870b09d6 0x7400289631da6 0x16f406285ba806f))) (q (q (w 0x5c21d80ac808f 0x4bc59f40538052 0x28bc00289630876 0x31d2030cb6d101a) (w 0x25cc3858f7502f2 0x87c0028963068e 0x1a6c350801d1356 0x18407181650d2a)) (q (w 0xdc5b688171362 0x133432f821f00a6 0x144d5856f002e 0xde00e80290156) (w 0x205c38d87bb1f95 0x2e545b680710236 0x3af427e81c1167e 0x258c0018037114a)))))) (q (q (q (q (q (w 0xa421d899f000a 0x180c00b4037802e 0x267c03a4037806e 0x5c01b800512c6) (w 0x7410380178052 0x5943cd824e8053 0x14021801d008e 0x9c2f98206806f)) (q (w 0x11e00e80050d56 0x32144f9874302bd 0x28ec02040538242 0xd6407987b9113e) (w 0x87c19284eb0e2e 0x3db437e81a500b6 0x1f4002800d0682 0xc07e8047003a))) (q (q (w 0x28241f54041802e 0xc627d80311922 0x3f202dc5f301f9 0xc2d580470062) (w 0x142018c0170082 0x1ee438a8a3b1a0a 0x3dfc07e40418f6a 0xc600b8031001a)) (q (w 0x5c014865f03f1 0x740b240178062 0xc600e81b08053 0x43a023c01d020d) (w 0x740804051803a 0x19600e833a80c3 0x79a033c01d0341 0x740f7406b803a)))) (q (q (q (w 0x1f600e821e80eb 0x8aa041c01d03e9 0x741184085803a 0x28e00e82328123) (w 0x3192056c01d0f55 0x7412040af803a 0x2ee00e88848163 0x9e205ec01d04e1)) (q (w 0x740d940c1803a 0x34600e8274818b 0xb9a06dc01d05c9 0x7417540eb803a) (w 0x3e600e82ee81db 0x6ba07dc01d0205 0x7415140ff803a 0x40e00e837e8203))) (q (q (w 0x99a055c01d0155 0x7401f4107803a 0x3c413d80d8803b 0x36c32a80d8807f) (w 0x29e2084c00501f2 0x1af40098505007e 0x18b42088b53128e 0x36c78989b70c36)) (q (w 0x190c3dd89d7140e 0x364c4278847108a 0x169c00180050d5a 0x1aa426d86b901f2) (w 0x1eec0558024807f 0x1ab44238a2f109e 0x17c4002862b12ae 0x13cc3e64025802e))))) (q (q (q (q (w 0x2ac208800b0a0a 0x14d42f889b70dea 0x275c517897b0006 0x1ab44228a07108e) (w 0x944c186b912ae 0x5c002897f093a 0x98c35c809e804b 0x942148967009e)) (q (w 0x255c3568845140e 0x4a012c005002e 0x1b1407886ef07ea 0x1aa46c0810900d6) (w 0x260c4b3862b09b6 0x1400b8957068e 0x25ec01f406b8b4e 0x944bc806b12ae))) (q (q (w 0xfe00b800512fe 0x25e401f8e3912cd 0x5c3568845004a 0x3402d8978804b) (w 0x5c012803f9302 0x343c222801c804b 0x144b287010192 0x642228100803b)) (q (w 0x2ac38080c906d6 0x26ac2e18dc88033 0x1ae01289d50032 0x36431680f11d0d) (w 0x136c354835f1afe 0x1ac4cc85a701f2 0x6601280190156 0x18341b480d30015)))) (q (q (q (w 0x1eec51789d7140e 0x213c42388451b26 0xc00282d30d5a 0xc6c1ac400b802e) (w 0x1ae326864b078e 0x4845fa821314d1 0x3343a78822813f 0x1af43bc80c98c4e)) (q (w 0x1c62066c9d70656 0x1da41bb808700ea 0x2f1c6aa87350bea 0xbd40668ab1028a) (w 0x51203ac21318a6 0x1d417c813f059a 0x267c2d58209006a 0x3ac201ac00512c6))) (q (q (w 0x1a2c2e6838f0752 0xbf417b81250d12 0x2074789809f006a 0x26c43a68a2f13ae) (w 0x21b4432886710d6 0x1414279806b14aa 0x5a44cf86b90006 0x64005800512c6)) (q (w 0x944ea849d0156 0xef40a28b84806b 0xd6c663833501d2 0x152035cbe118c2) (w 0x15635c89d719e6 0x2ac412287d706cd 0xa203acf130da2 0x29143a080e3197a))))))) (q (q (q (q (q (q (w 0xb14166807510b6 0x171c17e82f7024a 0xd3452a864b00d6 0x5c00185ab136e) (w 0x1543cd899f0d72 0x1424e800b12c6 0x2ac00c802513aa 0x258c01a805510ca)) (q (w 0x127405580190016 0xd601289d5000a 0x13cc18085c717e9 0x281c02a8a550a0a) (w 0xd43d887b3139a 0x144b180170006 0x2ac00c800b133e 0xd601289d5093a))) (q (q (w 0xd402ac33d1149 0x1274002800b12c6 0x64055802513aa 0xbe4064830e806b) (w 0x1ae166832b0d7a 0x36431680f102b5 0x136c354835f1afe 0x2ac4cb85a701f2)) (q (w 0x2ac00c80350016 0x6601289d5093a 0xd678d855913e5 0x9400c89d50449) (w 0x1d60be800e8033 0x33c30280ab0015 0x1403a804f025a 0x7203ac019004a)))) (q (q (q (w 0x13c00780570316 0x1ac6f6400f800a 0x21544d881fb1e26 0x1fd458382130f62) (w 0x36845ab80590ff6 0x116c09486b90722 0x18542a88a0b020a 0xe410d81fc803b)) (q (w 0x3fc1c2801101b2 0x35fc08180430c5a 0x744cb85a701f2 0x258c4cf897300aa) (w 0x142d580ab01fa 0x6403a800f0006 0x194c6164011804a 0x11440a3803d1d86))) (q (q (w 0xe2c4cb88830a7e 0x17cc0f480790c2a 0x132402a80d70252 0xf64b1899f12e6) (w 0xf1c32181fb01cd 0x8140508eaf1c32 0xd1436c84eb02b6 0x14fc2a884511a0e)) (q (w 0x185445e889d10fe 0x5641c5839300f2 0x35c0948a0b0376 0x17cc0ee896b004e) (w 0x4401e800d0e06 0x3c00180050d72 0x3e012801900ea 0x1a4434a80430051))))) (q (q (q (q (w 0x1a7c0814011800a 0x140758029177a 0xb2a00cc07d0156 0x1a5c34e8dd5075e) (w 0x4400c80fb0086 0x2c4d4807d165a 0x72c2b180ab093a 0x1ab442787bb0782)) (q (w 0x460128005001e 0x3c2f780fd134d 0x6600785c31efe 0x50c1998a190779) (w 0x228c019835914c6 0x1d343dd80030022 0x1ab442789b118a6 0x344d3800512c2))) (q (q (w 0x18140078019132a 0x644ca800d134e 0x1f3403b4011801e 0x7200cc50509e6) (w 0x344ca899b0b56 0x25841a380cf134e 0x3c0088971000a 0x2040bf400f8006)) (q (w 0x762ff800e8023 0x5c00e828d1301 0x4540074025801e 0x9e07e800f1eb2) (w 0xce06c80670051 0xe6410d80f502b5 0x1aa42e185d50bae 0x2c410d8032807b)))) (q (q (q (w 0x3d4c14780068067 0x26ac0fb803d0066 0x10c35480fd003a 0x16ec1fb83850072) (w 0x3c32f80050156 0x1e01385a70206 0xc043698eb30075 0x141427989d710da)) (q (w 0xdc589879b1362 0x2c4b1899f05ee 0x3447a982c50412 0x1ae431f81710486) (w 0x186c1fb80070d96 0x1aa402185bb0206 0x2ac07e80270b4e 0x197c00b8003000a))) (q (q (w 0x26aa003c49d001e 0x484778400b880e 0x3c3018006802f 0x9e1888972800f) (w 0x166c1a9844700d1 0x3bcc0e5853f0b3e 0x197c02a86150e0a 0x386c02781290992)) (q (w 0x25cc4b18a0b118a 0x940078005003a 0x3c30180fd000e 0x202c00a857c800b) (w 0xaa003c7430fce 0x23b2007c0bf0892 0x2ba00ac00508a6 0x4f40b680cb00e2)))))) (q (q (q (q (q (w 0xd640ef81ad0046 0x153c4f987b10e86 0xc00a88c50242 0x26041ea8db0802b) (w 0x5440f84015802a 0x4cc04c807f037e 0x147d7401d8392 0xfac02f89388047)) (q (w 0x2ec3568845140e 0x330c0834025800a 0x178c4f085d902de 0x3354104853f0c86) (w 0x96405687891052 0xd6c1ac8c7b07d6 0x21143dd89b1140e 0xae0028467109e))) (q (q (w 0x5bc34f8cc30051 0xe2c29f86430baa 0x21b41dd853d0dea 0xdc423387c9102e) (w 0x1ab2014c6a9087a 0x24403e80ed0056 0x50a015c6cb02d2 0x1e147e982b100e6)) (q (w 0x2f1c39381251742 0xfac12c83291b4e 0x281c1ad835918f6 0x21143dd89b10e9a) (w 0x334c1ed4033909e 0x30a401986ac806f 0x1405d80250056 0xdc52a40258006)))) (q (q (q (w 0xd5c558402b8d72 0x72406f4037a036 0xa8408b8883011e 0x26c451d80371952) (w 0xc94015886d10d6 0xd6c1ac8cc704b2 0x2294018899f08ce 0xae4cb86b915d6)) (q (w 0x50c00f802100c1 0x14fc39f84e302de 0x334c80d87830f9e 0x28ec6298aa3136e) (w 0x1ee44e68a070e2a 0x265c01587b10f6a 0x2bac45280910bca 0x26344cf84670d72))) (q (q (w 0x45d0402b800a 0xef45e387f30282 0x1d346298c7b1e22 0xca41ad82591362) (w 0x2dc654400186b2 0x3bc7038f110aee 0x28ec02280c71f8e 0x7c7ec81fe806f)) (q (w 0x385404780210026 0x314c3c48117024a 0x1b0401489b10616 0x72444182a1015a) (w 0x2cb407680a300c6 0x5a401880910a62 0x9644d5899f08ce 0x26342f28997064a))))) (q (q (q (q (w 0xdc4354021800a 0xd641ad89b10002 0x3bc072814e8003 0x1e7c694874b008a) (w 0x3f1c7888c7b193e 0x440b886d018e 0xd6c1ac8021114a 0x601589a7133e)) (q (w 0x3f1c077814f0a71 0xeea010ca3b008a 0x1aa421e853d17fe 0x5044cb8883022e) (w 0x18c1b885e50392 0x1f459680ed0146 0x314c01088a50a62 0x27343e187151476))) (q (q (w 0x43d887b50f72 0x26344d3802b1356 0xc2338025133e 0x600280150176) (w 0x8600280bb012d 0x60028001094d 0x168c10b882d1c55 0x20a465f80211776)) (q (w 0x2b4360878919aa 0x2864551812504b2 0x28ec183835918a6 0x26c43a6873d140e) (w 0x211442680330f76 0x17c3568a63109e 0x44b9896912da 0x540cd80030176)))) (q (q (q (w 0x146e84001800a 0x7a000c0011302 0x200ac04700a2 0x432f8f4b0bfe) (w 0x236c1804001800a 0x6a010ca2f1606 0x374400280030176 0x3a3200dc0050002)) (q (w 0x2cc2bb880d0d0a 0x2cc4044835a804b 0x17943dd89b1140e 0x202c07b80e9024a) (w 0x14f4017804d102e 0xae03d88828053 0x23140488b2d0052 0x144c6899f00a6))) (q (q (w 0x33542f286508053 0x1d0c0328a07047e 0xd6c1ac8fb304b2 0x10447c87ad1062) (w 0x26ac014854b1a4e 0x26344cf84fb09f2 0xa600289a702d2 0x29e47d98c7f1935)) (q (w 0x1ae41e78cc7078e 0x1041ac835b04b2 0x26c4220830a805f 0xa8440b80ad0bca) (w 0x3a401582591a2a 0x2cb40318a9d01ee 0xd6c1ac802f1356 0x23142a580910082)))))))) (q (q (q (q (q (w 0x269c01481df004a 0x5a4627899f0006 0x17dc002898d06ea 0x960028981131a) (w 0x29e438d8a7b1575 0xa627e83291e22 0xae69680dd153d 0x29e409283791b75)) (q (w 0xa619983290052 0x28bc38a8a3b0471 0xbe3d987b50f72 0xde43c2810d0561) (w 0x31ec53c87270052 0xca4199802f06b6 0x27345038c530056 0x13f4696854b000e))) (q (q (w 0x313c01288a51d7a 0x267c4c689810176 0x1400180010036 0x401189728003) (w 0x3c02003c0fd0003 0x2ec003401b801a 0x40068f63000a 0x1e32000c005000e)) (q (w 0xac470184610812 0xa0464289f50af6 0x2284464804d04b2 0xc2a4899f1a1a) (w 0x3f400083ad0252 0x1c6218000800f 0x1c05c8000800f 0x26340db898e800f)))) (q (q (q (w 0x179c07e4023800a 0x2d400d8980804b 0x6e00280070002 0x37ac02c8e730269) (w 0x213c4d889770252 0x1c3568845140e 0xfc00d80050002 0x1c7674001800e)) (q (w 0x226a000c0050002 0x142b787fd0116 0x262c2f78182800f 0x6e002800112d2) (w 0xa600086050125 0xcc62082f30eb9 0x314c45d800701e6 0x1eec4d8874d0742))) (q (q (w 0xa44ac86ad109e 0x6c4c2800d131a 0x262c4c3893b0002 0x144c7800512d2) (w 0x3402d8984800f 0x1c24e80230037 0x28645314007800a 0x8e356884f1362)) (q (w 0x8c00c8c9519c5 0x24ec29a85ef0ade 0x211c4eb8f13130e 0x26dc208884f0f76) (w 0x1ab44228a070dea 0x1400386b90002 0x3145a7889a8033 0x213c3dd801912b2))))) (q (q (q (w 0x1c00089690d5a 0x262c0008183000a 0x338a00cc00512d2 0x155414285cb059a) (w 0x1bd478982fd05f2 0x1ae409486151cae 0x275c42789b10f76 0x1ab44228a07108e)) (q (w 0x6a003c0070032 0x14003898d000a 0x66295808a800f 0x7a00dc5f9000d) (w 0x348a008c011003a 0x2fcc00a8db90a2a 0x119c2b1816f050e 0x3a00ec005097e))) (q (q (w 0xad404d8a1700ba 0x35341fc801503a2 0xdec1138819010a 0x377c65888890a46) (w 0x119c25f80c5067e 0x35ca007c0050e02 0x96c2f4868f06be 0x1c04295807d017a)) (w 0x562b7800b01fa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,224),(1,67),(2,229),(3,917604),(4,139104932773974),(5,138546787582048),(6,2040039),(7,76473450434696951257874472),(8,4888617854601046798017268682989608),(9,14631420108),(10,72846082373747896346255400),(11,3221479432),(12,9335137992516717240477),(13,991344),(14,1040455223410860191),(16,69293757470274384895452443003276771358),(18,16710951013),(19,117655798071382),(22,4026843167),(24,14295474325),(26,562167241490990181478502017394807570423830),(36,63140865363456266290697476670335975452),(37,15436906609),(44,227054990180374),(55,99140698899025102100791304),(65,12685000861),(72,118208171581587),(74,262472003120918834389696479263),(82,7748182559818357654923888069771280),(83,72846488431829688805089414),(96,1153060609002799278),(98,123709488275613),(106,9335065932719897845903),(108,12483674284),(112,520014597520597047355877880620281747537936),(126,2039848),(137,14610298719827592052753),(155,170431214903318),(156,72846082373759442560811048),(167,1788082988123308036),(181,8188182588),(203,2150170653798176430888464083681311),(214,18790735880),(233,139103523578070),(269,127005338427432),(285,8389091350),(292,9150242665829321605160),(346,132503030849576),(351,132503030603816),(383,2251609938311388875172779078991902),(384,7748189985644835847037650700091422),(400,8376944683358037630180015489957918),(472,136350046027863),(511,138554371768461),(711,72845344589573134576918664),(778,8389378135),(780,84628718488138369597014082),(910,3221405716),(934,3547417),(989,3547457),(1133,1878069770868924493),(1159,14020088513050138288205),(1186,1531279404348096532),(1240,3547447),(1254,3383607),(1258,136905372737751),(1259,3416445),(1273,27716730902),(1283,3383679),(1294,1531292598890307652),(1303,3416405),(1317,66498779238544706425299091),(1322,25636610158),(1342,3481929),(1358,414377899525832712),(1410,8389361693),(1447,21475860509),(1451,47834460635174),(1468,68727664902204),(1520,8389361724),(1577,2539539),(1584,50583239385108),(1598,20804157471),(1619,4026712084),(1635,21475860539),(1639,60479716868155),(1663,8188051516),(1704,136349106503689),(1707,175930249420817),(1782,262472003526792244406432153644),(1801,18790662161),(1845,1711436586065633325),(1886,1116978477548609557),(1889,9150598491985956544632),(1912,3221405704),(1939,127001042673703),(1995,76473450434700800018342033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2693017 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x27344a2868b18f9 0x4f43a28743145e 0x3c4b180151d7a 0x2c07e819b0242) (w 0x354061400f8ade 0x114415f81cd1f2e 0x158c07e806d1aa2 0x260048972802b)) (q (w 0x195410d806f0d01 0x13ac53e80c1056a 0xdd40a18a9d0e92 0x6400a89631d7a) (w 0x3c4cb88c5003a 0x2c38085fd0bca 0x2400089d50ade 0x1c000856f0016))) (q (q (w 0x281c05240098036 0x4f46538743066a 0x64a005c6b90e3a 0x20c06c801302ae) (w 0x23433e86550ca6 0x114409c858f07fe 0x3e00281cf057e 0x1d0c4eb8a0701c1)) (q (w 0x1c0d68ef10e8a 0x65a009c1210d72 0x142427b8625050a 0x2de4016816b19fe) (w 0x14141908742802b 0x15bc54e814309e6 0x4200cc0030002 0x82008c0910ac6)))) (q (q (q (w 0x15bc3cd89b110da 0xd2001c0030002 0x5c3a182a70542 0x267c4418d511c26) (w 0x3a00bc121129a 0x4c005806d01c6 0x17944cb80170152 0x258c4cf86cb000e)) (q (w 0x48411d8001018a 0x231400385fd09d6 0x27ca005c01b0012 0x1d0c15088db012a) (w 0x35447098ef10e8a 0x4844a6899f1106 0x3b0c04e80a6802f 0x4e400780c307fe))) (q (q (w 0xafc0e7801300da 0x38c00b80a908a2 0x1b2c2f28c61132e 0x40628963133e) (w 0xcd446281210476 0x17f4002800717c2 0x6c00480070016 0x355c0a781128017)) (q (w 0x1eec3a68cc706b6 0x5e311890e8027 0x217c4368a1d0602 0x314c07b80130fe2) (w 0x220c6a880030032 0x66c2fe83750022 0x15bc06289630016 0x1c00486b90002))))) (q (q (q (q (w 0xe00d894d133e 0xcdc582823b0029 0x229446281210d72 0xbfa005c99f129a) (w 0x5ac67f850909ee 0x42b7833717c2 0x22944a6899f0d72 0x6c001800b0336)) (q (w 0x44ea80070012 0xc2f280268007 0x2652001c01b000e 0xc4d3800d004a) (w 0x74a001c0070036 0xec40014009800a 0x292c124800e8017 0x12470983251106))) (q (q (w 0x267c2b788550e86 0x5a423a89ab129a 0x401885250396 0xbf47938a54801f) (w 0x464e68a0700b2 0x1ec40078b4f1149 0x18542aa85510022 0x172c52a400f932e)) (q (w 0x2734503805905fa 0x562f280068027 0x26ac0058129001e 0x4001849d0012) (w 0x17145ab400b8036 0x26c409b400f8b8e 0x1bd4667886d1bda 0x21547358017001e)))) (q (q (w 0x1ae409485a30026 0xc30a845b000e 0x1d0c00b8618801f 0x3c4cb801110aa) (w 0x258c30a85550aa2 0x244d586b90016 0x127400380010252 0x6c4a6899f0006)) (q (w 0xe2fe80068003 0x600180fd0002 0x1c00085f9134d 0x3400a89948007) (w 0x17fc000c0010006 0x26342fb80008007 0x2001c0050006 0xc002800d0096)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h12 h16 h27 h28 h32 h36 h44 h52 h58 h59 h63 h64 h92 h100 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693017 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3747,(R u1 Z3 1),(R u1 Z3 1)⟩,Z929,Z1957,(R u52 Z2665 52)⟩,⟨⟨Z179,Z3914,Z179,Z179⟩,(R u21 Z1133 21),(R Z2142 u58 58),(R Z2910 u116 116)⟩,⟨⟨Z484,Z4021,Z484,Z484⟩,(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96),Z2344,Z3304⟩,⟨⟨Z707,Z4138,Z707,Z707⟩,Z1757,Z2466,Z3525⟩⟩,⟨⟨⟨Z35,Z3799,Z35,Z35⟩,(R Z983 u91 91),(R u101 Z1997 101),Z2768⟩,⟨⟨Z335,Z3956,Z335,Z335⟩,(R u32 Z1190 32),(R (R Z2193 u44 44) u59 59),(R u121 Z2944 121)⟩,⟨⟨(R u27 (R u12 Z518 12) 27),Z4042,(R u27 (R u12 Z518 12) 27),(R u27 (R u12 Z518 12) 27)⟩,(R u85 Z1493 85),Z2366,Z3328⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z4157,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,(R Z1813 u100 100),Z2487,Z3579⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3841,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2031,Z2804⟩,⟨⟨Z403,Z3976,Z403,Z403⟩,(R Z1229 u96 96),Z2252,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4090,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,Z1536,Z2383,Z3418⟩,⟨Z773,(R u37 Z1875 37),(R (R Z2593 u116 116) u122 122),Z3653⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1083 21),(R u57 Z2076 57),Z2863⟩,⟨⟨Z455,Z4000,Z455,Z455⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2316 101),Z3193⟩,⟨⟨(R Z666 u69 69),Z4120,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u37 (R u1 Z1666 1) 37),Z2413,Z3463⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1907 37),(R u52 Z2648 52),Z3701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,Z936,(R u37 Z1961 37),Z2700⟩,⟨⟨Z284,Z3941,Z284,Z284⟩,(R u85 Z1156 85),Z2152,(R u57 Z2927 57)⟩,⟨⟨Z502,Z4026,Z502,Z502⟩,Z1447,Z2349,(R (R Z3314 u96 96) u127 127)⟩,⟨⟨Z714,Z4143,Z714,Z714⟩,(R Z1762 u100 100),Z2472,Z3547⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3817,(R u1 Z40 1),(R u1 Z40 1)⟩,Z995,Z2009,Z2777⟩,⟨⟨Z353,Z3961,Z353,Z353⟩,(R u32 Z1197 32),Z2198,(R u121 Z3039 121)⟩,⟨⟨(R u27 (R u12 Z522 12) 27),Z4046,(R u27 (R u12 Z522 12) 27),(R u27 (R u12 Z522 12) 27)⟩,(R u32 Z1503 32),Z2370,Z3335⟩,⟨⟨Z753,Z4163,Z753,Z753⟩,(R u52 (R u36 Z1821 36) 52),Z2537,Z3598⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,(R u85 Z1064 85),Z2047,(R u63 Z2815 63)⟩,⟨⟨(R u1 Z408 1),Z3981,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1242 57),(R (R Z2273 u76 76) u100 100),(R Z3155 u127 127)⟩,⟨⟨(R Z643 u5 5),Z4095,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1546,(R u63 Z2388 63),Z3436⟩,⟨Z805,(R u101 Z1889 101),(R u52 Z2604 52),Z3660⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1104 85),(R u121 Z2096 121),Z2887⟩,⟨⟨(R u12 Z463 12),Z4004,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1319,Z2325,(R Z3205 u122 122)⟩,⟨⟨Z671,Z4125,Z671,Z671⟩,(R u101 (R u65 Z1692 65) 101),Z2426,Z3491⟩,⟨Z901,(R u37 Z1913 37),(R u52 Z2652 52),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z953 27),(R u37 Z1972 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z298 u69 69),Z3947,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1166 85),Z2161,(R u121 Z2936 121)⟩,⟨⟨(R Z506 u76 76),Z4030,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u85 Z1475 85),Z2354,Z3319⟩,⟨⟨Z719,Z4148,Z719,Z719⟩,(R u36 Z1773 36),Z2477,Z3564⟩⟩,⟨⟨⟨Z61,Z3824,Z61,Z61⟩,(R u92 Z1020 92),Z2019,Z2793⟩,⟨⟨Z383,Z3967,Z383,Z383⟩,Z1205,Z2214,(R u92 Z3088 92)⟩,⟨⟨Z551,Z4082,Z551,Z551⟩,(R u32 Z1513 32),Z2374,Z3340⟩,⟨Z762,(R u52 (R u36 Z1828 36) 52),(R u52 Z2557 52),Z3614⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3866,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1069 85),Z2057,Z2829⟩,⟨⟨(R u65 Z434 65),Z3989,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1268 121),(R u37 Z2278 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z648,Z4099,Z648,Z648⟩,(R (R (R Z1601 u91 91) u96 96) u127 127),(R u63 Z2394 63),Z3445⟩,⟨(R (R Z824 u76 76) u96 96),(R u101 Z1894 101),Z2636,Z3666⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z3900,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u85 Z1108 85),(R u121 Z2109 121),Z2894⟩,⟨⟨(R u12 Z471 12),Z4009,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1331,Z2333,(R Z3210 u122 122)⟩,⟨⟨(R Z694 u16 16),Z4129,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1712,Z2437,Z3505⟩,⟨Z906,(R u101 Z1934 101),(R u52 Z2656 52),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,(R u65 Z27 65),(R u65 Z27 65)⟩,Z968,(R u101 Z1986 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z331,Z3952,Z331,Z331⟩,(R u85 Z1171 85),(R Z2168 u122 122),(R u121 Z2940 121)⟩,⟨⟨(R u12 Z513 12),Z4037,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u85 Z1484 85),Z2359,Z3323⟩,⟨⟨Z723,Z4152,Z723,Z723⟩,Z1808,Z2483,Z3572⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3832,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1038 u116 116),Z2026,Z2797⟩,⟨⟨Z395,Z3972,Z395,Z395⟩,Z1220,Z2220,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u12 Z567 12),Z4086,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1519,Z2378,Z3385⟩,⟨Z767,(R u52 (R u36 Z1837 36) 52),(R (R Z2588 u116 116) u122 122),Z3618⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1078 21),Z2064,Z2851⟩,⟨⟨(R u65 Z446 65),Z3996,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1288,(R u101 Z2307 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z656,Z4116,Z656,Z656⟩,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R u63 Z2402 63),Z3454⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1901 101),(R Z2643 u116 116),Z3674⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3908,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1128,Z2135,(R Z2906 u116 116)⟩,⟨⟨(R u12 Z475 12),Z4013,(R u12 Z475 12),(R u12 Z475 12)⟩,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2340,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z702,Z4134,Z702,Z702⟩,Z1729,(R (R Z2459 u16 16) u64 64),Z3519⟩,⟨Z923,(R u101 Z1938 101),(R u52 (R u36 Z2661 36) 52),Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3749,(R u1 Z7 1),(R u1 Z7 1)⟩,Z930,Z1958,(R u52 (R u36 Z2666 36) 52)⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3915,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u21 Z1141 21),(R (R Z2143 u44 44) u58 58),(R Z2911 u116 116)⟩,⟨⟨Z491,Z4023,Z491,Z491⟩,(R (R u92 (R Z1442 u91 91) 92) u96 96),Z2345,Z3307⟩,⟨⟨Z708,Z4139,Z708,Z708⟩,Z1758,Z2467,Z3540⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3810,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z988 u91 91),(R u101 Z1998 101),Z2770⟩,⟨⟨Z336,Z3957,Z336,Z336⟩,(R u32 Z1191 32),(R (R Z2194 u44 44) u59 59),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u12 Z519 12),Z4043,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1496,Z2367,Z3331⟩,⟨⟨(R (R Z749 u16 16) u31 31),Z4158,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,(R Z1814 u100 100),(R u57 Z2490 57),Z3589⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1060 85),Z2035,Z2806⟩,⟨⟨Z404,Z3977,Z404,Z404⟩,(R Z1230 u96 96),Z2255,(R u121 Z3137 121)⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4091,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,Z1543,(R u63 Z2385 63),Z3432⟩,⟨Z774,(R u37 Z1878 37),Z2594,Z3654⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1085 21),(R u57 Z2080 57),(R u52 Z2866 52)⟩,⟨⟨Z459,Z4001,Z459,Z459⟩,(R u92 Z1315 92),(R u101 Z2317 101),Z3198⟩,⟨⟨(R Z668 u69 69),Z4121,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u37 (R u1 Z1672 1) 37),Z2415,Z3465⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1908 37),(R u52 Z2649 52),Z3703⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3758,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z941 27),(R u37 Z1962 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z286,Z3942,Z286,Z286⟩,(R u85 Z1157 85),Z2154,(R u57 Z2928 57)⟩,⟨⟨Z503,Z4027,Z503,Z503⟩,(R u21 Z1452 21),Z2351,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z715,Z4144,Z715,Z715⟩,Z1765,Z2474,Z3550⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3820,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u52 Z996 52),Z2011,Z2790⟩,⟨⟨Z359,Z3962,Z359,Z359⟩,(R u32 Z1199 32),Z2201,Z3052⟩,⟨⟨(R u27 Z528 27),Z4047,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u32 Z1504 32),Z2371,Z3336⟩,⟨⟨Z754,Z4165,Z754,Z754⟩,(R u36 Z1822 36),Z2541,Z3602⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1065 85),Z2051,(R u63 Z2823 63)⟩,⟨⟨(R u1 Z411 1),Z3982,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 Z1245 57),(R (R Z2274 u76 76) u100 100),Z3158⟩,⟨⟨(R Z644 u5 5),Z4096,(R Z644 u5 5),(R Z644 u5 5)⟩,(R Z1547 u96 96),(R u63 Z2390 63),Z3437⟩,⟨Z807,(R u101 Z1890 101),Z2613,Z3661⟩⟩,⟨⟨⟨Z139,Z3885,Z139,Z139⟩,(R u85 Z1105 85),(R u121 Z2100 121),Z2888⟩,⟨⟨Z465,Z4006,Z465,Z465⟩,(R u92 Z1325 92),Z2329,(R Z3206 u122 122)⟩,⟨⟨Z678,Z4126,Z678,Z678⟩,(R u101 (R u65 Z1698 65) 101),(R Z2429 u127 127),Z3495⟩,⟨Z903,Z1931,(R u52 (R u36 Z2653 36) 52),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u27 Z954 27),(R u37 Z1973 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z300,Z3948,Z300,Z300⟩,(R u85 Z1167 85),(R Z2164 u122 122),(R u121 Z2937 121)⟩,⟨⟨(R Z508 u76 76),Z4031,(R Z508 u76 76),(R Z508 u76 76)⟩,(R u85 Z1478 85),Z2355,Z3320⟩,⟨⟨Z720,Z4149,Z720,Z720⟩,(R u36 Z1774 36),Z2478,Z3566⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u92 Z1023 92),Z2020,Z2794⟩,⟨⟨Z389,Z3968,Z389,Z389⟩,Z1214,Z2217,(R u92 Z3097 92)⟩,⟨⟨Z556,Z4083,Z556,Z556⟩,(R u32 Z1514 32),Z2375,Z3341⟩,⟨Z763,(R u52 (R u36 Z1830 36) 52),(R Z2566 u58 58),Z3615⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1073 85),(R Z2058 u100 100),Z2838⟩,⟨⟨(R u65 Z437 65),Z3991,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1271 121),(R u37 Z2285 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z650,Z4100,Z650,Z650⟩,(R (R (R Z1602 u91 91) u96 96) u127 127),(R u63 Z2398 63),Z3446⟩,⟨(R (R Z826 u76 76) u96 96),(R u101 Z1895 101),Z2639,Z3668⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3901,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1109 85),Z2112,Z2899⟩,⟨⟨(R u12 Z472 12),Z4010,(R u12 Z472 12),(R u12 Z472 12)⟩,(R Z1339 u122 122),Z2335,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z698,Z4130,Z698,Z698⟩,(R u36 Z1723 36),(R (R Z2456 u44 44) u64 64),Z3506⟩,⟨Z908,(R u101 Z1935 101),(R u52 (R u36 Z2657 36) 52),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,Z969,(R u101 Z1987 101),Z2753⟩,⟨⟨Z332,Z3953,Z332,Z332⟩,Z1180,(R Z2169 u122 122),(R u121 Z2941 121)⟩,⟨⟨(R u27 (R u12 Z515 12) 27),Z4039,(R u27 (R u12 Z515 12) 27),(R u27 (R u12 Z515 12) 27)⟩,(R u85 Z1487 85),Z2361,Z3325⟩,⟨⟨Z724,Z4154,Z724,Z724⟩,Z1809,Z2484,Z3574⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1044 21),(R u36 Z2028 36),Z2799⟩,⟨⟨Z400,Z3973,Z400,Z400⟩,Z1221,Z2221,(R u57 Z3111 57)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4087,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,Z1525,Z2379,Z3388⟩,⟨Z768,(R (R u36 Z1840 36) u44 44),(R (R Z2589 u116 116) u122 122),Z3619⟩⟩,⟨⟨⟨Z113,Z3876,Z113,Z113⟩,(R u21 Z1079 21),(R u57 Z2067 57),(R Z2856 u127 127)⟩,⟨⟨(R u65 Z447 65),Z3997,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2310 101),Z3186⟩,⟨⟨Z657,Z4117,Z657,Z657⟩,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),Z2404,Z3456⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R Z1904 u69 69) 101),(R Z2644 u116 116),Z3684⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z3909,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z1129,(R (R Z2138 u44 44) u58 58),(R Z2907 u116 116)⟩,⟨⟨Z476,Z4014,Z476,Z476⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2341,(R u63 (R (R Z3237 u31 31) u59 59) 63)⟩,⟨⟨Z703,Z4135,Z703,Z703⟩,Z1732,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3521⟩,⟨Z924,(R u101 Z1939 101),(R u52 Z2662 52),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3752,(R u1 Z9 1),(R u1 Z9 1)⟩,Z931,(R u37 Z1959 37),(R u52 (R u36 Z2667 36) 52)⟩,⟨⟨Z247,Z3916,Z247,Z247⟩,(R u21 Z1142 21),Z2145,(R u57 Z2924 57)⟩,⟨⟨Z492,Z4024,Z492,Z492⟩,(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96),Z2346,(R (R Z3312 u96 96) u127 127)⟩,⟨⟨Z709,Z4141,Z709,Z709⟩,(R Z1760 u100 100),Z2468,Z3545⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,(R u1 Z38 1),(R u1 Z38 1)⟩,Z989,(R u101 Z1999 101),Z2771⟩,⟨⟨(R Z349 u69 69),Z3958,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u32 Z1193 32),(R (R Z2195 u44 44) u59 59),(R u121 Z3027 121)⟩,⟨⟨(R u27 (R u12 Z520 12) 27),Z4044,(R u27 (R u12 Z520 12) 27),(R u27 (R u12 Z520 12) 27)⟩,Z1500,Z2368,Z3333⟩,⟨⟨Z751,Z4159,Z751,Z751⟩,(R Z1815 u100 100),Z2511,Z3591⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1061 85),Z2045,(R u63 Z2811 63)⟩,⟨⟨Z405,Z3978,Z405,Z405⟩,Z1235,Z2261,(R u121 Z3138 121)⟩,⟨⟨Z618,Z4092,Z618,Z618⟩,Z1544,Z2386,Z3433⟩,⟨Z775,(R u37 Z1882 37),(R u52 Z2600 52),Z3656⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1086 21),Z2086,Z2869⟩,⟨⟨(R u12 Z460 12),Z4002,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u92 Z1316 92),(R u101 Z2320 101),Z3200⟩,⟨⟨(R Z669 u69 69),Z4122,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u37 (R u1 Z1677 1) 37),Z2417,Z3467⟩,⟨Z883,(R u37 Z1910 37),(R u52 (R u36 Z2650 36) 52),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z944 27),(R u37 Z1969 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z287,Z3943,Z287,Z287⟩,(R u85 Z1158 85),Z2156,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z504,Z4028,Z504,Z504⟩,(R u21 Z1456 21),Z2352,Z3317⟩,⟨⟨Z717,Z4145,Z717,Z717⟩,(R u36 Z1770 36),Z2475,Z3551⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3821,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1010 u28 28),(R u36 Z2016 36),Z2791⟩,⟨⟨Z372,Z3963,Z372,Z372⟩,(R u32 Z1200 32),Z2205,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u27 Z531 27),Z4048,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u32 Z1511 32),Z2372,Z3337⟩,⟨Z755,(R u52 (R u36 Z1824 36) 52),(R u52 Z2553 52),Z3603⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1066 85),Z2052,(R u63 Z2824 63)⟩,⟨⟨(R u1 Z417 1),Z3983,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 (R u27 Z1248 27) 57),(R (R Z2275 u76 76) u100 100),Z3166⟩,⟨⟨Z645,Z4097,Z645,Z645⟩,(R Z1548 u96 96),Z2391,Z3439⟩,⟨Z812,(R u101 Z1891 101),(R Z2620 u59 59),Z3663⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,(R u85 Z1106 85),(R u121 Z2102 121),Z2889⟩,⟨⟨Z469,Z4007,Z469,Z469⟩,(R u92 Z1326 92),Z2330,(R Z3207 u122 122)⟩,⟨⟨Z690,Z4127,Z690,Z690⟩,(R u101 (R u65 Z1703 65) 101),(R Z2432 u127 127),Z3500⟩,⟨Z904,(R u101 Z1932 101),(R u52 Z2654 52),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z956 27),Z1983,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z323 u5 5),Z3950,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1168 85),(R Z2166 u122 122),(R u121 Z2938 121)⟩,⟨⟨(R Z509 u76 76),Z4032,(R Z509 u76 76),(R Z509 u76 76)⟩,(R u85 Z1481 85),Z2356,Z3321⟩,⟨⟨Z721,Z4150,Z721,Z721⟩,(R u36 Z1775 36),Z2479,Z3569⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u92 Z1026 92),(R u36 Z2022 36),Z2795⟩,⟨⟨Z391,Z3970,Z391,Z391⟩,Z1215,Z2218,(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4084,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,(R u32 Z1515 32),Z2376,Z3378⟩,⟨Z764,(R u36 Z1831 36),Z2574,Z3616⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3873,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R Z1075 u69 69) 85),(R Z2059 u100 100),Z2839⟩,⟨⟨(R u65 Z440 65),Z3992,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1280 121),(R u37 Z2291 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z651,Z4114,Z651,Z651⟩,(R (R (R Z1604 u91 91) u96 96) u127 127),(R u63 Z2399 63),Z3447⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1896 101),(R Z2641 u116 116),Z3670⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3904,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1111 85),Z2117,Z2900⟩,⟨⟨(R u12 Z473 12),Z4011,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u27 Z1355 27),Z2336,(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z700,Z4131,Z700,Z700⟩,(R u36 Z1726 36),(R (R Z2457 u16 16) u44 44),Z3510⟩,⟨Z920,(R u101 Z1936 101),(R u52 Z2658 52),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3787,(R u65 Z32 65),(R u65 Z32 65)⟩,Z972,(R u101 Z1995 101),Z2764⟩,⟨⟨Z333,Z3954,Z333,Z333⟩,Z1182,Z2170,(R u121 Z2942 121)⟩,⟨⟨(R u12 Z516 12),Z4040,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u85 Z1488 85),Z2362,Z3326⟩,⟨⟨(R (R Z745 u16 16) u31 31),Z4155,(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,Z1810,Z2485,Z3575⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1046 21),(R u36 Z2029 36),Z2802⟩,⟨⟨Z401,Z3974,Z401,Z401⟩,Z1224,Z2222,(R u57 Z3112 57)⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4088,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,Z1532,Z2381,Z3399⟩,⟨Z771,(R u37 Z1873 37),(R (R Z2591 u116 116) u122 122),Z3620⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1080 21),(R u57 Z2070 57),(R Z2858 u127 127)⟩,⟨⟨(R u65 Z449 65),Z3998,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2311 101),Z3187⟩,⟨⟨Z660,Z4118,Z660,Z660⟩,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2409,Z3458⟩,⟨(R u85 (R u65 Z862 65) 85),Z1905,(R Z2645 u116 116),Z3689⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z3910,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u21 Z1130 21),(R (R Z2140 u44 44) u58 58),(R Z2908 u116 116)⟩,⟨⟨Z478,Z4017,Z478,Z478⟩,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2342,Z3301⟩,⟨⟨Z705,Z4136,Z705,Z705⟩,Z1755,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3522⟩,⟨Z925,(R u101 Z1940 101),(R u52 (R u36 Z2663 36) 52),Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3755,(R u1 Z11 1),(R u1 Z11 1)⟩,Z932,(R u37 Z1960 37),(R u52 Z2669 52)⟩,⟨⟨(R Z271 u5 5),Z3940,(R Z271 u5 5),(R Z271 u5 5)⟩,(R Z1154 u31 31),Z2148,(R u57 Z2925 57)⟩,⟨⟨Z495,Z4025,Z495,Z495⟩,(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u96 96),Z2348,(R (R Z3313 u96 96) u127 127)⟩,⟨⟨Z712,Z4142,Z712,Z712⟩,(R Z1761 u100 100),Z2470,Z3546⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3816,(R u1 Z39 1),(R u1 Z39 1)⟩,Z992,(R u101 Z2000 101),Z2776⟩,⟨⟨(R Z352 u69 69),Z3959,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u32 Z1196 32),(R Z2196 u59 59),(R u121 Z3028 121)⟩,⟨⟨(R u12 Z521 12),Z4045,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u32 Z1501 32),Z2369,Z3334⟩,⟨⟨Z752,Z4162,Z752,Z752⟩,(R u36 Z1819 36),(R u121 Z2516 121),Z3593⟩⟩,⟨⟨⟨Z87,Z3859,Z87,Z87⟩,(R u85 Z1062 85),Z2046,(R u63 Z2814 63)⟩,⟨⟨Z406,Z3979,Z406,Z406⟩,(R u57 (R u27 Z1239 27) 57),(R (R Z2271 u76 76) u100 100),(R u121 Z3150 121)⟩,⟨⟨(R Z640 u5 5),Z4093,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1545,Z2387,Z3434⟩,⟨Z776,(R u37 (R Z1888 u5 5) 37),(R u52 Z2601 52),Z3658⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1103 85),(R u121 Z2093 121),(R Z2883 u64 64)⟩,⟨⟨(R u12 Z462 12),Z4003,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u92 Z1317 92),(R u101 Z2322 101),Z3204⟩,⟨⟨(R Z670 u69 69),Z4124,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u37 (R u1 Z1678 1) 37),Z2421,Z3488⟩,⟨Z894,(R u37 Z1911 37),(R u52 Z2651 52),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z945 27),(R u37 Z1970 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z288,Z3944,Z288,Z288⟩,(R u85 Z1159 85),Z2158,(R u121 Z2935 121)⟩,⟨⟨Z505,Z4029,Z505,Z505⟩,(R Z1470 u31 31),Z2353,Z3318⟩,⟨⟨Z718,Z4146,Z718,Z718⟩,(R u36 Z1771 36),Z2476,Z3563⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 Z1017 92),(R u36 Z2017 36),Z2792⟩,⟨⟨(R Z375 u16 16),Z3964,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u32 Z1202 32),Z2211,(R u92 Z3085 92)⟩,⟨⟨(R u27 Z532 27),Z4081,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u32 Z1512 32),Z2373,Z3339⟩,⟨Z759,(R u36 Z1825 36),(R u52 Z2554 52),Z3613⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1068 85),Z2053,(R u63 Z2826 63)⟩,⟨⟨(R u1 Z420 1),Z3984,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 (R u27 Z1251 27) 57),Z2276,Z3178⟩,⟨⟨Z647,Z4098,Z647,Z647⟩,(R Z1550 u96 96),(R u63 Z2392 63),Z3441⟩,⟨Z818,(R u101 Z1892 101),Z2633,Z3665⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3896,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1107 85),(R u121 Z2106 121),Z2893⟩,⟨⟨(R u12 Z470 12),Z4008,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u92 Z1328 92),Z2332,(R Z3209 u122 122)⟩,⟨⟨(R Z692 u16 16),Z4128,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u101 (R u65 Z1704 65) 101),Z2435,Z3501⟩,⟨Z905,(R u101 Z1933 101),(R u52 (R u36 Z2655 36) 52),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,Z959,(R u101 Z1985 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z326 u5 5),Z3951,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1170 85),(R Z2167 u122 122),(R u121 Z2939 121)⟩,⟨⟨Z512,Z4036,Z512,Z512⟩,(R u85 Z1482 85),Z2358,Z3322⟩,⟨⟨Z722,Z4151,Z722,Z722⟩,Z1791,Z2482,Z3570⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u92 Z1029 92),Z2025,Z2796⟩,⟨⟨Z392,Z3971,Z392,Z392⟩,Z1218,Z2219,Z3105⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4085,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,(R u32 Z1516 32),Z2377,Z3384⟩,⟨Z766,(R u52 (R u36 Z1834 36) 52),Z2586,Z3617⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3874,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1077 21),(R Z2060 u100 100),Z2842⟩,⟨⟨(R u65 Z443 65),Z3995,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1282 u91 91),(R u101 Z2304 101),(R Z3182 u64 64)⟩,⟨⟨Z654,Z4115,Z654,Z654⟩,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u63 Z2401 63),Z3449⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1898 101),(R Z2642 u116 116),Z3672⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z3907,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u85 Z1112 85),Z2126,Z2901⟩,⟨⟨(R u12 Z474 12),Z4012,(R u12 Z474 12),(R u12 Z474 12)⟩,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2339,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z701,Z4133,Z701,Z701⟩,(R u36 Z1727 36),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3517⟩,⟨Z922,(R u101 Z1937 101),(R u52 (R u36 Z2659 36) 52),Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3792,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z981,(R u101 Z1996 101),Z2767⟩,⟨⟨Z334,Z3955,Z334,Z334⟩,(R u32 Z1187 32),(R (R Z2191 u44 44) u59 59),(R u121 Z2943 121)⟩,⟨⟨(R u12 Z517 12),Z4041,(R u12 Z517 12),(R u12 Z517 12)⟩,(R u85 Z1490 85),Z2365,Z3327⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z4156,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,Z1811,Z2486,Z3578⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3840,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1050 21),(R u36 Z2030 36),Z2803⟩,⟨⟨Z402,Z3975,Z402,Z402⟩,Z1227,Z2250,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4089,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,Z1533,Z2382,Z3417⟩,⟨Z772,(R u37 Z1874 37),(R Z2592 u122 122),Z3651⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1081 21),(R u57 Z2074 57),Z2859⟩,⟨⟨(R u65 Z450 65),Z3999,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2313 101),Z3192⟩,⟨⟨(R Z665 u69 69),Z4119,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1659,Z2412,Z3460⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1906 37),Z2646,Z3697⟩⟩,⟨⟨⟨Z173,Z3911,Z173,Z173⟩,(R u21 Z1132 21),(R (R Z2141 u44 44) u58 58),Z2909⟩,⟨⟨Z479,Z4020,Z479,Z479⟩,(R u92 Z1435 92),Z2343,Z3302⟩,⟨⟨Z706,Z4137,Z706,Z706⟩,Z1756,Z2464,Z3524⟩,⟨Z927,(R u101 Z1941 101),(R u52 (R u36 Z2664 36) 52),Z3746⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
