import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s2753178 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1597475) (lf 155653) (lf 155653)) (lf 3288703013) (lf 8781650092566125265038) (lf 141303956299961)) (node (node (lf 112711552966797) (lf 876611) (lf 112711552966797) (lf 112711552966797)) (lf 1387141674136125476) (lf 9224371956933029675162) (lf 3227907)) (node (lf 963870385950048390) (lf 139100906021021) (lf 55531981545509) (lf 3547567)) (node (lf 125906229502117) (lf 15503777927) (lf 7315693613) (lf 3359091))) (node (node (node (lf 2483200005) (lf 16912449571) (lf 2483200005) (lf 2483200005)) (lf 8707709976289488437388) (lf 14430150867) (lf 17114816731)) (node (node (lf 936845489248256136) (lf 139652204838996) (lf 936845489248256136) (lf 936845489248256136)) (lf 34638307680295) (lf 16980353237) (lf 3522835)) (node (lf 121508719730837) (lf 140200551866551) (lf 61029942616135) (lf 3342667)) (node (lf 88859811084653856798556166) (lf 127557309071496) (lf 7449927727) (lf 3539325))) (node (node (node (lf 4764803079) (lf 139649252048936) (lf 4764803079) (lf 4764803079)) (lf 16040452239) (lf 120960574963908) (lf 1153060609606910172)) (node (node (lf 5704425491) (lf 16644882534) (lf 5704425491) (lf 5704425491)) (lf 9076653869361651826838) (lf 17114587355) (lf 3375401)) (node (lf 122056126677134) (lf 811075) (lf 8781695141208057757862) (lf 3539287)) (node (lf 1384489) (lf 6241787981) (lf 1657385143260479536) (lf 14228258900))) (node (node (node (lf 2751537159) (lf 117659958689846) (lf 2751537159) (lf 2751537159)) (lf 3959857203) (lf 1108007568553951382) (lf 141304358887615)) (node (lf 1237015) (lf 12819325107) (lf 17248805085) (lf 3424565)) (node (lf 55528357437477) (lf 125908377247941) (lf 136904835899561) (lf 3506533)) (node (lf 8560118005452542083208) (lf 5436465223) (lf 2056371) (lf 14228357204)))) (node (node (node (node (lf 1335429) (lf 14228414548) (lf 1335429) (lf 1335429)) (lf 7315365933) (lf 14027448465) (lf 140754200477880)) (node (node (lf 113809185431687) (lf 2031811) (lf 113809185431687) (lf 113809185431687)) (lf 101716973740197) (lf 1567303803656110156) (lf 3350935)) (node (lf 153933104447496) (lf 139100905906333) (lf 13134568226422340206628) (lf 3293509)) (node (lf 8412490009117514285188) (lf 8486466157489704943750) (lf 68726792429613) (lf 3506547))) (node (node (node (lf 10000343173) (lf 98967321215016) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 14430134419) (lf 2072701)) (node (node (lf 82814444134824463330082835) (lf 15772336214) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1396149973036613654) (lf 16980353181) (lf 3473689)) (node (lf 990895282651873428) (lf 17114325175) (lf 61029808136231) (lf 3342673)) (node (lf 96218610196615) (lf 745551) (lf 69826438291535) (lf 3441023))) (node (node (node (lf 9597689991) (lf 116560312827956) (lf 9597689991) (lf 9597689991)) (lf 401455) (lf 120960574849172) (lf 1153060608667254972)) (node (node (lf 5704687637) (lf 2031851) (lf 5704687637) (lf 5704687637)) (lf 136901614297257) (lf 1827031) (lf 3522857)) (node (lf 999903581216882830) (lf 1859779) (lf 1908841) (lf 3293533)) (node (lf 10920940892388331929636) (lf 7315628109) (lf 1007699) (lf 1179755))) (node (node (node (lf 9731907719) (lf 15772074038) (lf 9731907719) (lf 9731907719)) (lf 92484965266054652776169490) (lf 1794139) (lf 9445881521099733975230)) (node (lf 5838659591) (lf 16845856923) (lf 14899970256) (lf 3359031)) (node (lf 29140078338053) (lf 8412670172895966150788) (lf 1925227) (lf 3424615)) (node (lf 10994736881380318609442) (lf 7449731143) (lf 1126035161941164210) (lf 1278059)))) (node (node (node (node (lf 1597575) (lf 15302156388) (lf 1597575) (lf 1597575)) (lf 11879686285) (lf 14027432081) (lf 8523849851)) (node (node (lf 11745222791) (lf 17047249022) (lf 11745222791) (lf 11745222791)) (lf 101716973625493) (lf 1567320846287667276) (lf 3547567)) (node (lf 14698127515) (lf 4228341815) (lf 128108474179749) (lf 3227975)) (node (lf 30239724216359) (lf 15638077639) (lf 130307497500845) (lf 3187075))) (node (node (node (lf 11074117765) (lf 116559507521576) (lf 11074117765) (lf 11074117765)) (lf 11879702695) (lf 51132995510293) (lf 1711436586065690716)) (node (node (lf 14161191059) (lf 126459138850916) (lf 14161191059) (lf 14161191059)) (lf 105015777091735) (lf 139103053652125) (lf 3178789)) (node (lf 10403111055) (lf 516157) (lf 13208364209916567142438) (lf 3473749)) (node (lf 127004935774343) (lf 1679555) (lf 131407143362735) (lf 1278096))) (node (node (node (lf 10134610055) (lf 12080472116) (lf 10134610055) (lf 10134610055)) (lf 97318524493969) (lf 52232641372183) (lf 1720444884832075838)) (node (node (lf 117110136283283) (lf 17047576702) (lf 117110136283283) (lf 117110136283283)) (lf 136351858475176) (lf 140202699612375) (lf 3260715)) (node (lf 417827) (lf 11953868503918561476612) (lf 7047258153) (lf 3342687)) (node (lf 101716168335525) (lf 14832738501) (lf 679987) (lf 17046831230))) (node (node (node (lf 11342585993) (lf 14227767363) (lf 11342585993) (lf 11342585993)) (lf 12550856883) (lf 6241869851) (lf 141304359002361)) (node (lf 10256777044238822162438) (lf 8389107771) (lf 17181671632) (lf 3506487)) (node (lf 88255274378863047984037892) (lf 56630687883271) (lf 1007723) (lf 3309933)) (node (lf 1925293) (lf 14966989007) (lf 16712130743) (lf 17046929534)))) (node (node (node (node (lf 1089541) (lf 1335403) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 6107603027) (lf 8523833403)) (node (node (lf 114908697043081) (lf 14227955796) (lf 114908697043081) (lf 114908697043081)) (lf 828761849185206420) (lf 139103053766869) (lf 3227913)) (node (lf 103914386186389) (lf 8523341871) (lf 1044961022799544484) (lf 3195211)) (node (lf 56627600613383) (lf 114362498449544) (lf 1135037413930401964) (lf 3416479))) (node (node (node (lf 13221798021) (lf 11275165736) (lf 13221798021) (lf 13221798021)) (lf 12819226791) (lf 12544200348022960848916) (lf 1711436585126035516)) (node (node (lf 14161240211) (lf 138553766936676) (lf 14161240211) (lf 14161240211)) (lf 7010591510958326464662) (lf 69825364418639) (lf 3326245)) (node (lf 12819030159) (lf 1597507) (lf 127008828350631) (lf 3408215)) (node (lf 127005875298439) (lf 1794243) (lf 1076488969238724782) (lf 12080775220))) (node (node (node (lf 13355901063) (lf 139650057355316) (lf 13355901063) (lf 13355901063)) (lf 97318457376912) (lf 1540282755446259734) (lf 141304358985967)) (node (lf 117110136283269) (lf 4094124083) (lf 14967038159) (lf 3522863)) (node (lf 1466531) (lf 13758931077) (lf 16712016103) (lf 3375461)) (node (lf 101716168319113) (lf 14832738445) (lf 2023635) (lf 12080873524))) (node (node (node (lf 95118293082253) (lf 15301640259) (lf 95118293082253) (lf 95118293082253)) (lf 1482805) (lf 16846135515) (lf 141304291885304)) (node (lf 12282159239) (lf 68723570810925) (lf 15504023779) (lf 3375425)) (node (lf 99517145063557) (lf 15503843527) (lf 2056427) (lf 3441009)) (node (lf 1532067) (lf 16040714439) (lf 16577781975) (lf 12080930868))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1335363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094042157) (lf 1712209) (lf 141303956185273)) (node (node (lf 918828891648401540) (lf 1925187) (lf 918828891648401540) (lf 918828891648401540)) (lf 1387141674136125460) (lf 1810525) (lf 3252619)) (node (lf 188437) (lf 103915996946589) (lf 57731139018789) (lf 3178821)) (node (lf 125905692565637) (lf 127008023109831) (lf 8389501005) (lf 3391859))) (node (node (node (lf 4630683653) (lf 16912769148) (lf 4630683653) (lf 4630683653)) (lf 1433647) (lf 14698586323) (lf 17114816699)) (node (node (lf 936845489248239752) (lf 125358687682646) (lf 936845489248239752) (lf 936845489248239752)) (lf 1396149973036711974) (lf 14832803997) (lf 3211543)) (node (lf 121508719730829) (lf 17114325179) (lf 61029942616103) (lf 3178833)) (node (lf 88859811120682653817520134) (lf 647245) (lf 8523735119) (lf 3359103))) (node (node (node (lf 2617434119) (lf 100067638165556) (lf 2617434119) (lf 2617434119)) (lf 8781505959783715618958) (lf 120960574963860) (lf 1153060609606910140)) (node (node (lf 46732801122323) (lf 138553901154406) (lf 46732801122323) (lf 46732801122323)) (lf 9076653868811560468630) (lf 1827035) (lf 3408169)) (node (lf 122058542629014) (lf 1614019) (lf 9076843046387410583718) (lf 3178845)) (node (lf 26940786663461) (lf 7315529805) (lf 1657385142991847472) (lf 14362476630))) (node (node (node (lf 2751537157) (lf 125356540198966) (lf 2751537157) (lf 2751537157)) (lf 3557187603) (lf 1108003719927611542) (lf 140204578824383)) (node (lf 3691175955) (lf 12819325083) (lf 17248805073) (lf 3473717)) (node (lf 29139809902597) (lf 117111747289221) (lf 15638241449) (lf 3539301)) (node (lf 8560118009301034123400) (lf 6376005711) (lf 1859795) (lf 14362574934)))) (node (node (node (node (lf 1597573) (lf 14362001443) (lf 1597573) (lf 1597573)) (lf 90673421238059478307602444) (lf 14027448465) (lf 136905708339384)) (node (node (lf 11745239183) (lf 16912449603) (lf 11745239183) (lf 11745239183)) (lf 101716973740181) (lf 1567320846287716436) (lf 3416479)) (node (lf 155037179789339) (lf 851282596235411612) (lf 13134550210374361710628) (lf 3342661)) (node (lf 8412526037914533249156) (lf 14027382981) (lf 110016824868412175078228012) (lf 3539315))) (node (node (node (lf 11074084997) (lf 100066832859176) (lf 11074084997) (lf 11074084997)) (lf 7449468967) (lf 14698569875) (lf 68727732019293)) (node (node (lf 10134659219) (lf 16644751446) (lf 10134659219) (lf 10134659219)) (lf 11437260579116744491030) (lf 139103053717709) (lf 3490073)) (node (lf 990895282651873420) (lf 17114325167) (lf 13208364209916567371846) (lf 3375445)) (node (lf 127005338443943) (lf 745539) (lf 69826438291503) (lf 3473791))) (node (node (node (lf 10134560903) (lf 117659824472116) (lf 10134560903) (lf 10134560903)) (lf 3288703017) (lf 1761367) (lf 2089087)) (node (node (lf 46732801122309) (lf 16912449643) (lf 46732801122309) (lf 46732801122309)) (lf 136901614280873) (lf 17114587343) (lf 3162411)) (node (lf 1335331) (lf 1613893) (lf 7047274597) (lf 3342685)) (node (lf 10920940888539839889416) (lf 14027432133) (lf 1007667) (lf 1925264))) (node (node (node (lf 11342520455) (lf 16644489270) (lf 11342520455) (lf 11342520455)) (lf 12282405043) (lf 6376104027) (lf 9445881521099197104318)) (node (lf 5838921751) (lf 9224227824150620029082) (lf 17181688028) (lf 3408183)) (node (lf 55528894341157) (lf 1630279) (lf 893035) (lf 3457383)) (node (lf 1433773) (lf 5302181903) (lf 17114800375) (lf 1925276)))) (node (node (node (node (lf 1335443) (lf 15435874339) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 1712273) (lf 8389615707)) (node (node (lf 13892706439) (lf 117661971955796) (lf 13892706439) (lf 13892706439)) (lf 103915996881045) (lf 14832853205) (lf 3383707)) (node (lf 120407060603027) (lf 8523341883) (lf 130307497435301) (lf 3293511)) (node (lf 56628003282983) (lf 15637995657) (lf 139104127393965) (lf 3219847))) (node (node (node (lf 13221601413) (lf 117659019165736) (lf 13221601413) (lf 13221601413)) (lf 12819243183) (lf 1531274456545771588) (lf 1711436586065690684)) (node (node (lf 10403111059) (lf 15301697636) (lf 10403111059) (lf 10403111059)) (lf 101717107859607) (lf 9298154428528259072156) (lf 3195173)) (node (lf 12819062927) (lf 516145) (lf 13208364209366475784230) (lf 3490133)) (node (lf 100617059360903) (lf 1794253) (lf 140203773255855) (lf 1179683))) (node (node (node (lf 11208351879) (lf 15772057652) (lf 11208351879) (lf 11208351879)) (lf 97318390276241) (lf 1540282755446358086) (lf 1720444884831944766)) (node (node (lf 99516339626117) (lf 16913465468) (lf 99516339626117) (lf 99516339626117)) (lf 136351858458792) (lf 14967070935) (lf 3309867)) (node (lf 811043) (lf 11953940561512599404548) (lf 136904835916005) (lf 3514795)) (node (lf 101716705222823) (lf 15906480325) (lf 1666398938913718322) (lf 1277987))) (node (node (node (lf 756683911430455428) (lf 14228676692) (lf 756683911430455428) (lf 756683911430455428)) (lf 12282388627) (lf 6376087635) (lf 17249067261)) (node (lf 12282159251) (lf 4094074925) (lf 1859683) (lf 3522871)) (node (lf 88255274414894044026257412) (lf 12027664488512300269574) (lf 1941739) (lf 3285391)) (node (lf 1433763) (lf 16040730831) (lf 17114783975) (lf 11274616867)))) (node (node (node (node (lf 1409359877) (lf 1925283) (lf 1409359877) (lf 1409359877)) (lf 12684992653) (lf 5704933395) (lf 17114833147)) (node (node (lf 792713258540826760) (lf 15772319828) (lf 792713258540826760) (lf 792713258540826760)) (lf 846776247694688404) (lf 121510733455517) (lf 3326217)) (node (lf 121506572230797) (lf 69823216705591) (lf 1062975421309026468) (lf 3244363)) (node (lf 56628540203047) (lf 1044949476048404616) (lf 1957999) (lf 3441021))) (node (node (node (lf 7231862348606289805445) (lf 15771959336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11745419407) (lf 1531274456545656852) (lf 141304224768237)) (node (node (lf 7748434236364146507923) (lf 139653278580836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9076653869361651925158) (lf 1576312102422495310) (lf 3211559)) (node (lf 14966841495) (lf 565315) (lf 135805726941383) (lf 3424599)) (node (lf 6715398561535624495238) (lf 1053962173398220994) (lf 1144045712696787118) (lf 12214992950))) (node (node (node (lf 13356032135) (lf 12214362166) (lf 13356032135) (lf 13356032135)) (lf 97318323159184) (lf 12617996332616565440534) (lf 141304358985951)) (node (lf 810733704834072708) (lf 12819341499) (lf 17114587351) (lf 3309875)) (node (lf 1859747) (lf 15369674949) (lf 136904835915945) (lf 3391845)) (node (lf 6789194545579406164104) (lf 15906480269) (lf 2023603) (lf 12215091254))) (node (node (node (lf 112710479126669) (lf 15302418532) (lf 112710479126669) (lf 112710479126669)) (lf 33538661834789) (lf 14832853147) (lf 3162371)) (node (lf 14429642887) (lf 11658900734477227950124) (lf 8634112179769926238370) (lf 3408193)) (node (lf 125906229469349) (lf 13893165191) (lf 1941613) (lf 3457393)) (node (lf 1925307) (lf 13893165199) (lf 16577781943) (lf 12214255651))))) (node (node (node (node (node (lf 1106053) (lf 1597603) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 184723389923404) (lf 140754200477928)) (node (node (lf 918828892453707908) (lf 1597547) (lf 918828892453707908) (lf 918828892453707908)) (lf 1387137825643986964) (lf 68725718605909) (lf 3293443)) (node (lf 188425) (lf 139100905971885) (lf 59930162274341) (lf 3227973)) (node (lf 125906229436549) (lf 118211393151111) (lf 8389500973) (lf 3424627))) (node (node (node (lf 4630814725) (lf 17046683683) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 14295916691) (lf 16846119099)) (node (node (lf 1204243) (lf 126458199326806) (lf 1204243) (lf 1204243)) (lf 1396149973036711958) (lf 16980353229) (lf 3375385)) (node (lf 846763051944411276) (lf 12819292335) (lf 57731273252903) (lf 3211601)) (node (lf 88859811120685952352403462) (lf 745549) (lf 8523735087) (lf 3383707))) (node (node (node (lf 4764917767) (lf 12080144436) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 117112082825364) (lf 1153060609606779068)) (node (node (lf 3556941829) (lf 139653412798566) (lf 3556941829) (lf 3556941829)) (lf 101717107974313) (lf 14967038159) (lf 3424553)) (node (lf 122058542629006) (lf 1630403) (lf 9076870068535266164902) (lf 3195229)) (node (lf 22542605918217) (lf 6241755205) (lf 1657384043480219696) (lf 15302000740))) (node (node (node (lf 1188972292462395396) (lf 126456051843126) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 3959873587) (lf 1108007568553853078) (lf 9445881521099734106334)) (node (lf 5838659603) (lf 16845889723) (lf 17248788689) (lf 3506485)) (node (lf 55528894308389) (lf 125907840311429) (lf 16712016041) (lf 3359079)) (node (lf 8560118009301034107016) (lf 7449747535) (lf 1859763) (lf 15302099044)))) (node (node (node (node (lf 1204359) (lf 14362632278) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 1712333) (lf 140754200363192)) (node (node (lf 13892722831) (lf 16913031292) (lf 13892722831) (lf 13892722831)) (lf 103916265447589) (lf 1567320846287716428) (lf 3449251)) (node (lf 10537361555) (lf 1135011022429847708) (lf 13134568226422339960868) (lf 3162439)) (node (lf 8412526040113556504708) (lf 15637995717) (lf 139104127590605) (lf 3252619))) (node (node (node (lf 13221568645) (lf 11274838056) (lf 13221568645) (lf 13221568645)) (lf 7449600047) (lf 8043744303020015894674) (lf 68727731888189)) (node (node (lf 10403094675) (lf 138552827412566) (lf 10403094675) (lf 10403094675)) (lf 101717107957927) (lf 121510330736797) (lf 3522841)) (node (lf 8117414155484147122316) (lf 1144019321196298414) (lf 13208364209916567371814) (lf 3391829)) (node (lf 100616656707719) (lf 12175328519692063703106) (lf 140203773452495) (lf 3506559))) (node (node (node (lf 11208302727) (lf 125356405981236) (lf 11208302727) (lf 11208302727)) (lf 401453) (lf 52232641470535) (lf 69827243532351)) (node (node (lf 99516339626131) (lf 16913358972) (lf 99516339626131) (lf 99516339626131)) (lf 101717040857256) (lf 1827023) (lf 3195179)) (node (lf 303139) (lf 55531042086981) (lf 57731273498665) (lf 3211615)) (node (lf 10920940892388331929608) (lf 14832771277) (lf 811091) (lf 2031760))) (node (node (node (lf 9731907717) (lf 138550679928886) (lf 9731907717) (lf 9731907717)) (lf 12550840499) (lf 6241869907) (lf 9445881518900173848766)) (node (lf 47832446984211) (lf 1548349) (lf 140752388325584) (lf 3424567)) (node (lf 55528894275589) (lf 56630687948871) (lf 909419) (lf 3506535)) (node (lf 1417379) (lf 7449862223) (lf 16712130791) (lf 2031772)))) (node (node (node (node (lf 1597587) (lf 15436374118) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 1728595) (lf 8389615675)) (node (node (lf 13892968591) (lf 125358553464916) (lf 13892968591) (lf 13892968591)) (lf 846777897163571364) (lf 16980353243) (lf 3178761)) (node (lf 981886983818403986) (lf 4228309039) (lf 1062977070778040516) (lf 3342663)) (node (lf 30239321546759) (lf 15638077637) (lf 1135037413930598572) (lf 3375485))) (node (node (node (lf 11074183301) (lf 125355600674856) (lf 11074183301) (lf 11074183301)) (lf 11879702671) (lf 1531274456545771540) (lf 1711436586065559612)) (node (node (lf 12013723795) (lf 15772450916) (lf 12013723795) (lf 12013723795)) (lf 105015642742935) (lf 1826911) (lf 3227941)) (node (lf 14966546575) (lf 499761) (lf 131407277777095) (lf 3539285)) (node (lf 127005875364007) (lf 1695939) (lf 1144045712696983758) (lf 1335440))) (node (node (node (lf 13355835527) (lf 16644472884) (lf 13355835527) (lf 13355835527)) (lf 97318457409704) (lf 1540282755446358038) (lf 1720444884026638398)) (node (node (lf 117108525670533) (lf 17047683198) (lf 117108525670533) (lf 117108525670533)) (lf 1531963) (lf 17114587355) (lf 3326251)) (node (lf 1351843) (lf 14295867589) (lf 15638257893) (lf 3309923)) (node (lf 101716168335497) (lf 13758931085) (lf 2056439) (lf 1335452))) (node (node (node (lf 147339658502148) (lf 14362001475) (lf 147339658502148) (lf 147339658502148)) (lf 12550824083) (lf 8255168603) (lf 17249067257)) (node (lf 14429642899) (lf 8389107765) (lf 6913040483) (lf 3277117)) (node (lf 99517413531813) (lf 12027736546106338197510) (lf 1958123) (lf 3375473)) (node (lf 1532079) (lf 14027448463) (lf 17114783959) (lf 11275624488)))) (node (node (node (node (lf 2483101701) (lf 2031651) (lf 2483101701) (lf 2483101701)) (lf 15906349229) (lf 6107619411) (lf 16980599003)) (node (node (lf 936828446616682632) (lf 16644735060) (lf 936828446616682632) (lf 936828446616682632)) (lf 846777897163456660) (lf 139103053766813) (lf 3178765)) (node (lf 103914386137229) (lf 69823216672815) (lf 1062977070777794724) (lf 3260747)) (node (lf 56628540137479) (lf 127556637982856) (lf 8523735143) (lf 3473789))) (node (node (node (lf 1105927) (lf 16644374568) (lf 1105927) (lf 1105927)) (lf 16040452263) (lf 121510330785989) (lf 141304224653533)) (node (node (lf 1220629) (lf 15435915366) (lf 1220629) (lf 1220629)) (lf 9076653869361651925142) (lf 1576329145188302926) (lf 3227943)) (node (lf 14966841487) (lf 581699) (lf 9076870068535266394310) (lf 3473751)) (node (lf 8486285992611741450374) (lf 1679437) (lf 7449976881) (lf 1179715))) (node (node (node (lf 7305658333200028598407) (lf 13087719478) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1466419) (lf 1108007568553951430) (lf 141304358985919)) (node (lf 954848892909928580) (lf 12685107355) (lf 17114587343) (lf 3375413)) (node (lf 1351717) (lf 14295801989) (lf 15638257833) (lf 3424613)) (node (lf 8560118009301034123428) (lf 8707854109071898083468) (lf 2056419) (lf 1278019))) (node (node (node (lf 112711552868493) (lf 15435874371) (lf 112711552868493) (lf 112711552868493)) (lf 29140480991253) (lf 16846151899) (lf 3187075)) (node (lf 14429905047) (lf 103916399665309) (lf 1876069) (lf 3440961)) (node (lf 125905424130181) (lf 15503909063) (lf 8389501029) (lf 3482023)) (node (lf 1053944579064430754) (lf 16040845519) (lf 16577650871) (lf 12215148598))))) (node (node (node (node (node (lf 1204357) (lf 14227767331) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 1712335) (lf 1153058410315186360)) (node (node (lf 9731956871) (lf 2031683) (lf 9731956871) (lf 9731956871)) (lf 1387141674136010772) (lf 68725718556749) (lf 3326211)) (node (lf 172041) (lf 139100905971869) (lf 13134568226422340206660) (lf 3260741)) (node (lf 6641602578041397330052) (lf 127008023044231) (lf 68726792429645) (lf 3473779))) (node (node (node (lf 9463472261) (lf 17046986878) (lf 9463472261) (lf 9463472261)) (lf 4228259887) (lf 14698602707) (lf 9372081034554964132026)) (node (node (lf 1543675923) (lf 14362173526) (lf 1543675923) (lf 1543675923)) (lf 1396146124410372118) (lf 14832738461) (lf 3408153)) (node (lf 990878240020267148) (lf 140200551833775) (lf 61029808365639) (lf 3293521)) (node (lf 100617059377319) (lf 647235) (lf 7449731119) (lf 3408255))) (node (node (node (lf 4765048839) (lf 13087703092) (lf 4765048839) (lf 4765048839)) (lf 3288719401) (lf 990909030104334484) (lf 1139548160517701820)) (node (node (lf 5704425477) (lf 2031723) (lf 5704425477) (lf 5704425477)) (lf 136901614297269) (lf 17114587351) (lf 3457321)) (node (lf 122058542596238) (lf 1728707) (lf 9076870067985174806694) (lf 3277149)) (node (lf 10920688686960707141640) (lf 7315497029) (lf 1007715) (lf 15436218470))) (node (node (node (lf 92918464454791) (lf 12214689846) (lf 92918464454791) (lf 92918464454791)) (lf 3691405331) (lf 9076798001593970114710) (lf 9445881521099734106302)) (node (lf 3691175943) (lf 12550824091) (lf 140752388325584) (lf 3522869)) (node (lf 55528088969221) (lf 125908377182341) (lf 1117020816129425576) (lf 3408231)) (node (lf 483375) (lf 6375989319) (lf 1728691) (lf 15436316774)))) (node (node (node (node (lf 1335431) (lf 15301640227) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 14027432081) (lf 2056315)) (node (node (lf 113811198713999) (lf 17046683715) (lf 113811198713999) (lf 113811198713999)) (lf 103916265447573) (lf 12839492372788973043788) (lf 3514795)) (node (lf 12550643867) (lf 1564735) (lf 130307766132933) (lf 3211591)) (node (lf 1368103) (lf 13356277897) (lf 139104127590573) (lf 3449251))) (node (node (node (lf 10000375941) (lf 13087604776) (lf 10000375941) (lf 10000375941)) (lf 91277957943850287122137102) (lf 1744981) (lf 68726792364093)) (node (node (lf 12013707411) (lf 139652339056726) (lf 12013707411) (lf 12013707411)) (lf 105015777091751) (lf 139103053717661) (lf 3195163)) (node (lf 990895282651824268) (lf 4228358193) (lf 13208337187768711561254) (lf 3424597)) (node (lf 127005875314855) (lf 1695949) (lf 140203773452463) (lf 3539327))) (node (node (node (lf 13355786375) (lf 126455917625396) (lf 13355786375) (lf 13355786375)) (lf 401449) (lf 47834326425623) (lf 1720444884832075870)) (node (node (lf 117108525670547) (lf 17046683755) (lf 117108525670547) (lf 117108525670547)) (lf 136351858475188) (lf 2089183) (lf 3244331)) (node (lf 319523) (lf 55531042021381) (lf 7047274537) (lf 3318163)) (node (lf 10920940892388331913224) (lf 15906513101) (lf 811059) (lf 16912613500))) (node (node (node (lf 11342520453) (lf 139650191573046) (lf 11342520453) (lf 11342520453)) (lf 12148170899) (lf 8255152219) (lf 9408965512754617893054)) (node (lf 47832446984199) (lf 4094124085) (lf 17181688016) (lf 3473719)) (node (lf 88253503491431971867082756) (lf 47834057990151) (lf 876643) (lf 3539303)) (node (lf 1532077) (lf 14027448519) (lf 16712130775) (lf 16912711804)))) (node (node (node (node (lf 873787397950718084) (lf 1925155) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185293) (lf 5839167571) (lf 8523833435)) (node (node (lf 927837190414786694) (lf 126458065109076) (lf 927837190414786694) (lf 927837190414786694)) (lf 846777897163571348) (lf 14832853149) (lf 3211529)) (node (lf 86322065875085) (lf 8523341879) (lf 1062977070778040484) (lf 3162443)) (node (lf 56628540153895) (lf 127557309087940) (lf 1067481769849749676) (lf 3391869))) (node (node (node (lf 13221666949) (lf 126455112319016) (lf 13221666949) (lf 13221666949)) (lf 16040468655) (lf 1531270608053633044) (lf 14020088513050138345532)) (node (node (lf 14161207443) (lf 16644866148) (lf 14161207443) (lf 14161207443)) (lf 135802505322663) (lf 69825364451415) (lf 3309861)) (node (lf 14966841499) (lf 175926021685296) (lf 128108608413863) (lf 3359063)) (node (lf 127005338427527) (lf 1794255) (lf 1144045712696983726) (lf 11275468840))) (node (node (node (lf 11208417415) (lf 138550545711156) (lf 11208417415) (lf 11208417415)) (lf 97318457409680) (lf 1540278906820018198) (lf 14093884496544365527102)) (node (node (lf 117110136348821) (lf 139654889193596) (lf 117110136348821) (lf 117110136348821)) (lf 4228358203) (lf 140202699579599) (lf 3522861)) (node (lf 1368227) (lf 15369609413) (lf 128108608659625) (lf 3342691)) (node (lf 101716705222821) (lf 15906611405) (lf 2023651) (lf 11275567144))) (node (node (node (lf 86321394720901) (lf 14362894422) (lf 86321394720901) (lf 86321394720901)) (lf 6863008549520194945170) (lf 14967087323) (lf 17249050873)) (node (lf 118209782145171) (lf 8389107757) (lf 106993846205060452603936802) (lf 3350935)) (node (lf 125905692598437) (lf 14430101703) (lf 1925347) (lf 3408241)) (node (lf 1925295) (lf 14966972615) (lf 17114783927) (lf 12080021539)))) (node (node (node (node (lf 4630585349) (lf 2031779) (lf 4630585349) (lf 4630585349)) (lf 15906218125) (lf 5839151123) (lf 16980598971)) (node (node (lf 936845489248256140) (lf 138552693194836) (lf 936845489248256140) (lf 936845489248256140)) (lf 1499191) (lf 14832804045) (lf 3391763)) (node (lf 121506572181645) (lf 12819325111) (lf 1892455) (lf 3293515)) (node (lf 88858040197222780681601030) (lf 127557309087880) (lf 7449927759) (lf 3506557))) (node (node (node (lf 2617319431) (lf 138549740404776) (lf 2617319431) (lf 2617319431)) (lf 16040583343) (lf 117112149942421) (lf 141304224522429)) (node (node (lf 3556941843) (lf 15772467302) (lf 3556941843) (lf 3556941843)) (lf 9076626847213796245654) (lf 14967070935) (lf 3309863)) (node (lf 104463940632718) (lf 680003) (lf 9076870068535266394278) (lf 3490135)) (node (lf 8486322024707295297670) (lf 5436448837) (lf 1657385143260479568) (lf 1597584))) (node (node (node (lf 1122313) (lf 116560447045686) (lf 1122313) (lf 1122313)) (lf 3691421747) (lf 999917328870719638) (lf 141304358953199)) (node (lf 954862087049461892) (lf 16845873339) (lf 14967087313) (lf 3391797)) (node (lf 29140078370853) (lf 15369543813) (lf 16712016101) (lf 3457381)) (node (lf 8560081976655523119240) (lf 1695823) (lf 2056403) (lf 1597596))) (node (node (node (lf 112710479093893) (lf 15436636262) (lf 112710479093893) (lf 112710479093893)) (lf 33538661720085) (lf 14698569883) (lf 3195139)) (node (lf 118209782145159) (lf 139100906021045) (lf 59930162520101) (lf 3522881)) (node (lf 99517413499013) (lf 14430036103) (lf 7315693645) (lf 3539313)) (node (lf 1417261) (lf 16040714383) (lf 141303956300009) (lf 548899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbb432384af0fd9 0xae42ed82c091b3 0x5fc181829c8573 0x9ac15e42c181a6) (w 0x34c0bc829c91b7 0x237e308865291bb 0x492470c41708a9 0x10ca471c215042e)) (q (w 0x194a472c6310b92 0x16420048e78b92 0x8cc11b84cd028e 0x23ae3cc875a91d3) (w 0xf5404148ed8eee 0x23c6064828291df 0x135c22e48f384be 0x1e9439b48f58bea))) (q (q (w 0x23e63d286e891ef 0xa3cbc7990f2d 0x25a47dc06100c6 0x179429f48fd8482) (w 0x167432848ff8bb6 0x17642ef86649203 0x241647b86a49207 0x194c483c5cb0549)) (q (w 0x1a3434787a90de2 0xeea484c73b0e7e 0x1152485c4cd0986 0x33c00b490d8ba2) (w 0x243e2208443006e 0x1904488c5df0885 0x245630d86409227 0x1e8a48bc5f508c1)))) (q (q (q (w 0x246e3ca89198f4a 0x117e22f85d908c9 0x1112232c4c506ee 0x247e06c891d86ba) (w 0x18c4490c7970eed 0x19c448a49238b7e 0x245642a885710b2 0x14aa492c2cb0c15)) (q (w 0x1594306492789ea 0x1cdc3d2872a9253 0x24b63cc86fa9257 0x1912497c7930e31) (w 0x1e042e949318c36 0x19d430647818d26 0x24d633886049267 0x1cf249bc78f0dc1))) (q (q (w 0x1b7249cc76b0efa 0xca415c493b91f2 0x17dc19482bc927b 0x25063cc872c927f) (w 0x1b7a4a1c37d0a85 0x1b7c142492d925a 0xdf423149458d16 0x25263c7872e928f)) (q (w 0x193a4a5c4c908c1 0xd54220494d8b92 0x254630d8642929f 0x5d40bd88b503f9) (w 0xdfc22f495382aa 0x255e18b865292ab 0x139a4acc2cb1251 0x1e9437c495b8942))))) (q (q (q (q (w 0x24c6339893092bb 0x1e52357c7930d5d 0x176c14b495f8f4a 0x258e1aa844892c3) (w 0xa8a4b2c3db0c8d 0x97c14249678dd2 0x17ac2f788ae92d3 0x25b63d2877492d7)) (q (w 0x17c4305496f8eca 0x1c7a4b9c56512e3 0x7a41d686d30e9e 0x25de2f7860892eb) (w 0xa5a4bcc5f10c11 0x34400b497b84de 0x25fe2b2860a92fb 0x1b560f486890da9))) (q (q (w 0x7824c0c4210885 0x173c285498380b6 0x261e1838644930b 0xeea4c4c4af0885) (w 0xe7a4c5c49b095a 0x7f24c6c39d0796 0x1e6436f498f841a 0x207c44480169323)) (q (w 0x264e20b84369113 0x265639987530dc9 0x266621b8997850a 0x1df4398499b84be) (w 0x142c21b899d8ebe 0x26861838296933f 0x7f24d1c1a70571 0x25743d143218642)))) (q (q (q (w 0x26963a9873292bb 0x181a4d3c995086d 0x19224d4c5eb0ce2 0x132422f49ab8af6) (w 0x26be3d28764935b 0x179c15f49b18eb2 0x187424049b38bb2 0x26de2e88436936b)) (q (w 0x1822369c6d303d1 0x133c27749b98bd6 0x1e8e4b687a29377 0x6c40f1496d8ca2) (w 0x12a44c349bd8aba 0x11dc1e883ba937f 0x270627784f107ee 0x270e21581130901))) (q (q (w 0x271634987650a55 0xafa473c8e708a9 0x9ac4d049c78bfa 0x24de49b879a9343) (w 0x262c48749c98506 0x262e3c7879a921f 0x25f24e5c9370c69 0x15f431c497d81b2)) (q (w 0xe84015829a939b 0x112425583cd061a 0x10941dd801706aa 0x17a24e7c5e70846) (w 0xeec13789d188f2 0x110c1ae8355002e 0x273e4be89cf088a 0x12b41aa80d50891)))))) (q (q (q (q (q (w 0x108c21283bb002e 0x12b44b149d3921e 0x189a4eac4230776 0x7dc0fa847d0cb6) (w 0x276647c879493af 0x1b0a4edc3170545 0x72436fc6df0f32 0x59412785510502)) (q (w 0x277e1e9859893bb 0x17a24f0c35b0a31 0x1a443d049e38c4a 0x243c06b89d493cb) (w 0x6ec0f581f5139e 0x182c0ab82cb058e 0x1cee3c7873a921f 0x18ca4e7c4530f52))) (q (q (w 0x19924eac6f313ca 0x1e3c37649e58c36 0x1e3434046ed8f52 0x27a600186cf13cf) (w 0x145428c82190b31 0xc1618281fc93d7 0xc12362c78f0d89 0x279c38d430585fe)) (q (w 0x27aa4f3c3ad0006 0x1e3438d49ed86ce 0x27c62e3850893df 0x259a4f9c26b0531) (w 0x127424046938d26 0x173c15149678222 0x27de12f82a293eb 0x7f24fcc07b0139)))) (q (q (q (w 0x142a180c3010612 0xb8c19649fb82ca 0x1a1a4fec1470282 0x9bc05d46878d12) (w 0x146410989de8d13 0xb2c0bd851703ca 0x10cc2e6850693bf 0x1a2e345872d0eb6)) (q (w 0xa5c18f821503f9 0x1cb613588db0532 0x1cfa3adc2710bd1 0x280637889ff8ea6) (w 0x7224bdc0cd12f5 0x28162a88a0382ca 0x2682503c27103f9 0xc5c4fb49a181a6))) (q (q (w 0x282e17a88f29413 0x6ea506c57d10c5 0x7f2507c23103a6 0x93c0e646238c46) (w 0x284e50082a69423 0xbd450ac5850c65 0x28662de8632942f 0x1182356c6910d59)) (q (w 0x15f43184a1b89a6 0x287e4a4879a943b 0x15ec1a586310876 0x10d2510c5170a32) (w 0x1e6c39986350b92 0x1b84372868d0d1e 0x1a0c34080028d1f 0x1a3439784348d07))))) (q (q (q (q (w 0x18d4141879b0ba2 0x1b8617a868d8d1e 0x1b82397c10f0285 0xf1c31846e18192) (w 0x6d450382bc8e67 0x2f421d4a2382ae 0x289e1358294944b 0x1bca364c6910d91)) (q (w 0x6ac0fe46f38d22 0x25a606489689453 0x7a2348c6910dcd 0x60451349e993d2) (w 0x27ce16389f29457 0x1a3e2e5868f0505 0x1b8637082f50192 0x10d2516c6cf03d1))) (q (q (w 0x18c2517c631143e 0x1cac3ca84350b92 0x172c2e88a2e9463 0x28d62e385069467) (w 0x7f238dc71b0759 0x1dea51bc30305fa 0x178414d477b8efa 0x135408884809473)) (q (w 0x93c5024a3b8c42 0x28f647586c2940b 0xa5a51fc035052d 0x3241424a41842a) (w 0x291606487d89487 0x289a110c0790441 0x43c1754a47858e 0x292e16388da9493)))) (q (q (q (w 0x194a526c58f0a2d 0x25043534a4f8b96 0x19f433d800294a3 0x19f647b86dc8cf7) (w 0x1aa4529c77d0d8d 0x2416482845694ab 0x188a52bca1308ad 0x54452146238af2)) (q (w 0x10ac2f44a59829a 0x297608883ba94b7 0x283a52fc61b0ccd 0xc3c1544a0f82ae) (w 0x298e2e5864e94c3 0x243a532c25f054d 0x16c2f6834506f2 0xa9a487c5390a6e))) (q (q (w 0x1462533c4570ba2 0x1cdc5334a6986ce 0xe400b47378dd2 0x11242f384250536) (w 0x18ca4bec97d0886 0x4340944a6b85ea 0x29be03c809e94db 0x17a2538c3670891)) (q (w 0x2ea539c42504e6 0x29de0678a75821a 0x1b0253cc42504e6 0x29f63748a7b8f4a) (w 0x50253fc1110251 0x10842304a81815a 0xba417385e89507 0xeb4497874c85cf))))))) (q (q (q (q (q (q (w 0x25e11d8096925f 0xaac500ca0108ad 0x18cc3be879c8557 0x277450285cb0d8e) (w 0x2872363c57d05ea 0x1e8c2e04a858f3e 0x16941238a878c9e 0x2a263088956848f)) (q (w 0x1812545c4cf0cc9 0x18ca546c5ed0a6e 0x17b430249c99392 0x50c1fd8a5c951f) (w 0x29761a2890b028e 0x61a548c4c909d1 0x145428c802b0b22 0x2a4e20683570742))) (q (q (w 0x11f454ac47909d1 0xd7c00b842b0bd2 0x2a4c4f583bb0716 0xde430582cd055a) (w 0x63c42086c71176 0x16c1a285ed02ae 0x9e446885390a6e 0x2a4e546867711ae)) (q (w 0x23cc45089d30fe1 0xa9c37487a50dba 0xdf41bc88af01d6 0x16c1a28157031e) (w 0x19dc46b82f511a2 0x6bc437825f151a 0xf4c28b46e99526 0x3ac52b49d38a32)))) (q (q (q (w 0xdac1be88af082e 0x2a5e1a584489527 0x1ba442c88d1121d 0x2a663d28736921f) (w 0x18cc457879501d6 0x228454985cb06fa 0x21bc1b5818f121e 0x19dc46b857d058e)) (q (w 0x14dc2f6860b151a 0x1b0254dc6e910b2 0x22bc0e680eb1532 0x2a4c133837d11f6) (w 0x2a4e447882506d6 0x2a4c45084a312f9 0x1fc4367878d0d02 0xbb417882f703d2))) (q (q (w 0xd140c785511536 0x19dc46b8825119e 0xb1c0dd822310de 0x2104127805b02ae) (w 0x14dc2f6860b0596 0x25f654686e910b2 0x282549c4a30fe1 0x1f4428a8413071e)) (q (w 0x1e943ca86330af6 0x105c52b87370b96 0xdac1be88af01d6 0x31c0b94a9991ae) (w 0x1a9436081c70212 0x1cdc13387a511f6 0x22bc075841714ae 0x1e34358868106fa))))) (q (q (q (q (w 0x7a436586cf0f22 0x228454c82f105ee 0x93c4be88bb121e 0x6ec42082230476) (w 0xb1c50782cb10de 0xdac0ab818f0c16 0x2094467853900b6 0x2a3433b88d7111e)) (q (w 0x17b429b86e910b2 0x14de50f843282e7 0xe8229cc6c90391 0x19d40b946818056) (w 0x173c2844173951a 0x1d74374c2850d9f 0x1e6c380878f0dce 0x25b42e046e78f42))) (q (q (w 0x14ac2e386568e6f 0x1e9604a81448caf 0x193a47dc08b0141 0x1e8c2e1490f8b3a) (w 0x1ea24bec64f12db 0x13e42a14a8d8f1e 0x4ba54cc5ed0aa6 0x16bc0fe4a9b80f2)) (q (w 0x262e4c5875c953b 0x291a54fc4c508b9 0x117251fc26b147e 0x118a550c427097e) (w 0x17f407b8aa38852 0x23844958434954b 0x2a9e26786689257 0x14b4319895f0ec9)))) (q (q (q (w 0x182a4afc4f50afa 0x24e422b4aa98abe 0x62414a4aab8a62 0xafa556c1ef04da) (w 0x16ea557c05900b6 0x16ac4ba4ab187f2 0x173429745ab8b52 0x17044b7852a9567)) (q (w 0x2ad627c853e92df 0x1de255bc5590c15 0x1de63b485c10f1e 0x26cc15e82390379) (w 0x1de42964ab98bce 0x18442ce895e8ef3 0x16742be877892bf 0x23b42e04abb89ea))) (q (q (w 0x1d4c3b6852e957b 0x14aa39fc73f0b9e 0x1cfc1554abf8b8e 0x103427842ab88ae) (w 0x18da560c4a50e7f 0xd342c38439143e 0x1d763c7875c8c6f 0x1da24cec99d0a0d)) (q (w 0x18444be4a8d951a 0x211c429890a92fb 0x1dae3be876a9217 0x13c2561c4c909dd) (w 0x125c2754ac5894e 0x29ec3b24ac7897e 0x29ee2be86328ecb 0x1d7a564c59b0cc9)))))) (q (q (q (q (q (w 0x154c305475f8efa 0xdac2a1477d8bda 0x6d415d4acb831e 0x2ace5598456959b) (w 0x2b3e2bd834b07b9 0x2b46014802b0539 0x6ea569c10f0251 0xad611c82b500ae)) (q (w 0x229256ac59d112d 0x263a56bc897082e 0x13c2a1498f8466 0x2b6e25a814695b3) (w 0x2b7631889210b89 0x13c256fc5e50529 0x1a1c0014ae1879e 0x2b8e3088adc8d0f))) (q (q (w 0x16fa572c4c708bd 0x104c0504ae78eee 0x2bae045814695d3 0xc82576c0870141) (w 0x7d41864321864e 0x2bc60c2829895df 0x199c579c23d0575 0x2bd62fb861b064e)) (q (w 0x9ac46d8239057d 0x2be627a852c95ef 0xe7a57dc5fb11b5 0x290414c4afd8702) (w 0x245e26389169483 0x2bfe0c7830f0571 0x1bfa580c59d0b81 0x8ec0a346ff8e02)))) (q (q (q (w 0x4ba581c3250572 0x83412a4b058062 0x1cb657b872c960f 0x1002584c6110c69) (w 0x2bd41824b0b811a 0x14c04d4af584d6 0x15c15d4b0d809a 0x2c465468654961f)) (q (w 0x110a3b4c78f0ed1 0x105c4954b138942 0x2c5628786409257 0xe6258bc6110ca1) (w 0x1c1258cc45706d6 0x1c161a983ad13de 0x188c0fe83230cd1 0x19ac2ea866c93df))) (q (q (w 0xc410b81888cd7 0x23f61ff88fc8cdb 0x25a477c03311dd 0x55c15a409780a6) (w 0x19b60aa866c856b 0x189a13bc15904ed 0x15d42da46278af2 0xe261a283888b6b)) (q (w 0x16da2dcc5750b71 0xd2427d45b78aea 0x10b61a3842c89f7 0x6ea1b4c34306d1) (w 0x55c0df41bb82ae 0x6f60ab81bc837f 0x165a2ddc5750b75 0x15cc2cc45978ae6))))) (q (q (q (q (w 0x16562b985948b33 0x61a0c4c1550311 0x5540c5418782aa 0x6360aa818c8317) (w 0x1812525c5f11495 0x17bc3054b1b8bde 0x263e0aa898e963b 0x162a558c5751561)) (q (w 0x53c0d1458b8ad6 0x67e0a7819e8347 0x6820d2c14f0349 0x54413441a1829e) (w 0xd4e19d835284d3 0xdd21b9c33d06e5 0x5340b74375867a 0xd4619d835082df))) (q (q (w 0x5c227bc56f09ed 0x1ac4de4171829a 0x28fe1638a3e937b 0x25ca58fc5ed156d) (w 0xd0c4e04b218592 0x288e2fd8a229383 0x2aea556c1f91559 0x152c4af4abb8a96)) (q (w 0x2ae62ec8ab892bf 0x16aa31bc4870c6d 0x8d447445ab8ada 0x1a16342800291d3) (w 0x2a2001c67f0005 0x1a84054467f8d3e 0x1a7e36581e88153 0x7a2350c6cd03d1)))) (q (q (q (w 0x1b5c10541e98da2 0x8be36c822e8417 0xeb2134c6db04d1 0x1c641d646cb8e2e) (w 0x1b4638e83ac8d9b 0xeb236bc71f0759 0x1d5c27b43ad8e42 0x13de3aa84f68db3)) (q (w 0x174a36dc7830ba5 0x1e2c2e947178f0a 0x1c763c485d28e33 0x19fa2e9c7870ba5) (w 0x1e6436d467f8f32 0x1c5e3c787168db7 0x2a2355c7530d55 0x1c0410540a98e02))) (q (q (w 0x8be380822e8417 0x1a7a380c7910e19 0x1e44365469f8f22 0x1ace3c986b28d97) (w 0xa386c7930e89 0x1e4c35040038f26 0x1b363c986cc8d43 0x1ad234cc78d0d31)) (q (w 0x1e3435e46b58f1a 0x1c463c687108d7b 0x7a2383c7730e0d 0x1dcc36841e98ee6) (w 0x1c263a787088da3 0x1c9a389c74f0e25 0x1d3c3a4471f8e9e 0x1a163a786848e43)))))))) (q (q (q (q (q (q (q (w 0x1ae236bc74f0dad 0x1bdc34d46b98dee 0xed61da80168d37 0x5a1a3c347002d) (w 0x200400b43438686 0x1c9e44280168def 0x5a19cc339002d 0xd2400b4345868a)) (q (w 0xec61d880168693 0x5a1dcc3b9002d 0x21ec00b4745905e 0x1d3e43980168e93) (w 0x5a3a9c88d002d 0x21dc00b47559122 0x1dce42e80168eaf 0x5a3c1c87f002d))) (q (q (w 0x1efc00b4785908e 0x5e3ef80168f0f 0xeea00ac0150775 0x2c1dd4789900a) (w 0x4600883ba8017 0x13ea1ddc81b0f11 0x52c37b44fb82b6 0x1c9e40c87268def)) (q (w 0xd2219cc8030671 0x54c36c434982b6 0x13de0a984f68db3 0x1d223a2c7f50e89) (w 0x20243a747499022 0x1d4e41187528e9f 0x1d5a3aac8270ea9 0x1ff43b94757901a)))) (q (q (q (w 0x1e0e40a87828ee7 0x1e1a3c2c7f90f09 0x1f5400b47878f6a 0x1e2651182b8802f) (w 0x1ba23c5c56113bd 0x261414046e982ca 0xd741a3478d82ca 0x12842218449084a)) (q (w 0x98c13089e88f1f 0x290401581888f23 0x23ac3c647938532 0x54444478d9322) (w 0x1e66464800b0022 0xa023dac8eb0a11 0x1e6c348875d0d9e 0x15442be86330f42))) (q (q (w 0x17ec2a146cf82ca 0xa923efc1af0f7f 0x20163d788018de6 0x20562cb821d0c89) (w 0x112440dc3d30bbe 0x20be25089130886 0x26f40f0820d0319 0xa62423c1b10aba)) (q (w 0x21ce0bd885d84de 0xa6243bc59d109d 0x21fe135887b82f2 0x1902442c2f50fb1) (w 0x24244704815902a 0x22460d7853e911b 0x2616371875f0a11 0x154436782810b8e))))) (q (q (q (q (w 0x172c4dec57d02ca 0x97415246cf8d9e 0x288e01a829493bf 0x4ba556caad04da) (w 0x2c9614e8b238cda 0x1e5c28485c70c61 0x10644f34b2791d6 0x8642cb44198836)) (q (w 0x25044db82828837 0x1a3c34649b79322 0x64c0cc89e88d1b 0x2ca630d86688d1f) (w 0xa5a595c18f0391 0x1a0a556c26d155a 0x65c2964b2d81c6 0x118a597c4f50b3a))) (q (q (w 0x65c57c4b318bbe 0x2cd61368a489667 0x72259bc26513d1 0x259a59cc14f029a) (w 0x259e30e84d3084e 0x2cee21480f50175 0x2cf6066810d04de 0x2f408189df0535)) (q (w 0x1b5c3b8858a967f 0x1dc613382a48b17 0x154445b40e381c6 0x2d0e2fa8b289683) (w 0xa924d5c4831355 0x7a437a4b458ba2 0x8340c441e985f6 0x1bd60cb852e85f7)))) (q (q (q (w 0x35c2214b4789ea 0x19125a5c4af1693 0xddc47a4b4d87ae 0x2d46255894e969f) (w 0x13d45a9c59d0a55 0x2d5e28285c496ab 0xa9a5acc5cb0545 0x443aa4b5b832a)) (q (w 0x28a5aec8d10016 0x2bb25afc07700da 0x10240514aed80d2 0x2d8603b806d0016) (w 0x2d8e04380790135 0x5340a98509101d 0x39e0738b2c96cb 0x141a4aac0fb12a9))) (q (q (w 0xd0443c888b0afa 0x18cc4654b2d8676 0x29ea5b3c56b0ae2 0x227c44a8b698c22) (w 0x2db608282a896d7 0x18d25b7c5710c61 0x2bb44444b718c2a 0x8a43284aed96be)) (q (w 0xcec2194b73844e 0x9ac1684b75867e 0x1c8a5bbc29d0536 0xdf422e4b798d96) (w 0x1a1c3854b7b8bf2 0x2df619d802306a2 0x14225bfc3291651 0x15ac5b74b818ade)))))) (q (q (q (q (q (w 0x161c1a6868a96df 0x2dc61788b709707 0x2be25c2c0450a5d 0xd42114c229044a) (w 0xd40c4470b8e16 0x10e0218b84970f 0x141a1a8c3bf06a1 0xf242864b8589ea)) (q (w 0x17843224b89878a 0x15b43274b8b8536 0x173c2834b8d8ae2 0x2e461e48506971f) (w 0x2e025c9c37d0a79 0x13fc3c04b818ad6 0x28d4319462b8c56 0x2e5601c8342946b))) (q (q (w 0x2c00a80110e91 0x59c03181ce972f 0x2e6e21089469733 0x2dda52aca55039d) (w 0xc3c3294b9d9646 0x2e560aa8b94973f 0x19425d0c0fd0585 0x541a24ba38c32)) (q (w 0x2e9e388871a974b 0x5400580110ead 0x187c3234ba99152 0x2eb65888b329757) (w 0x18c45d7c98b0a0d 0x2dea5d8c587077e 0xb7c5564b7b8842 0x289c51f8188955b)))) (q (q (q (w 0x177429f4bb3858e 0x2ede379876e976b 0x1a4c3604bb98546 0x234400a8b5c8d27) (w 0x2eee07e893e96bb 0xa525dec67112a1 0xa625dfc15902aa 0x36400b4bc18bc2)) (q (w 0x23ac2834bc381ae 0xddc1bf8ba4978b 0xa6c3368124974b 0x2f2647c82a4978f) (w 0x3441a24bcb8df2 0x2f3e210891e979b 0x2f4620783590741 0xe7a5e9c377153d))) (q (q (w 0xda41ce4bd580d2 0x3445e14bd7931a 0xd1424d83ba9787 0x8f40dd4bd9802e) (w 0x2f425edc5430a7a 0x15dc27d4bd180da 0xe7c016839689f7 0x2f7e1b4839697bb)) (q (w 0x18e25f0c0d10889 0x288c14b4be385da 0xe345f083449447 0xe365e7842106fe) (w 0x27945e7c23f0b71 0x2d345de4be59686 0x2f9e5db82a8969b 0x142457c81c30b81))))) (q (q (q (q (w 0x3fc22f4be98ef6 0x10a41a34beb86fe 0x277e37989de97db 0x2eca5f7c6110c9d) (w 0x2b325f8c2c715ea 0x8645234acd864a 0x186c57a8bf10c86 0xe7a57ac2c70ce2)) (q (w 0x17642214bf186d6 0x2fd630580d717e7 0x11725fbc3f30b75 0x21c21c6c421071a) (w 0x1ad40b74b7596ea 0x2fee023837297f3 0x17243b089a50865 0xefc2c38bb10a0e))) (q (q (w 0x161c1a688e497fb 0x1422472c7971282 0x66c1514bf997f2 0x6741534bff862a) (w 0xf941f0852a9803 0x30160ae82989807 0x9e0508027013d 0x1172603c1a70575)) (q (w 0x31c21d4c0989a2 0x5cc29f443b869e 0x192c606c53d1817 0x2c1a24c0f8bd6) (w 0x111424f84930156 0x622608c0590882 0x101c2774c1386b6 0x1e9a60bc4cd182b)))) (q (q (q (w 0x18445434c198db6 0x19dc3044a878b3a 0x26e633a89b89837 0xbc1ec811f0109) (w 0xbe04e80a10422 0x1cda1ecc3f70711 0x112239bc57d0c22 0x143c40a4c1d8942)) (q (w 0x1cf43bd85be983f 0x27fc3d686509843 0x2b660268ad89847 0xbd42be8baf0c71) (w 0x30960278744975f 0x14d61fc85350b71 0x622613c59d0ca9 0x304a288c0390a22))) (q (q (w 0x1c0c1a94c1386ba 0x17b430347038cf6 0x30ae47b88e09853 0x30b62a984f90a29) (w 0x1122579c23f15e5 0x6e454c4c139826 0x17c45878a4a985f 0x2a342964b0f84d6)) (q (w 0x30ce02b81bc9863 0x14aa61ac5a30c9d 0x14ba61bc4591272 0xdf41cb49399272) (w 0x1e8e3d185be9873 0x110261dc59d121e 0x5745934c3d8842 0x31061ad8440987f))))))) (q (q (q (q (q (q (w 0x1942621c2310379 0x267421b4c45951a 0x28ae1818a2a988f 0x26b2624c0d315e1) (w 0x17c41358aaf01fe 0x13d42a58508935b 0x38c0cd8b36955f 0x10d259bc2a9054a)) (q (w 0xa8a239c46b08e6 0x115a625c14f02a2 0x13e42f44c4d81d6 0x314612f8282989f) (w 0x1f72629c317111d 0xbd43674c558222 0x110401b844298af 0xa5c1378b9498b3))) (q (q (w 0x19d46294c5b853a 0x157c40a4c5389d6 0xcdc50c865098bb 0x1bec3d387951433) (w 0x97c17a86db0f02 0xc5c3088341067e 0xcfc19e8c4c98bf 0x318e4ca828298c3)) (q (w 0x1122632c241028d 0x13a2633c0d506ba 0xde429e4c698826 0x51a635c5f30b5a) (w 0x17e45c94c6d812a 0x54005833898df 0x31ce1ad844498e3 0x61a63ac4f917b5)))) (q (q (q (w 0x4343ee4c778432 0x251e2fc894698f3 0x1bd61a0833d0de9 0x19aa636c4cd18d9) (w 0xdf41ce4c7b899e 0x31fe257864698fb 0x2f7a640c8f71899 0x35419c4bdf97ba)) (q (w 0x186c4df4c83815a 0x321e4008740990b 0xb7408a8c830f1d 0x128462c85df0c8a) (w 0x320e19c88030cee 0x1bd4644c55910f9 0xd0419d89fa9917 0x14e629c8762991b))) (q (q (w 0x17ac30d832b154d 0xf3c0054c8f8cee 0x23ca648c4f1099a 0xcec19f80c9134e) (w 0xb7408a8307108a 0x324427542dd85da 0x19dc44184a90c92 0x320c43887dd05ba)) (q (w 0xce44438c5510b6 0x269e33b89be85bb 0x315614286910ec5 0x1182641c37708c5) (w 0x12a43ee4c918bde 0x1e0436e82829927 0x325e2ac8a8e992b 0xb7264cc9b70e71))))) (q (q (q (q (w 0xf4422242dd98f2 0x9140ef4c798886 0x324264dc18f02ba 0xb8c3344c9d89ae) (w 0x317c42242e985d2 0x328633a8604993f 0x32964478ca38bd6 0x14aa653c55f0c09)) (q (w 0xcf42ce8901151a 0xc5c3284ca98682 0x14ac3b587ab1957 0xcf458f887d0b3a) (w 0x32b644586110682 0x13a2657c553151d 0x18c42018cb18906 0x1d7c3bb879d0b8a))) (q (q (w 0x21e42be8b2d11d6 0x120c5104cb39116 0x29a459f812f10e2 0xce40c280d300ee) (w 0xbb43ee87bd021a 0x184437f86f3066e 0x112c0804a21862e 0x4343a681470976)) (q (w 0xbdc17887dd0d42 0x22043ff83a7066e 0xe9e16e888b0756 0xaa4075837d10e9) (w 0x8e41d386f911f2 0x14fc0c781bb0476 0x255c328859b0b4a 0x13e45ed8a210f5e)))) (q (q (q (w 0x93c64b86031966 0x21f416585ed105a 0xc5c62f8ca9108a 0xb744458611195a) (w 0x116a1d3c85b110e 0x132443a83ab81d6 0xcf454487a90e76 0x12d43ffc88b067e)) (q (w 0xb7442d83a71103 0x2cfe6308874874f 0x2882656c60b0bde 0x154443e887909f2) (w 0xeaa510c24f0a9e 0x21d21d5c33f067a 0x97c38e4cb58992 0x32de3088341067e))) (q (q (w 0x15241658a211059 0x27fc65b88450e82 0x21f418b89009443 0x1844510860b0bda) (w 0x28864ff87ad0a92 0x2cfa65bc49f0891 0x17b427c8bdb06fa 0x153c2a8887d10f2)) (q (w 0x28842a482cb105a 0x216c16e888b074e 0x28842a48cad110e 0x221c16e888b074e) (w 0x222c42d8c9f10b6 0x221c65283a785ba 0x21f42a98b2c9443 0xc3c333859b0a56)))))) (q (q (q (q (q (w 0x1b6c3b582a50c1e 0x1ce439e86f311d6 0xd0419f833d0e82 0x1bd259fc5490bd6) (w 0x20b437acb2d1362 0x3ac59f8c4c9363 0x2b2259fc33f067a 0x26bc3c0852b0c1e)) (q (w 0x2b261a0833f067a 0x2cb42b082cd1371 0x15242f58ac90eb2 0x97c59f8875098e) (w 0x327e42d8675108a 0x21c43ee84a31301 0x21f2652c0bd0192 0x32b62a98c9f993e))) (q (q (w 0x3156646816518a9 0x3154416855b193d 0x21d46528cad10f2 0x97c5108549167e) (w 0x19d416e885b108a 0x288644383a7111e 0x20b42ac86f510f9 0x13f433a89770596)) (q (w 0x32043ac46f58a92 0x13f419f833d165a 0x181437a88750a92 0x181237ac6750bd6) (w 0x329c43c49778bd6 0x17ac33a8a210dea 0x221c16e83a7111e 0x16423042dd90b6)))) (q (q (q (w 0x15944d843a788ba 0x157c64485490deb 0x28861e985969363 0x2cfe2f78421074d) (w 0x32a2564cac9111d 0x13244aa4c558a9e 0x4264fc2dd1903 0x118c22f83f1084e)) (q (w 0x15c2f7839f131a 0x1ef2652c543009a 0x13bc25380110816 0x34441811509d6) (w 0xba62f6867505d2 0x19d4174847b09d5 0x16fa174c4cf05ba 0x32ca23dc50711da))) (q (q (w 0x184443c85511102 0xe7a440c24f1116 0x14f40db88ed97ee 0x220427c8a9915b2) (w 0xe0458f82cb105a 0x6de44785ed0ab2 0x19dc4458c5f108a 0x12d42754cad911e)) (q (w 0xba46568c969973 0xa92174c2dd10b6 0x32ee12f8cad862e 0xcec19f80c9086d) (w 0x32fe3af8b2c997b 0x30742ec850f0c09 0x2f3c334450f9226 0x33062f58bcf8cca))))) (q (q (q (q (w 0x21e430585d70f15 0x15242a5806b0596 0x211462a8ca9105a 0x222c3088c5f062e) (w 0x220c33a8677111e 0x330e37989da8f17 0x14cc2e58cc58ede 0xd0419e859d18aa)) (q (w 0x20b4663c317032e 0x3182665c9591993 0xa94630c6f113fe 0x211412f831701d6) (w 0xba443e878b1996 0x216c16e8c9f10ea 0x186c60b8cc0993f 0x157c37a4ccb899e))) (q (q (w 0x17ac66586050a92 0xb743c58c9f111e 0xb76174887d10b6 0x2d42174c0bd0505) (w 0x23a405046f58842 0x2b8657086488f17 0x13a216ec2dd110d 0x133c2764c9f881a)) (q (w 0x33361ad84489997 0x31c2667c4250885 0x1662638c8830022 0x10946394cd1843e) (w 0x335627c851899a7 0x10da66bc4cd09d1 0x130c6384c6398c6 0x190266dc4cd19b3)))) (q (q (q (w 0xf3c66ec4410bbe 0x317c4454cdf8796 0x338633a8677111e 0x97c1d580eb190d) (w 0x133c4478317196a 0x2dd2671c4b510b6 0x25042788483093e 0x12d465a83ab0e72)) (q (w 0x19dc3ff888e8757 0xeae25a83ab0cea 0x28523ffc07b0255 0x129c2744a1585ee) (w 0x221c1d587dd16eb 0x322c42d43ab90b6 0x322e2a489af110e 0x97c6718b551591))) (q (q (w 0x1584422887d10f2 0x322c41682cb0ab6 0x221c42d833d0c12 0x21f2564c549135e) (w 0x17ac2f6888f16a6 0xd0419e85491592 0x32ea564c9af110e 0xb2c4228b5381d6)) (q (w 0x16742998197105a 0x17b4447887510fa 0xd0419e85eb0bde 0x2b2430686050a67) (w 0x221c42d88f9135e 0x322e54788869593 0x1b6c37987670a65 0xd0419f86110e32))))))))) (q (q (q (q (q (q (q (q (w 0x31842994cb584be 0x17bc43a885b0c1a 0x32b2299c8870c0a 0x14cc3b786f301d6) (w 0x17bc43a885b04be 0x3322299c8870c0a 0x14cc630c8450596 0x322c43e88870c1a)) (q (w 0x17ac447453390b6 0x14ce44386050a66 0x2cb2645c9bb111d 0x158467184e71926) (w 0x15244438ac90eb2 0x216c6458cc90a66 0x322c42d888718c2 0x331c494882c9593))) (q (q (w 0x221c42d8c8b1592 0x14ce44385331912 0xa54564c21d0b31 0x182c2eb85db0a2e) (w 0x20b443c82cb02f6 0x32a462a85490a96 0x31d2596c88b0c22 0x20b444081b706f2)) (q (w 0x21f42f6860b0596 0x33844228317165a 0x19dc33a888f10b6 0x315644383ab0a66) (w 0x156c416824f1965 0x17a2630c5490aa6 0xce4137842b152a 0x315463881b706be)))) (q (q (q (w 0x220444184f913d6 0x318430582cb105a 0x17b4445861119b6 0x211418b8b2d10fa) (w 0xeac33a888f19c2 0x221c299867710b6 0x6dc1c58bda8757 0x331c440887d13d6)) (q (w 0x182c33a888f059a 0x216c44189b10c0a 0x18a40e083ab110e 0x14ce2038c70836f) (w 0x120427289b10c09 0xb740db85dd0bc6 0x221c1d585330c52 0x331c43e41b790b6))) (q (q (w 0x216c2f585ed111e 0x14ca0dbc1b7110e 0x187462e4881892a 0xeac30288810a66) (w 0x221c0db888b0cee 0xb7424085329363 0x26c42ea85d91102 0x6de1d581b71116)) (q (w 0x6dc440c3f119b1 0x125440a41b78756 0x33044478c5f1116 0x32fc2e949b1876e) (w 0x15844d8860f0c3a 0x97c30285490ab6 0xd0419f82cb108a 0x20b442d88870986))))) (q (q (q (q (w 0x174e4438609036e 0x21f44d8c55b0c15 0x314c4228b2d0596 0x19dc2728ce1111e) (w 0x216c26185d30cea 0x6dc41683ab110e 0x222a299c3ab0a66 0x31c465a8481092a)) (q (w 0x25642038929108a 0x20b41d582dd10b6 0x223c2ec85d5036e 0x6de44385330bd6) (w 0x33846298b2d1089 0x216c0db867709ca 0x21f42f5888f0756 0x220444385330bda))) (q (q (w 0x6de1d5840d0756 0x18e216ec24f0b85 0xbd414043ab85ea 0x174e13c82cc8a67) (w 0xdf42f78ca517b5 0x7641ce485b8ab2 0x2a5627c885a9103 0x1ce2528ca510211)) (q (w 0x63c0ee4b2d978a 0x314e1ad8396978b 0x14f262ac15d0a39 0xd6c61e4c5d8702) (w 0x286e2138a1a98c3 0x1452638c42708c1 0x178c63ac51918ee 0x32260d781e098ef)))) (q (q (q (w 0xb0a645c24f066d 0x17f41614c938652 0x32a62508440994b 0x692659c1af057d) (w 0x85c0c34cb58d7a 0x324e2fb8c92997f 0xa9a663c06d0731 0x543a74cc9921a)) (q (w 0x336644d80110016 0x2fb259ac3231669 0x17e422f8461070e 0x129c03d812697db) (w 0x338611b85ba99b7 0xeb2671c5fb0575 0x2e6a672c3c908d6 0x17ec3ad4b9b8bf2))) (q (q (w 0xc6c18e89748eb7 0x33a601c818699cf 0x14ac297822b033d 0x33b6164892899d7) (w 0x2c2a677c4f90fbd 0xc045d54b0b8812 0x32c3434bab83fa 0x2ac5404cf18186)) (q (w 0x45617181149503 0xb8e203840d0021 0x23e4075890d0549 0xb6c0fe4cf391ee) (w 0x33d63228641043a 0x9de057828b04ed 0x10d415286f30e69 0xa0a145c41701d6)))))) (q (q (q (q (q (w 0x109c60447918f22 0x155c6774c098bea 0x253e24f894e99df 0x2d6c0b84cf78bc6) (w 0x28b434286b501de 0xffc2dc46b58da6 0x29f459c4b5b8482 0x2094127855113b6)) (q (w 0x29f60a8814f0cea 0x1fea67cc5510a11 0xb2c3f982c714fa 0x202c26d866a94fb) (w 0x209418780eb0b36 0x276c62582a715f2 0x2ce436088f9135e 0x15242ac8813049e))) (q (q (w 0x19ae4078151029e 0x14ce0a681510a65 0x194a625c95f1049 0x2ce267dc7170f52) (w 0xdac22c4cfd849e 0x340605586f699ff 0x340e16385f11835 0x1bda682c59d1025)) (q (w 0x2ac3e980f901a6 0x53c33a8c4a9a0f 0x312c554880e9897 0xbb468188210be2) (w 0x312e163826b052e 0x312c684cb1f1025 0xb1c2f88609058e 0x28dc3e94c4b9a0e)))) (q (q (q (w 0x17c46258af7102e 0x2c32683c14b058e 0x7f44c786f7042e 0x1f4c3d9831f019a) (w 0xa5415f88170296 0x9ac6838297147e 0x292c16385f115ee 0x28f45b2414b9896)) (q (w 0x203c127857d1672 0x15242ad85530fe6 0x2d944c58630947b 0x14b2625c80f0afa) (w 0x15f45b24d078b3a 0x36443d4b65901e 0x52e0a5881c90f7 0xae2566c5fb1599))) (q (q (w 0x2ad2685c1a7064a 0x18444124ab5836a 0x25364a684549a1b 0x341e0a9814f1a0d) (w 0x179c14c4d0f8a92 0x4400a86f69a23 0x19dc40e4d138016 0x17b42a788129a2b)) (q (w 0x183416587f30c0a 0x345e40e8d150a92 0x209430d89a70fa5 0x72c36088f913b6) (w 0x345c0a68151029e 0x345430682cb0fe6 0x345e40e814b0ff6 0x104c1cf89c10741))))) (q (q (q (q (w 0x205c68b805f0f66 0x157c33549c19a2a 0x1fec4e0881d1a2a 0x3ac153466b8296) (w 0x19ac2b287f29a2b 0x2932335c81d1382 0x294c67e49c18302 0x34660e082d09a2f)) (q (w 0x2e4a68dc42118e5 0x16746184b9389f2 0x34760a9814f1202 0x203a588cb110a59) (w 0x28f43028a7d152a 0x19ac410814b102e 0x347268fc2cb0bde 0x209430883170a9e))) (q (q (w 0x20840a587fb0cea 0x347616587f30cd6 0x384412836b15c9 0x26bc15389db0a5e) (w 0x54c0a8814f11f2 0x34843608cfc9a43 0x204c68e86050a92 0x17bc0a587fb1a3e)) (q (w 0x194268fc2cb0fe6 0x276c690c3170dda 0x1fec0a8814f0c22 0x348e33588210296) (w 0x119e33785df08cd 0x3412692cd1f1371 0x2094691860b147a 0x17bc33588211a4a)))) (q (q (q (w 0x13646894d059a3e 0x243a68fc81709a6 0x53c68a4d25896a 0x52c3fd8d2782a2) (w 0x2092694cd051016 0x28f44098d0f1372 0x19442ce8d08947b 0x24cc4128611062e)) (q (w 0x1bcc3b587af147a 0x52c3fd8d290dde 0x2ba251ec66b1042 0x1ecc0dd8a0f0116) (w 0x14fc29e805f00b6 0x348c127859b038e 0x203c409882509f2 0x29f468e86750c02))) (q (q (w 0x294c16587f3029a 0x202c07582a70dde 0x52c3fd8a3d1a0a 0x204a3d9c151029e) (w 0xc5c30285ed1202 0x1ebc33588210c22 0x202c07582a70de6 0x53c0a587fb1a0a)) (q (w 0x2092335c7b302a2 0x19ae3d9866b12ee 0x294c335854919f9 0x1fcc07582a70dde) (w 0x5440a78a3d0596 0x3414405814b0ff6 0x19ae3da86c28297 0x14ca0a5c14b1039))))))) (q (q (q (q (q (q (w 0x1ece0a587f71322 0x1ed60a585330fed 0x205c256849b1a25 0x6c41c0854292ef) (w 0x33f42a48ca0947b 0xd6c4ee880e94fb 0x1fdc0a8814f0882 0x1e0424184150296)) (q (w 0x29f441286111612 0xbd4361815302a2 0x14cc34887a10dba 0x52c3fb87b3103a) (w 0xb242f887f3100e 0x34543fd4a7d903a 0x1bac0a8814f14fa 0xf3c1d04a7d8f66))) (q (q (w 0x34161e7851499fb 0x17b44128d071025 0x29f43054d078bd6 0x1ecc3b3881d1a0e) (w 0x203c36387f29a0f 0x53c683855f0aca 0x1b1e40e814b0fee 0x1bac69389710ff5)) (q (w 0x152440e8a7d0f66 0x1e5453d46c78d8e 0x19d441286110f02 0x182a53ec15302a2) (w 0x349a683c5f10592 0x1fdc0a689691276 0x3426363893b8296 0x3282687c6dd0f69)))) (q (q (q (w 0x18444128ca18abe 0x54c0a88d0f0f02 0x1fec2f886c7082e 0x18b44de4d0f9a12) (w 0x1b943c089a5086a 0x54c0a88a590dba 0x203c0a587f70192 0x1fdc17a8a7c82a7)) (q (w 0x1594164860d0296 0x343c40781530fe6 0x34243fd86c7082e 0x87c2cb4153903a) (w 0x17c4302462d87b6 0x207449d87fb0d8f 0x1b0c4c88a58937b 0x26f42a4824f1672))) (q (q (w 0x24ec3fd8ced0fe6 0x24ee40e814b0fee 0x26f60a58a590fed 0x54c52cc6771041) (w 0x282249dc81d1276 0x2f414386dd11f2 0x110c3fd882505da 0x17642f885eb0c8a)) (q (w 0x19dc25086050baa 0x52c3fb814d029e 0x54c410893b100e 0x34262ef844694fb) (w 0x1b0a687c0bd152d 0x157c53e4945928a 0x281405e89449a27 0x5340a8814f105e))))) (q (q (q (q (w 0x19dc0a587f7101e 0x201c0a988211a26 0x159453e41539276 0x24ec0a987f29277) (w 0x24ee26784ea82a7 0x13c247dc25111f5 0xf04247494587e2 0x54e0a9881c94fb)) (q (w 0x292255ac5fb1569 0x265421a4d1384e2 0x2d3c6868c4a9a2b 0x12bc4bb88210abe) (w 0x2f422187d30906 0x15240a9880b0842 0x347c5414c4b850a 0x202c2f786f501fa))) (q (q (w 0x7040a582cd02a6 0x2c7237ac7b51042 0x5340a886f51896 0x52c3fb81531016) (w 0x54468b86e282a3 0x2a541598a9882a3 0x203c4098b9b06fa 0x15242a8854f163a)) (q (w 0x202c40b81c102a2 0x12c680415182a6 0x202c1ce84630052 0x25dc3e946f582a6) (w 0xd6c63086f506ee 0x202c21085ef18e6 0x1bd422247b582a6 0x54c40584210bde)))) (q (q (q (w 0x1bd41aa8d1e8deb 0x152c409837d16f6 0x202c2a487b5101e 0x1ecc52c46f582a6) (w 0x1fdc0a78a090dd6 0x341c3fd8b1b0296 0x5443f981531016 0x1d7c3da8b648f67)) (q (w 0x19c441085330dc6 0x1fdc58d87b3104a 0x1bd40a9880b0296 0x5460a887f30aca) (w 0x2a941ce835f0ded 0x204c1be8a95185e 0x203c2a4854f00be 0x93c5028b39038e))) (q (q (w 0x53440b814f0382 0x54c405814b0fee 0x20920a6c6e314a6 0x341c3fd8a090cea) (w 0x52c3fb814f0c0a 0x23e40a9880b0bde 0x15940a687f30dba 0x201a0a5c14d0fe6)) (q (w 0x52e0a58151137a 0x243a0a6c4a515c1 0x52c40e414f951a 0x5462098b5e8297) (w 0x1b620a9c34109ed 0xf6c66843418682 0x14ce1638b0e89ef 0x21fa36cc4211921)))))) (q (q (q (q (q (w 0x108464e46f5858a 0x1ece1e68cde8def 0x313a3dac5ef1295 0x15ac67247d38bda) (w 0x1fde2a78b2e8fe7 0x23923fdc54b16a9 0x186c5a64807890e 0x203e00288469017)) (q (w 0x2ec22c5c56b0b15 0x17d45f248138782 0x20762a68bac902f 0x96a410c48717f9) (w 0x151212cc25903d6 0x2cca12dc5410bae 0x19c440545418a9a 0x202e035880e8a8b))) (q (q (w 0x26b2407c4871705 0x1c43e64825858e 0x1ac4444847907a 0x2ac55148e5907a) (w 0x25de27a89fa9297 0x27a2316c62d025d 0x89c16b80a70086 0xa9c0e482850502)) (q (w 0x1bcc364869113ee 0x89e0a5819704be 0x89c0e482030501 0x65c12f86c90d22) (w 0x8b434981c88407 0x15040cb854d0452 0x10c0538684844f 0xa1428582a70046)))) (q (q (q (w 0x1b044c888eb11f2 0xa7c0db825f0d86 0x65c2a6816509ea 0x6c14242298296) (w 0x6dc12f86910406 0x16f4284401b853e 0x72400dc01b0ec6 0x153436982290396)) (q (w 0x97c11384f5032e 0x52c2a0856d02ca 0x15042b6801a8407 0x65c2a681cb0392) (w 0xd043c0401b89ea 0x8a60b68284844f 0x2792116c14b0e05 0xb2430346938ce6))) (q (q (w 0x265414347038be2 0x190c24182ed086a 0x12744c346438c82 0xb1c4bc49878c3a) (w 0x23e447b8cc892f3 0x26b620984f0932b 0x1b4a4dec5f716fd 0x98432786850b4a)) (q (w 0x141414285cb04c6 0xa8a4f4c14b0b02 0x14b24fdc2d705b2 0x8dc5fb49f593ea) (w 0x2a8e45a8b9694b3 0x2b8630d85f70bd1 0x114c072836d13cd 0x12f24f3c14b11c2))))) (q (q (q (q (w 0x233c3a6c6cd0e9a 0x15fc2834b0f911e 0x2cce06c8bcc965f 0x8b41d684850865) (w 0xa9a59cc14b0d0e 0x10ca5a6c0ed04ce 0x1e5c4a084870e66 0x197c32c85e88e67)) (q (w 0x2d562d7866e8cbf 0x2a724f8c9f114f5 0x2a762f985470aea 0x27924a2c94509d5) (w 0x12a43234b658ce2 0x89411585c296ff 0x2eb62e48c34972f 0x18d25d8c8eb0dd1))) (q (q (w 0xcac3d24bcd85ee 0x97c5e583368f4b 0x16c22f4bcb862e 0x13c22f4be580ae) (w 0x3d45f64bfd8096 0x1e00980070992 0x25d24b6c96d0ca9 0x142c28483c70b02)) (q (w 0xdf45504c358296 0xd746634c4b8bf2 0x185c25b864e9923 0x331e38a8374993b) (w 0x52c25b84b912e9 0x1e8437f83369993 0x23c613088f099a3 0x337e208840b0015)))) (q (q (q (w 0x16aa4dec6731379 0x52c34745ab8296 0x19ee0a5867a8d1f 0x1062001c14b0005) (w 0x52c34344198296 0x1a0e0a586828d0f 0x1b4a342c14b0d09 0x52c36a46d38296)) (q (w 0x28b60a58a2c8dab 0x1a8234fc14b0d3d 0x52c4ba46a18296 0x7a60a581e892eb) (w 0x39a5bec14b16f9 0x52c59b40e78296 0x33960a58ce6966f 0x33c23c8c14b0f21))) (q (q (w 0x52c35a4ce78296 0x1ad62b08d068297 0x182c678c5ed10c9 0x1afc0d04d019a0e) (w 0x1b443a34d0d8d0a 0x2e4a53eca7d1a2f 0x155c29f4b938aaa 0x76a68ec4f9035e)) (q (w 0x152c5884d1f831e 0x1a52691c4f50b3a 0x1ada33dc0650cf6 0x21ba34ac1710d0a) (w 0x181e38186070bd6 0x1ade51686bd033d 0x19525b2c5eb16c9 0x17b44624d278972)))))))) (q (q (q (q (q (q (q (w 0x1a1c1d64d298bd6 0x34b62e7852c9a57 0x34be37989af054e 0x10a42fe80f708c1) (w 0x34ce0b282849a63 0x1f8269ac5e10c81 0x157429f4d378192 0x4ba69cc5e50bb6)) (q (w 0x28a269dc21f043a 0x1d0c2444a2982ae 0x8434a47438d96 0xc2a010c2810506) (w 0x289a69ec1eb03ea 0xe1c2a14d3f858a 0x281a6a0c5f90362 0x17c415c82bd034e))) (q (q (w 0xc843374a078592 0xf5c1e784e89a87 0x32ce2fd8cb29a8b 0xd7422480290731) (w 0x72436287a89a8f 0x16742a781970ca2 0x3ac1524d498c22 0x17ec68e4d4b84be)) (q (w 0x22462fd88909a9b 0x31762bb857518b9 0x353e38d871106e9 0x19424fbc19713ed) (w 0x184448045ab8b56 0x354e13585e89aa3 0x10126aac59d0e6d 0x1ab40844b7996f2)))) (q (q (q (w 0x35662f78aa89aaf 0x18326adc58512e9 0x17ac3334d5d8abe 0x824101466791a2) (w 0x97c4fb82810636 0x1b044d788f91322 0x59436188eb0a12 0xaf26afc54d09ea)) (q (w 0x1422619c2bb1866 0x298c14145398a72 0x35861b5825a94c7 0x331a4cac0eb1329) (w 0x31fc3f54cc78d0e 0x15e43204d63919a 0x33a428a4d658ae6 0x15cc0f88ce98a2e))) (q (q (w 0x107c36d4d678aee 0x35ae02b81ba9ad3 0x95a6b6c2ed0535 0x27f26b7c39f0826) (w 0xd126b8c05900aa 0x9526b9c037015a 0x145a6bac1f703e2 0x7ec0fb88b512a6)) (q (w 0x22420fdc5770ae6 0x3132448c5770aea 0x74c3054953968a 0x23242f6855b0a7e) (w 0x74e6ba85770aea 0x11825a2c4211951 0xbd46b14d779366 0x358e2b9857905da))))) (q (q (q (q (w 0xaea6bcc0710741 0x8242844d7b84d6 0x4dc0944209840e 0x15e433a8a8a826f) (w 0x23246bec5eb0aea 0x24b649683369aff 0x1154178819b1991 0x1cec19b82a9142a)) (q (w 0x1ccc37f86f30f2e 0x18443d787a70f52 0x3ac33b88cd1aa2 0x182c2f788a9082e) (w 0x91444185690c1a 0x23322b4c1d3117e 0x2f2c24182f51aca 0x180445480eb0516))) (q (q (w 0x32412f82450bde 0x35562a58d548517 0x18146b2c677119a 0x145c42988b50516) (w 0x15cc2b481d70596 0x74c45f82450aee 0x22a421087b483af 0x358c5e580e101d6)) (q (w 0xa2e434824510a6 0xb2c0fd8d650c19 0xc5c0eb889b0516 0x22fc1228d0710d2) (w 0x23246bf88d103a6 0x75e07e845e83a7 0x2aca0fdc163039d 0x952145c37101de)))) (q (q (q (w 0x74e0fb81f103a6 0x7c630984850c61 0xca4553435186a2 0x2a2e2f58a8a8ad3) (w 0x74e0e985651ae9 0x2322559c5db0529 0x132422e41d383a6 0x35962d089749ac7)) (q (w 0x35d62bb85730a2d 0x1d96501876515f1 0x17b429f8c5d0375 0x317658d88a89407) (w 0x233432084a90fd5 0x280a6bfc5730af2 0x7de2bb81f70aea 0x15e418783170ccd))) (q (q (w 0x128c5f946678aea 0xa0c44d80bd0c0a 0xbd4434825f11e6 0x35fc3f582cb10a6) (w 0x352c62e489b8d8e 0x214c44d86dd11f2 0x1b1c43486670596 0x15d42bc8a8a9137)) (q (w 0x22d40ae8d749407 0x280c4688abb1a92 0x7dc12788bf032e 0x35fc333889b1076) (w 0x199e30686c710d2 0x5740ee46c78cee 0xa9405380209137 0x67412f89f70506)))))) (q (q (q (q (q (w 0xbd45048a1514f6 0x1ebc34886f30c22 0xc5c6a887a70f2e 0x21a40c78a08814f) (w 0x15dc2ba88910a7e 0x280e33a86669123 0x93c41d889b0a11 0x13d42be854b1aaa)) (q (w 0x24043d388eb03a6 0x5ec6ba41d38c22 0x65c45a88531076 0xaa40c781d3014e) (w 0x3ac48087af0de6 0x22fc43488a9062e 0x182c2f685f10bde 0x220c50188d10c22))) (q (q (w 0x35520e9c6c7119a 0x20ec18b88bf049e 0xb1c165886903ee 0x23440e986c7119a) (w 0x29c45f489b9406 0x1bcc43488911153 0x29ec41d87a10592 0x226c42982f50d9e)) (q (w 0x18440e986011106 0x1b1c4668a0311a2 0x93c6a446cf8cce 0x7dc41d8317117e) (w 0x233416382cb10d2 0x280c46881d30d8e 0x1b3c45a8d7502ba 0x21a429f88a883ef)))) (q (q (q (w 0x214c6b382c903a2 0x1b3c45a8d7503ee 0x74c3008a0311a2 0x15d433386c7119a) (w 0x2fa20e9c8830aee 0x1e6c3ce89af0eba 0x23820fbc4f50f2a 0xcbc4804575965a)) (q (w 0x1dd43d58a7b0b82 0x1d9c4d7876b0f2e 0x15de308859d0afa 0x18060e985651075) (w 0x199e2c0857f12e9 0x2a24484890d1009 0x22fa363c31701d6 0x74c2a48a870ab2))) (q (q (w 0x22d42be8601049e 0x35f44688c1b119a 0x120c0fb86308d9f 0x104c45f84e90b3a) (w 0x184436784b50ab2 0x152460d88cd0afa 0x23443e5860103a6 0x2072367c8b51afa)) (q (w 0x104c18b84ef096a 0x17c445f88690b3a 0x74c36785ed0bfe 0x35f446887cb0c02) (w 0x12a432045ff916a 0x243a2b9c5730af2 0x157c2ff4579939e 0x15dc3fd45ff83a6))))) (q (q (q (q (w 0x1b3e2ac81d28c03 0x23423e5c2c710d1 0x59414048059afa 0x180c2b987ea903b) (w 0x22d22b9c1d30bfe 0x29c42947eb8abe 0xb2416588bf10d2 0x17fc0e988830ab6)) (q (w 0x21a62b988cd100a 0x214a441ccd114f5 0x15dc62b87f70f96 0x20142ff81d30a92) (w 0x21a441d8573119a 0xcda2b9c6cf117e 0x1faa2ffcd5112ba 0x73a0e9c1d30ae6))) (q (q (w 0x29da125c1610496 0x15ce212827301e6 0x2e8a367c4b90759 0x2eb422947cb8626) (w 0x17e45c947eb87c2 0x20ee08381ce900b 0x214e51681950d05 0x18c2434c24f0b89)) (q (w 0x1a1a448c61308d6 0x28a44dc0e501d2 0x169451648a98826 0x184448748b581ce) (w 0xbdc1268336917f 0x2346075892a919b 0x1b4636887470919 0x242638d869900c9)))) (q (q (q (w 0x1a0a486c24912e9 0xfc533495d8082 0x13b24e7c0eb0082 0xf042e24a038826) (w 0xc6418986d294cf 0x74e0e988c894ef 0x29c2464c4170e65 0xe3c28e4a7181aa)) (q (w 0x63c29843938726 0x2a2e2e3852c8a63 0x1a0a596c59d121e 0x6741454b9381de) (w 0x29d61398a748517 0x4225d6c18d03bd 0x7325f4c06101d2 0x2fce1ba8041008e))) (q (q (w 0x31761f683e30b85 0x7324dec4cf1379 0xdc422b4d49820e 0x6f26b3c89b0d0e) (w 0xca40a380530476 0x29dc6934c939926 0x230c64288c49aeb 0x2e442194c858fce)) (q (w 0x133c6494b91869a 0x114c1f48bee9927 0x104c1cd4d7d8972 0x1d2e3a5848c9aff) (w 0x2e7618384a91739 0x72a6c0c5890c65 0x3a40308457008e 0x3a4072822c8397))))))) (q (q (q (q (q (q (w 0x18ca6c1c453067a 0xf141164d858c2a 0xf9c00f87049b0f 0x238423984570212) (w 0x105c21a8437078a 0x362e3478a049b13 0xeb2134c68504d1 0x12dc25c86111192)) (q (w 0xbcc0b582869b1b 0x364602080649b1f 0x297a6c0c2f71b01 0x364e2f985af0656) (w 0x19ba0e1c1c315f1 0x1e026cac14716b6 0x11bc64e83750a4e 0x3612237c9190752))) (q (q (w 0x32d4516452785e2 0x2cb457f8c26996b 0x365e0dc854295ff 0x17543078b9f0579) (w 0x1f6c33989be973f 0x15bc3c04d998c36 0xfa42df4d9b8ae2 0xbcc14343e987c2)) (q (w 0x21c02e45bf82be 0x218c4de88ba9b3b 0x1d1c38383529b3f 0x1c6a1a9c3c5091a) (w 0x10da383c487090a 0x299a3a3c4351b0e 0x32fa533c6d10792 0x361e28d8cbf8062)))) (q (q (q (w 0x299e62e846b14cd 0xaea6d0c27b0f01 0x89a6d1c15902ae 0xa9c15281970c9a) (w 0x19362ee8514844f 0x36962f985af0d25 0x61a3b8c0ed0ee1 0x74c0fe4da78b1e)) (q (w 0x27b60e989ec83fb 0x1cb23c4c1d30f11 0x74c180472d83a6 0x28de0e98a368603) (w 0x29724f5c1d313d5 0x74c4c74a5d83a6 0xc860e98320931f 0x27ba182c1d30609))) (q (q (w 0x74c00549ef83a6 0x460e980108017 0x2d8200ac1d30029 0x74c6084b6183a6) (w 0x2bd60e98af49823 0x33d25d2c1d31749 0x74c42d4cf583a6 0x2a560e98a9490b7)) (q (w 0x2eaa171c1d305c5 0x74c66f4bab83a6 0x281e0e98a0699bf 0x28a26a1c1d31a85) (w 0x9943c041d383a6 0x2c3c24a298c2a 0x36ae07c82b89b53 0x1b4a6d6c3e70e99))))) (q (q (q (q (w 0x33943a64daf862a 0x36c669d859699cb 0x36ce00580150ee5 0x2c6dac0150ea5) (w 0x36de206840705c6 0x36e6206840716b9 0x2c00a80110f05 0x36f61f689269b77)) (q (w 0x9a435f81e7033d 0x249c29683710d0a 0x13d44d7878109ea 0x540088da8833f) (w 0x5640aa829883cf 0x15ec5f1829a84d3 0x2f8e28c851d0bca 0x36a61d183a50979))) (q (q (w 0x36fe00580150e89 0x7f26e0c4f50a11 0xf3c3204dc38656 0x371e06488429b8b) (w 0x33aa1e3c3c70e09 0x1dc01d40438086 0x3726020845699d7 0x2cde0238b37198d)) (q (w 0x36d26e5c55719a9 0xcda6dac00b0022 0x8614080210402 0x373617782f30da5) (w 0x36a26e7c0c910ad 0x10142e24da98ea2 0x29845534dd1849a 0x374e1f38c4c94c3)))) (q (q (q (w 0x7826eac4f50a15 0x104c2774dd78352 0x101c20683ba9bb3 0x3776064884c9bb7) (w 0x1e46efc07b0b2d 0x2d526f0c12f0c8e 0x14725aac5f30656 0x15f42864de38ac6)) (q (w 0x3796070893e8a1b 0x379e23584870e99 0x2d6a6f4c4130f71 0xcd45334deb835e) (w 0x1e408781fc866b 0x37b6180812f0252 0x24f40a38deb0cdd 0xc9418f81fc927b))) (q (q (w 0x17840bd8de09bd7 0x37861838297053a 0x1726f7c1751a7d 0x191a6f8c1a90122) (w 0x4400b4d3b9a76 0x1a0a6f9c00b002a 0x27fc2294df5869e 0x37e601287469bef)) (q (w 0x37ee179816b0501 0xcda6fec04b03b5 0x177454e4dff8492 0x2a760fe81d316aa) (w 0x36ca6dfc0111b7d 0xbcc34a4db38022 0xd3c6954695804a 0x1c4045809c9c03)))))) (q (q (q (q (q (w 0x47608e8a370826 0x7f2701c26b1965 0x1f7a569c30115a6 0x38162ae8cb30bca) (w 0x5d404185e112c9 0xa7409782971bc2 0x1440a1408391ba 0x36aa6f0c14512cb)) (q (w 0x37ac4d14dab835a 0x30406386869347 0x38261e286d09c0f 0x2e42705c5a50ca1) (w 0x3836475894109ea 0x383e18384a90105 0x347266ac17b19a9 0x34762fd8cef1562))) (q (q (w 0x29dc32885bd066d 0x184417a8633142e 0x7f2708c4b90dae 0xcda397cdeb0e5e) (w 0x16942e04b7396e6 0x37ac1808d3a9c27 0x17742f282c3064a 0x2ac41928c649a77)) (q (w 0xa1a632c7df0a7e 0xfa46634e158662 0x94280822c9c2f 0x8b621b8285078a) (w 0x5543fc89f3103d 0x28dc6f58c069c33 0x9ac2f882971482 0x3e40798888980f)))) (q (q (q (w 0x25846f588da9c37 0x2c0c51b829d02ea 0x2c0e43f8c071c36 0x24a2603cab10a7d) (w 0x13dc01d4e1d8cea 0x28dc09b4e1f8a3a 0x28da09bcaf711b6 0x4dc4b08a411346)) (q (w 0x13342618799094e 0x386443f8b031c36 0x3cc00b413784d6 0xae411f8ab090ff) (w 0x6bc7028cb31a72 0x37ac51b8dee9347 0x6b470d82b9064a 0x4dc06680d31112))) (q (q (w 0x4de4b987ed103e 0x772581c95f0fc9 0x25fc42a4def8aca 0x4de09b88550be2) (w 0x2932702cb5b0289 0xb1442a4e1982ee 0x4de09b8e218592 0x402711c92114f5)) (q (w 0x9946644e258096 0x894126880f0db6 0x16746aa87a715f2 0x230427a85771aa2) (w 0xc5c30884170aba 0x8ec11c81449c4f 0x91442381e29c53 0x2f45174e2b8382))))) (q (q (q (q (w 0x332469c8487052e 0xbdc2cd85a51182 0x1cdc6aa82ed05e2 0x105c2be8e2b1106) (w 0x1b1c18b8611036e 0x38a451b4d3990d6 0x9bc05580b3052e 0x389c69c80570202)) (q (w 0x112c40f86c7096a 0x4dc3f681b710d6 0x38b624b87989c53 0x38ae1768e2b1105) (w 0x38ac11d8239028d 0x10da715c81f146e 0x1b6c70382671bea 0x250420b84f506e2))) (q (q (w 0x6c44bd88889beb 0x1c6c22b8df51182 0x1bc44078d8d13fe 0x34e40c782a90dd6) (w 0x12e47138e2b11ba 0x3ac36384b5096e 0xc5c30881b7082e 0x1fb4714813710d6)) (q (w 0x2a365468af89a73 0x37d620584110f31 0x1a143948dd10da5 0x2e4401282671ace) (w 0x2abc28387811452 0x2a7446084f506e2 0x3134470836b07ce 0x23dc4a4875d0ef6)))) (q (q (q (w 0x29ec3ca879b0f3a 0x2a762be881f082e 0x203c4ff8dd30e99 0x2e4620b86eb0de2) (w 0x1d34407882115cd 0x20862be83e70a52 0x203c3b58dbd0e99 0x208462687390e7a)) (q (w 0x203e20b8b91054e 0x17c3e682511a3d 0x18e40ae84310212 0x1e5c15385070a12) (w 0x1ce437986ad11d6 0x230440788e10e82 0x183c2e3861316aa 0x88c2be8a9d0b96))) (q (q (w 0xbb451b82fd0606 0x208646a84cf103e 0x2cd60fe86231669 0x15c0ed82530f99) (w 0xa74055810111ca 0x2e4622581c102ea 0x15745aa85af1769 0xf9c25e4bb58be6)) (q (w 0x23dc3ce8c4d1122 0x2ed225ec7590ebe 0x940b74bb58356 0x347e27a8aaf0a0e) (w 0x347c3ac84bd1855 0x1d443588bb51182 0xbc417b86d50d3e 0x2cd40fa8223153a)))))))))) (q (q (q (q (q (w 0x23740e084171722 0x6dc43580e11042 0x4dc40f84cf0afa 0x76a34fcd3911aa) (w 0x19bc055823711ca 0x63c0ae8ab3053a 0x1bcc47582a70a12 0x203c47087410e72)) (q (w 0x2cd41958bb51182 0x183c2e386131722 0x23742be869f0b96 0x70407084cf1042) (w 0x235409b886b036e 0x313234fc81f1a72 0xf9c1f183ed1842 0x94c57643e38e9a))) (q (q (w 0x3343e686b18826 0x2222407c175053a 0x50c0a3810d0122 0x23744078b350656) (w 0x235440f84cf1042 0x21ac0db869f01d6 0x313234fcd39026e 0x1a7c3f6480f9272)) (q (w 0x2746ef8baa8d3f 0x1ac4576808704a2 0x104c04180cd1112 0xc1c46e87cd108e) (w 0x234c27e881f0382 0x208626687988107 0x13b249cc34d0da1 0x133c40a8641079e)))) (q (q (q (w 0x20a54ec61b0ce6 0x1a7c46987ed0952 0x19e465c86c68107 0x76a34fc62911aa) (w 0x8f411b81471c4a 0x17845aa866f16b6 0x5ec43982990bb6 0x378444448738656)) (q (w 0x21cc06680d30232 0x207c51b832b099e 0x21ac225869f10e7 0x1aac4ff8d8896b7) (w 0x2e4637586f11282 0x1af42dc851f0341 0x7fc4ba8a2d07be 0x37f40a341a1966a))) (q (q (w 0x19bc0d08091046e 0xc540c788d5099e 0xa9c18783170622 0x222401e8b91054a) (w 0x2f4066825d0bc2 0xa74559829511ba 0x121c24287ed16b6 0x21ac0db81c10906)) (q (w 0x24645b817b103e 0x4843d089df0531 0x235434f83171612 0x112c43987ed05da) (w 0x48643587ed02f6 0x317430985830e99 0xccc19886350c72 0xa943bd879f062e))))) (q (q (q (q (w 0x10d45c88731134a 0xa5405e825d1256 0x105c0488121053a 0x22dc0bd886b036e) (w 0x20c09b886b01d6 0x4860338b628123 0x235418b8b910549 0xa5449880bd04ba)) (q (w 0x6862548307053a 0x1fb235ec59d157d 0x5ec43581b70342 0x24407588d3116e) (w 0x20e09b886b0106 0x2cd2048c3070fd9 0xf4c2cc41a1946e 0x3542439c5190a2e))) (q (q (w 0xe824efc7951232 0x2f5c1d783ef06d2 0x2d6e2cd853e957f 0x1806436860110c9) (w 0x35425b1cb8f0549 0x173c4004b8f862e 0xa8432848018e6a 0x26bc48c87810a5a)) (q (w 0x13d42ce8aaf0eb2 0x31340238cc68543 0x1d6437988f70552 0xa92610c0eb0ec6) (w 0x173c5938c2b8dd6 0x308428685090862 0x3ac20b80c1018e 0x4246c88c4c9a3f)))) (q (w 0x34e607586ab13fe 0x2a26abcd570e81 0x17b44d840a98216 0x26c610085c08217) (w 0x2f16122815d1789 0x15f405e8c051a3d 0x180b 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(3,15503909011),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,85771705958532),(13,886454532439467932373360123940),(16,435612606965043339685143058709363996901382),(19,936845489248256133),(23,8154397711225463095432),(33,7261830578286269596025549368918039),(65,5030493198350200099577706125631540),(72,139104865460405),(75,113260906021007),(83,4686036001304925888565),(84,8782981583767186716637715365003283),(113,170428463505427),(115,1787965339640979460),(133,136904701313193),(138,981889732597473426),(142,57128423459343319367327889),(144,6494033129600567091335),(155,12282306612),(165,28317776298909169624835092882556359134184931999748),(166,140754468577468),(167,1616862093402497118),(168,96767560523909),(169,222108194734179),(183,10773132750418941878276),(184,10773348923201055662084),(185,1121523314164293758),(195,810742502202318980),(196,1026915284316102788),(197,1026919682362613892),(198,1026919682631049348),(207,309054435400110616106112250796082005215784250242121732),(208,9408654724793481052317),(209,10847144912192706764806),(210,10847144912193109417990),(219,1491011),(221,819750800968704134),(222,1035923583082487942),(223,1035927981531652230),(225,886398317425758372751909134373),(229,846840451219166216171825692679),(233,1040433780048076967),(235,122060220711095),(243,981897982156111924),(244,37480611392548597437677612),(248,1711436585126027349),(251,115154243088435586265817129),(253,89464347812967061796225029),(254,102266259734690),(257,886396201694690895436865437737),(260,13134550210374361653293),(261,130870204740245898366582796),(272,71333560125763489279221905),(275,562214267069036816479660004715971211501590),(276,11363649242107861958661),(278,3791545928077335452654124609426299489769111558),(279,130870278536229392593764366),(291,38387896264764402096791593),(293,10920940921525658525704),(300,11879645328),(301,1071984270166769830),(308,101167217795220),(315,837771247731761301),(325,108211478896886720403791879),(336,2576168109678182292916988063178788),(341,2109625640725028670359478737354774),(346,105014636109975),(348,855785096552431766),(352,828761848849604741),(366,1657385142991847465),(369,14631444615),(371,1108009767241474203),(372,1387190602873348146),(381,1026918033095172228),(384,1139514621251829917),(386,1139514621721690274),(400,1148522920622260386),(410,911161349525626106050886778941),(412,80273342496835),(416,224307217989731),(417,887298196832829572),(418,896305396087570564),(419,950348591616016516),(420,124804368744580),(424,940932357460450251106844975108),(425,4575242941376036904964),(436,1026937276964839556),(441,1468220762757849094),(442,1468229558850871302),(452,1035945575865442438),(454,74357535088955371967389858),(457,1062975419496824969),(467,1108007568553951367),(469,1711436585126035509),(470,15053020595190753755202),(472,923326993851793540),(474,932334193106534532),(476,986377388634980484),(477,119860593524899),(483,269902968788186869195096997892),(492,1035950524204638342),(497,171520259656289020180382449215475894730807),(500,1657384043480211527),(524,262468981064678267941168398340),(525,130307430383781),(534,981902380739747986),(541,1531279404817883141),(559,122060220711062),(562,14430101654),(563,631423777755100336306609701014),(567,68628007662391953244709155911043006470),(569,1531276106215890964),(573,33249445004552116728627268),(606,7241686824616921597861836884688951),(635,16913375373),(637,15436906723),(646,13134644787616005259300),(647,633901773859715320026251288724),(648,1049447026616762533),(659,208915598770235),(664,13208620918393929523270),(665,1121500773102297223),(666,131407277514926),(667,1715922041267961924),(668,267426484283635801780595769380),(672,13208364209366676987945),(674,1148557009912176828),(692,1153061709118619831),(697,117110270566547),(698,2190757759251544695377515323621398),(699,13245334270802591015013),(700,38387896242240905932324934),(709,307042076661112988414421516332),(714,138554371768492),(715,130307430383788),(716,138554371571884),(725,63473212966837899439544735333379162156),(730,139654017630414),(731,139654017630382),(732,131407076245678),(733,139654017433774),(735,1387137825308483604),(745,101717040758837),(767,4686036001304657494064),(768,623991299749646356891040268342),(771,77380439978821254500040758),(785,1148555905367113890),(787,1144052860663316666),(789,1022576255403432186992226877477),(790,8744783632612264747156),(795,309521885785468468857410125844),(801,5192923331761277002917761473871892),(806,1130533264413204676),(811,7748766872050519959116362566647870),(815,9482775003198496850098),(819,269902968825080357342314709038),(821,10957852425724613115940),(822,125355601207437),(829,2435150371610964312068),(830,2810165),(831,126033542186047456325828627),(832,1044949475913932933),(833,1787965337157812228),(834,1823994134176776196),(835,1842008532686258180),(836,7748447747163028619411),(837,126034501659974905484714052),(838,4612100396326377136148),(839,2150190453584585897409895756611588),(840,3547445),(841,1148557009711120606),(842,2028411816040115190003808122060806),(844,3252489),(845,3350793),(847,9372063003106708480055),(848,1769972931565568044),(853,3514649),(854,3547417),(855,3219739),(856,9150364276214742532241),(857,3219749),(858,136904567087273),(859,262460819745340580137078677510),(860,3350821),(862,13208440781555660283974),(866,3449129),(867,572025878461734967),(868,3547433),(869,14352044320389790793794),(870,14499618272979467206722),(871,1010197459362780703868869771330),(872,37480611536681379444654146),(873,1819512527466643500),(874,1842030525603495980),(875,14942340130748496445506),(876,1121518367436087446),(877,1878068121400131634),(879,2531625),(880,68725651447861),(883,115154169283443240294711316),(884,881506399244266231986032812052),(886,3137847),(889,3547447),(890,824258248953725061),(891,9408960992110882447510),(895,3547457),(896,3187015),(897,1153058409375260841),(898,262473514794756239832709087236),(899,119688268305299409180672066),(900,3318085),(901,1837514832556367876),(902,3219805),(904,3252551),(905,3318087),(907,1896082519909613618),(908,1945622115810689074),(909,14610298737421724516418),(910,1927607717301207090),(911,3318097),(912,3318109),(915,80273342496875),(918,74355727132377067843403924),(919,67102135280663800927461526),(921,15385147574503101579341),(923,38388006954236044078727216),(925,3449175),(927,17181671629),(929,32039965719555534293139522),(930,756685010740740136),(931,6896266878942124250284575321800708),(932,1026900988382969956),(933,1837536823929946188),(934,38085074455495893286748226),(935,954843394345042004),(937,1134987379439861884),(938,1143994578694602878),(939,963850593599782998),(941,9224412492627606724791),(942,3449189),(943,3481957),(946,272378244514577812723161440294),(948,3449191),(949,3481959),(952,1396163717401862163),(953,819735405523927094),(956,33249445004553216239992870),(957,3481969),(958,136904701681848),(960,1860053722890649650),(961,1035908187637710950),(962,810728206269186100),(963,80274013601924),(964,8523251547150365327510),(965,62871780360216891752513671),(966,126034354072493372836585513),(967,1139527814585942150),(968,51177427936563469212387987540404125700),(969,68915560935102388437680265),(971,3416445),(972,136354073264332),(977,1724939137671037008),(978,1148539964663128218),(985,1153060607123661005),(986,136903627784342),(991,8560329705973257527462),(997,210015244632123),(1001,9224493560170953719986),(1007,8560329705973257527465),(1013,115465033918152339079438415),(1017,15053034108739421585474),(1019,13208440770560342286377),(1021,1612358492500041798),(1023,8117490733720444027025),(1024,1535781902920114198),(1026,130857387729111),(1027,1878069770868924493),(1029,8523422683936004055175),(1031,257522661627167870579594682406),(1033,37783433336941040001228877),(1034,9445872513899271258316),(1035,77380661434351023514378446),(1037,77380587575316034992365765),(1038,11363649245956354228265),(1040,136354408906956),(1042,1121514516997644423),(1047,1153060608130326676),(1053,10920940892388331913237),(1059,16644120616),(1065,17613609726801645310645872814238875652),(1069,9187519004480523124904),(1070,828761848245551251),(1076,1657384043480219689),(1081,9298203974172413362340),(1083,1035926878865449012),(1085,7859141737249454235781),(1087,824244503850303620),(1088,8560181070692007354533),(1089,4612235513111425548336),(1090,98966516506685),(1092,136349240836228),(1094,38386863152510234679238678),(1096,1711436585126060123),(1101,1842020080779714564),(1108,96766755176584),(1114,2576140874391452949506749219659780),(1119,1720444885033345118),(1124,15385147574503235821645),(1126,175930249560109),(1128,3468402264857574301716),(1132,9335178537559157022781),(1133,9076653869361651949718),(1134,6936804533563372576901),(1135,1720444885033271358),(1136,1540282755446382614),(1137,779213455781740692),(1138,1116972981131706408),(1139,115465033918152339079282710),(1140,936862533826240647),(1141,3416421),(1142,9372022477312031572104),(1143,108313439240333),(1144,1387155418501308469),(1145,1387155418501275701),(1146,1148536116574019782),(1147,3383639),(1148,3383607),(1149,936844941103079560),(1150,131401304367238),(1151,1071984270166614182),(1152,1720444884832018494),(1153,1153061708313116883),(1154,1265559329550417942),(1155,1396183508611162134),(1156,2150158270771006118231929480331268),(1157,122609238179892),(1158,262470492037476332793191866412),(1159,1720444884832018526),(1160,138003474981012),(1161,9445872506202152935572),(1162,8707854093673433104436),(1163,140202162667670),(1164,3383679),(1165,3137917),(1166,117112082432133),(1167,117112082702469),(1168,3121521),(1169,37783433363966486458892368),(1170,1121531562716209321),(1171,13208364209916567396422),(1172,140754199969961),(1173,3468402264857574031380),(1174,169878707732528),(1175,12950091770787864870978),(1176,140204712886460),(1177,140204444549304),(1178,1148557009912512744),(1179,3121461),(1180,2515281264669944078225535354314818),(1181,17181958364),(1182,5172633493307947764697516477849750),(1183,1148519072331612310),(1184,3416405),(1185,9076843046387410722982),(1186,17181671631),(1187,127008023134358),(1188,3449173),(1189,1108003719121903763),(1190,115465033918161135642271766),(1191,14295908557),(1192,1153061709319864508),(1193,103374594950228149008785430),(1194,14899929223),(1195,1720444884831944759),(1196,140754199945385),(1197,1153060607727673552),(1198,14647034586384019038212),(1199,4686036001307274739750),(1200,1112492474403037332),(1201,120960574922900),(1202,999903581216825479),(1203,139102919516317),(1204,1387155418165714980),(1205,136905774579798),(1206,38387453524886736060530736),(1207,33249445004553216240173104),(1208,136904768422071),(1209,136901547188393),(1210,262470492037476332793191841836),(1211,107598235332395619655786537),(1212,140754199961781),(1213,846777897163399315),(1214,38388006954236043609112624),(1215,136905707946153),(1216,120960709206164),(1217,70125040170545079710187655),(1218,11400574283493642354724),(1219,1153060607526084765),(1220,1139527817807241364),(1221,3121509),(1222,127557107761288),(1223,105015844151461),(1224,3416373),(1225,1531271707766587412),(1226,1860038328989442086),(1227,1535756613347213332),(1228,25692699239112873404039188),(1229,25692699239113973116993556),(1230,12581165904211053658180),(1231,257522057164249056065618214932),(1232,9334881264245931221125),(1233,9371986422125726867606),(1234,3514709),(1235,1139548161389797533),(1236,1148557009912398008),(1237,1153060605445120093),(1238,17181671569),(1239,3383655),(1240,13577299093589848334373),(1241,950360688727212182),(1242,9335052421375286984858),(1243,15384967400829514850324),(1244,17114800312),(1245,17181958352),(1246,17114833079),(1247,1153060609606459549),(1248,9335097462319832539309),(1249,9224371956933029240979),(1250,15237506058024618049606),(1251,7932928714643804045462),(1252,37783433354932895502188564),(1253,1391681012522254396),(1254,1711436584656273468),(1255,12618969110134265028615),(1256,9076816019291618558130),(1257,1044961022799618212),(1258,1400688211777126460),(1259,1157563659545469103),(1260,3121463),(1261,1396185707164614694),(1262,3726512548007385571366),(1263,1715941285405974590),(1264,1044961022799683748),(1265,9076816018191502762162),(1266,9445881522749001547998),(1267,3813571725788028250200155760373684982306095108),(1268,34896786078917436165541591087193280535101471506436),(1269,9298203974172413624516),(1270,76170886956420413016080517),(1271,77380661402821424854696098),(1272,940942028867007175288410308644),(1273,1121496924677243028),(1274,886458763938104537795170590758),(1275,11437445230550093045801),(1276,7674768858908179153032),(1277,1396149423549374502),(1278,9371945888628964769934),(1279,3514711),(1280,1400667318371532822),(1281,140752388325521),(1282,1333121018595975206),(1283,75262642858011976906588310),(1284,1396185707164639270),(1285,1387177410411552821),(1286,1026920778988101686),(1287,833265998501306502),(1288,1333122667058085896),(1289,1544764912113598486),(1290,208915598884909),(1291,1711436586065240109),(1292,945901049773382152848981606460),(1293,135254628819094),(1294,1711436586065633372),(1295,3121493),(1296,130307430326444),(1297,846777897163571333),(1298,1531305793096949828),(1299,846777897297813668),(1300,15237573608719084118071),(1301,8449437548707872874653),(1302,1783483730447679532),(1303,37783433354950489835978772),(1304,15200680126069894455316),(1305,4612172457770383466516),(1306,940942028867007175288410374204),(1307,851279847053607069),(1308,1130506872711053460),(1309,1148538865957093533),(1310,9076843046387410346119),(1311,1121499673590669445),(1312,828761849185280148),(1313,1387155418031472676),(1314,98966516178965),(1315,1121499673590669476),(1316,9224227824150620029085),(1317,1121500773102297238),(1318,9335097462319832473764),(1319,1720444882952634419),(1320,187468209094664),(1321,3481897),(1322,10367538570177045364744),(1323,26297162157928486757777430),(1324,139654017458353),(1325,9224480046622621188243),(1326,918843738142515350),(1327,9445881522749001547966),(1328,767600205018356619446973677590),(1329,945879281988109298831693619220),(1330,1396146124611698710),(1331,911161349525626106050886778928),(1332,8560320698775009263749),(1333,1711436586065690677),(1334,990895282651824275),(1335,7674638263315883761806),(1336,1031445275242373253),(1337,9224480046622218576019),(1338,7748456756011550802067),(1339,1819524075560099884),(1340,959367336481177747),(1341,1711436586065633340),(1342,2515281262251981731508037960171586),(1343,990912327162503316),(1344,122055791108238),(1345,1108007568553975958),(1346,1927609368179417180),(1347,38388006945228844958466096),(1348,1720444885033271351),(1349,13208422760010325221414),(1350,14130701413602044977190),(1351,140754200363239),(1352,14765711568),(1353,139652809531518),(1354,9187519006129790566568),(1355,120960574455877),(1356,1121523316177813670),(1357,8117414164280441471121),(1358,140204712952028),(1359,1108003719927685318),(1360,135254628819142),(1361,1026940575633997924),(1362,118210789040275),(1363,1153061709118619838),(1364,136905708314808),(1365,272378244514514778272773226518),(1366,9261292448533922095272),(1367,1603340847884836900),(1368,139654017376430),(1369,1112492474403037348),(1370,8781695141208258961583),(1371,136905708331192),(1372,569516195697485668369336287366),(1373,4686036001307274641446),(1374,1607845547359404080),(1375,8560316187478397616260),(1376,17181941965),(1377,17181630672),(1378,140751448678557),(1379,140752186957981),(1380,138554371571901),(1381,9076843046387409543207),(1382,1040432681274720431),(1383,8117504253864033755205),(1384,846777897163235461),(1385,76472675441738631538253972),(1386,1035944471051493460),(1387,1035945576267300947),(1388,9076843046387410083975),(1389,104463672131679),(1390,37783433354957087375491120),(1391,1022420481855627428),(1392,9408979012556504359090),(1393,38388006945228844220153904),(1394,140202162569366),(1395,1873557925374263376),(1396,96766755192968),(1397,999903582626168977),(1398,9150521906049991196817),(1399,1135011021691650204),(1400,8449437547608159715461),(1401,9076874545743393079471),(1402,631425893781140035533712720034),(1403,9076626847213997645974),(1404,13208364209916567396390),(1405,8523251547150365401238),(1406,1044962121102721159),(1407,7748766889280406320438367570681950),(1408,13577375654783514107952),(1409,68914527674210739403849766),(1410,8117414159882394960005),(1411,97318457376933),(1412,1711437685778513980),(1413,1071978770998018193),(1414,792725353370058887),(1415,9371513495230343659596),(1416,314470019275912684102266372134),(1417,139102516822164),(1418,77380587633865579531305157),(1419,1720444885033402430),(1420,103370832305365757205299222),(1421,140754200363223),(1422,136904768676024),(1423,16711999672),(1424,16711606441),(1425,68916889132195395157598356),(1426,564567155771016743521914953876),(1427,126035128867289459990429732),(1428,9445881522749001416894),(1429,10921224649951651635236),(1430,115465624213968196417077286),(1431,13134550210374361784388),(1432,1130538760830238870),(1433,7859209291242790887558),(1434,77075957791451526288654493),(1435,3456759798457234238258159397720517168223895556),(1436,3791296842547965798877896812522907600360095748),(1437,968371786755506323),(1438,118209647976595),(1439,1121518367436087431),(1440,136354743525417),(1441,9445881522747390746814),(1442,139102651064516),(1443,108202698242202934377373737),(1444,990909030104211613),(1445,1139527817807437981),(1446,1396163716931960851),(1447,140202162667727),(1448,139102516822221),(1449,1396185709312139317),(1450,1148555359436914863),(1451,111225012782220763120140325),(1452,1396183508611162150),(1453,9076843046387410321519),(1454,1144034165945630846),(1455,936845490053587077),(1456,8043699247228908609669),(1457,7221305374369186113958928139608086),(1458,1148557009912447198),(1459,208924121587772),(1460,1711437685778587708),(1461,114857251049340193007632444),(1462,1396149973036613641),(1463,208915598762076),(1464,208915598639163),(1465,115464222261428487344062511),(1466,122059751006365),(1467,9150431836806961201300),(1468,3911115112128344326210),(1469,127008492937429),(1470,3099395315889445421062),(1471,1139548160517439645),(1472,1603340298196131876),(1473,126035128849273411609469005),(1474,13134568226422474448964),(1475,1026915284316102805),(1476,13134550210374026240036),(1477,77380587498732848476881044),(1478,210015244607582),(1479,1720444885033345079),(1480,770030744659466993303550083092),(1481,119989097627488584571437060),(1482,108312969494662),(1483,1657381842846081063),(1484,10920940921525859852293),(1485,127008023158934),(1486,76473708702606087356129428),(1487,945862056898437423727169757278),(1488,9076766462650871070886),(1489,1720444884026376251),(1490,8043748802220791185540),(1491,12064648055249806393410),(1492,981902380337037398),(1493,76473265944715673285705885),(1494,4706083583113257583045430704406660),(1495,37782769240641937905057845),(1496,1032535084037082625523725967380),(1497,75264044833085625088704680),(1498,1148544913472086185),(1499,2941239),(1500,1616826354777866278),(1501,1148536114828992690),(1502,1148557009912430780),(1503,103366442524835),(1504,1130504673687797908),(1505,117110136283270),(1506,8560118005444689322021),(1507,564557484106178380711255556244),(1508,1860020734655873046),(1509,4685743240939995267094),(1510,1711436586065559597),(1511,77380661420849021262217422),(1512,127557107327109),(1513,135254360342735),(1514,1044949476047986823),(1515,8560316187477793636484),(1516,547233880265009962612490813572),(1517,609136625549358428175966994566),(1518,127557309087877),(1519,8560316187478465282246),(1520,959382182505652371),(1521,7707890122784098289403625519161436),(1522,122060220457095),(1523,1616826354777767958),(1524,1261055727171174407),(1525,122060220588167),(1526,8523395679379461947524),(1527,1720444885033402462),(1528,127557308579911),(1529,807226369962101599172454383657),(1530,75264192551169895716790429),(1531,139654017458350),(1532,65970160096071834471158154567690289156),(1533,1468220762757849127),(1534,122060220211335),(1535,1396172513025081391),(1536,11437445226701466550279),(1537,13208337187768711651407),(1538,137701681471878489092113849807280333890803715935756309),(1539,628947897455209185316324098214),(1540,140202431144134),(1541,616568497283720817802066059390),(1542,75264709141079201391853694),(1543,9408961004756541432034),(1544,64383048454840899364733079),(1545,8117526753722108256404),(1546,17181688015),(1547,2097359),(1548,1724945734069534770),(1549,139104933036216),(1550,139102516707476),(1551,633901773896644844117984641221),(1552,59318868333107795991663247577818742788),(1553,1544804499364626494),(1554,7342560826347343609896),(1555,1720444883556876350),(1556,1153058409375654072),(1557,1873531533537984534),(1558,1121526065091354820),(1559,9187519006128649724039),(1560,14130701413602044952614),(1561,609136019573626447386241253544),(1562,484579704875981214396874133141171615416356),(1563,272378244514564324466885181462),(1564,1044962121573073092),(1565,38387896264764402701156432),(1566,120960709206212),(1567,126036604683378749644513372),(1568,125908847075538),(1569,1035925232349929606),(1570,1616862093402554430),(1571,267426484283635822124312592404),(1572,8449437547608159789189),(1573,15503941847),(1574,1540278906820018231),(1575,9224480049372071608498),(1576,1387141674270367764),(1577,1044961021927227590),(1578,1062977070777794597),(1579,68726255165481),(1580,120960574963845),(1581,7268863942938726662278),(1582,1657381843852976176),(1583,572025876649533493),(1584,125908847091925),(1585,25692699239116721896177684),(1586,42207978913407579309047578626400501910),(1587,120960574529669),(1588,14899970193),(1589,1148545463832297679),(1590,113812205592726),(1591,1071984270166999255),(1592,1108007568822427798),(1593,125908377288852),(1594,70126147164355531113824388),(1595,70126147096801536703266948),(1596,117112082899092),(1597,140754603065534),(1598,1044962121572974728),(1599,9335178530960543547549),(1600,1761415),(1601,1108003719927685270),(1602,9445768893167844687974),(1603,1544768760739938326),(1604,70126220762173494038659208),(1605,175926021685289),(1606,13134550210372281212969),(1607,140204713124015),(1608,959381083127947397),(1609,9408875406123427233942),(1610,36875853429412795251048468),(1611,17181909223),(1612,12654849277920501211156),(1613,8560050433308336906277),(1614,1720444884026613847),(1615,14899970253),(1616,140204444664037),(1617,17114800360),(1618,7932955736241568268438),(1619,140754200477925),(1620,139102516822212),(1621,1720444884832075831),(1622,1396185707164614678),(1623,140754200355045),(1624,14899871837),(1625,8523224525002509721750),(1626,262474118076966323544475885574),(1627,117111747281044),(1628,17181671519),(1629,1396185707164639254),(1630,186922681524277),(1631,98967322140813),(1632,77380661420850670529659086),(1633,1950128461331185702),(1634,1616862088905768998),(1635,30830486412040401280090116),(1636,2576128491667288936085707345477676),(1637,140754602918096),(1638,125908847075476),(1639,120960574455955),(1640,209461126332464),(1641,125908376780947),(1642,8560329707622390735017),(1643,14765654223),(1644,981901280825409620),(1645,923324245609709713),(1646,9445872506202152935620),(1647,119860794368133),(1648,139654017433777),(1649,8523251547150365376678),(1650,2150170653798250262905154383044652),(1651,15089819494550180372486),(1652,71335183677961894102401192),(1653,59243416400319521383055493),(1654,140754199961769),(1655,1040457421293019305),(1656,1121532109115932726),(1657,1860038328989499447),(1658,77380587633858430155210914),(1659,15235457229),(1660,13134568224772870971428),(1661,38387896219722907459764274),(1662,1067480668794552456),(1663,1540340480276619286),(1664,9187523484987318648886),(1665,139104932520117),(1666,8560320698774741164228),(1667,136904768413865),(1668,1130524467044843668),(1669,828762948495548566),(1670,252559716987521837668862312452),(1671,120960573808661),(1672,950360688592978068),(1673,9224227824150620070045),(1674,1391662868097286164),(1675,12876304794493026664514),(1676,136351858475049),(1677,125908511531156),(1678,9371986446864738533545),(1679,11419185923462814046911386390732069478754884550677),(1680,1400689311288770615),(1681,4685936921015491215398),(1682,1720497661725851751),(1683,14093884489945752133694),(1684,136905774579814),(1685,262470492037476332790507159556),(1686,13208364209916566986790),(1687,1072180899670766655730818007062),(1688,122060220588179),(1689,11363649242107862130708),(1690,1153060608667254963),(1691,116558701961237),(1692,1062232346021053635623139835908),(1693,42041825401551738299404656300812058772),(1694,103915929854108),(1695,846777347407683748),(1696,8560329705974398263431),(1697,631424986976139917556459077794),(1698,15906619597),(1699,990909029970133125),(1700,10920940892388331929621),(1701,1396163717401862197),(1702,1071983720276615337),(1703,262474119257666047147430658054),(1704,1720444885033345086),(1705,9224480046622017249461),(1706,4686036001307274756144),(1707,188567720722440),(1708,136904567349432),(1709,2535571103424878000936832075251758),(1710,140754200338616),(1711,89767428043307229095829545),(1712,1071984270166507591),(1713,135254360342726),(1714,2251609940426824538008949281472556),(1715,1012738319093439253098075930628),(1716,15385134050510213890067),(1717,819750800968704151),(1718,815249400095998013),(1719,8560181060245908717704),(1720,9371945897975350673543),(1721,7342691439533838475398),(1722,1000371008844328908165869068332),(1723,74357129229043508522041494),(1724,1044949475913965713),(1725,9076653869361651949734),(1726,115465033918169381509677135),(1727,1044943978355630216),(1728,1711436586065633325),(1729,6936831700869695224794506349174788),(1730,1711436585125773371),(1731,71335072983970160288530573),(1732,56831393532348857358355310152226357268),(1733,402911936794673563889425295793762731180036),(1734,8458775002182810373307018299220034),(1735,1387164214124453908),(1737,1153061709319823535),(1738,77078245480481431733387414),(1739,74357498236005667501957255),(1740,1148557005415686198),(1741,227056332455986),(1742,7305658333200229924999),(1743,1139536058506838070),(1744,124826092322162294972129317),(1745,1107989974287311011),(1746,1148557008704356527),(1747,76473302878739515617616004),(1748,224308828561485),(1749,855785096552456327),(1750,38085074455495893152489538),(1751,14905446627756328017964),(1752,8744783632613338488980),(1753,981897982156128310),(1754,1135026966690889852),(1755,138553096544380),(1756,139652608172158),(1757,1035947774888738918),(1759,981897982156013608),(1760,13134568226422474448932),(1761,1148522920823586978),(1762,9445872513898734297293),(1763,819754093932625941),(1764,12617964804666367746055),(1765,1040457421158686884),(1766,1819512527668027438),(1767,1135006070466060309),(1770,13134550211474074664996),(1771,70124486727690471777304711),(1772,17181687953),(1773,14631444643),(1774,1026919677798555669),(1777,1062975419295539364),(1778,1148519072331612183),(1779,311998672742916423160309596226),(1780,14027227188),(1781,105015642783906),(1782,76472675441733133644497041),(1783,9187307307807158878372),(1784,7305698876042572267655),(1785,119860593524892),(1786,136354073288849),(1787,1932095923027591238),(1788,56494218272293881969218881507607855110),(1789,1387164214124494893),(1791,175926021685295),(1792,17614319690375003757757909580850020358),(1793,8523224525002711048342),(1794,1076486769678467226),(1795,1842018981268070406),(1796,37480611536681379444596802),(1797,1720444884831682607),(1798,126034354081518715711144013),(1799,9334881263145614286996),(1800,4259959615288764853431135058626859250496323637),(1801,13577375654783513657391),(1802,1387143323403452436),(1803,7464194160628135123715220610007044),(1804,9335097462319832473769),(1805,136351724003460),(1806,140204444156073),(1807,623991905946860888497117528197),(1808,101717107875892),(1809,1661896990164557884),(1814,1117014217448849565)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753178,get4 s2753178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120c27484130f8d 0x12d425c8c05145e 0x18442be83170d8e 0x219446188b1118a) (w 0x2aba602c1b7082e 0xa640cf815d0eb2 0x105c05e80c1018e 0x1bc0528772833f)) (q (w 0xd3c1ce868300d6 0x28bc62387070696 0xdac1b8836d033e 0x180427a86110b3a) (w 0x21b4431886f141a 0x159460281b70382 0x176c4948677082e 0x20c70e8b1f12fe))) (q (q (w 0x674155419f826e 0x15f4150419d86e2 0x30645d142a18c22 0x1942300c61904ca) (w 0x246430cc2a50b96 0x1d8c3ac8a0d8de6 0x223425c84b7186a 0x3ac20b83170c02)) (q (w 0x1fbc51b82231833 0xa5c0ae859d0542 0x105c05e82690532 0x93466442a189ea) (w 0x257c6aa86370336 0x364618b84170c22 0x208c3f7811d0f9d 0x2acc14c82ed1b22)))) (q (q (q (w 0x1804075888d0bb6 0x105c27a859d062e 0xaa45db8af8823b 0x4740ae8c190336) (w 0x167427a80eb062e 0x19dc4bf85db0542 0x1d4425e411d9252 0x1d6447b88e11ace)) (q (w 0x31c14c815d155e 0x3ac20b80bd0182 0x1ac6eb42a18afa 0x28dc06680d30eaa) (w 0x209c2ed8ab30532 0x10d41b68de6897b 0x23dc4d28c4d11c2 0x57455787590ec2))) (q (q (w 0x15f415087f1097a 0x159420b811d11ae 0x19dc4bf85db1c3a 0x359a08ec0eb1252) (w 0x1cec0718d89018e 0x1bcc35689411b1a 0x1ebc3d387a90d8e 0x22ec45c8b8f062e)) (q (w 0x30140cf80eb023a 0x2c7c49485db0cee 0x6dc20b897f1c3a 0x38a08ec083026e) (w 0x67e3438d390de2 0x121421883e30ae9 0x15f40758417090e 0x48612981208543))))) (q (q (q (q (w 0x51225ec7391acd 0xf246234575821a 0xd5c5644751869a 0x2acc28c87618a2e) (w 0x5ec2b2897f0bae 0x16840cd852c971f 0x30662c18d5a980b 0x356e31c86350c26)) (q (w 0x47608e8b8f0105 0x4746c8c6771251 0x129c00a40838106 0x2674219411d892e) (w 0x26942e38a84933b 0x2a162be8433133a 0x1ee2658c4171962 0xd2c1d08dbd80e2))) (q (q (w 0x21542b28de91962 0x1cec7038d889963 0x1ea435689411b1a 0x6746a887af0f4e) (w 0x32c4426877d109e 0x216418b86c7096a 0x21540db84171c3a 0x20c42180eb10ae)) (q (w 0x20c42a8d91026e 0x10dc00e8a508107 0x381c0cf834f133e 0x121c38383ad0d32) (w 0x105c075819d09ea 0x246451485aa8d33 0x267439585890b0e 0x162630884f50866)))) (q (q (q (w 0xeb434d8e07033d 0x1a642c4834d069e 0x67444684b70972 0x67620b831701d6) (w 0x2f3411585871991 0xaa4328863116e2 0x269437989190f3e 0x184418b87350e56)) (q (w 0x13b420987cc8457 0x162631486790b0f 0xa6c2f08db116fd 0x30840ae8b888b57) (w 0x2f406080c70b56 0x1a661de8483082e 0x1a6421b88010ea1 0x3ac20b87ed0da2))) (q (q (w 0x2b9a34cc8d3116e 0x167470683c90782 0x24449c86990da2 0x105c241858911a6) (w 0x12e425a864b036e 0x3ac18b888d096e 0xb2c45b813710d6 0x23340b745898106)) (q (w 0x347c1d686ff0d72 0x10d421d834d0f42 0x8ac2be8a85143a 0x12e420b8611033a) (w 0x3ac18b888d096e 0x11c5978d4e82df 0xaa41528c4d0b9e 0x1cc437988f70ebe)))))) (q (q (q (q (q (w 0x105c21987350e56 0x1fc2d5419d81d6 0xf4086888902f2 0x2f4703812f0252) (w 0x273c084422b8952 0x1bc435688f70877 0x34e40cf87350e56 0xeb434d822b086a)) (q (w 0x70420b834d069e 0x28320cfc8b701d6 0x67439a872b0b3a 0x234c048819f0866) (w 0x12dc2c487ed02de 0x105c18b888d0972 0x21ac0e080eb036e 0x20c16588b7026e))) (q (q (w 0x5be08887988123 0x10dc39583e319e5 0x23842e78c86833b 0x3ac20b83e30542) (w 0x67e24284870afa 0x19ea0cec4170339 0x42415480e3007e 0x33cc3a086a50de6)) (q (w 0xf8c01fc0eb11c2 0x105c0cf819d069e 0x67624284870afa 0x17142e083e516f1) (w 0x238439e877b0666 0x121c242819d07c6 0x6762be80eb082e 0x23341548b371899)))) (q (q (q (w 0x1e5437f86f311ee 0xf8c1d488910f42 0x241c50e419f81d6 0x33cc3a087950de6) (w 0x67a150c0eb11c2 0x67e2be84170182 0x67c5198bc91461 0xd342be80eb0542)) (q (w 0x67e20b8a85069e 0x7fc2e78bf91459 0x11c51b8b35054e 0x7044608cc7176a) (w 0x101456e4589903e 0x1a1439486d3049a 0x31342c4828b1ace 0x1bcc47b89af0eba))) (q (q (w 0x22443d087950f36 0x3ac1f183a908ea 0xd3c1a6857d0fda 0xc541888417150a) (w 0x6dc0ce819f099e 0x235409b886b0382 0x17022c4c0830596 0xcbc4ba85c507ca)) (q (w 0x287431c861305ee 0x1ce439e87970ef6 0x304517467b8afa 0x23841f1858908ea) (w 0x67c18883150cf6 0x15f40ce8a85069a 0x70407581b7082e 0x4dc04182cb10d6))))) (q (q (q (q (w 0x19cc4df87ec833b 0x674469819f8c36 0xb2c45b809111aa 0x192c34f40918106) (w 0xd5c51d8798833b 0xf7c28b851d0bc6 0x23541f1874d0af6 0x120c0ce886a87c7)) (q (w 0x6dc20b856307c6 0xb2c43587ed02f6 0x67624284870906 0xcdc122884703bd) (w 0x7c21b43e38382 0xa6c05e803f0212 0x63c12e83e305da 0x70420b82a9054a))) (q (q (w 0x1d0435686f30dfe 0x3ac47087391282 0x28dc54d8b34807f 0x1f34423841311f6) (w 0x11d605e881f0382 0x13cc2bd8c030b89 0x335428c851d1182 0xccc00f834b0e0a)) (q (w 0xfc23a8109086e 0x25043b5877b0ac6 0x1ce439e88d50d5a 0x67447086c70e82) (w 0x105c2418487090a 0x5ec27e80eb036e 0x676165886b0fda 0xf1e21983c70c61)))) (q (q (q (w 0xf8a23ac7350f42 0xa940c7825d1ada 0x162637f86f30552 0x1e84219834b17c5) (w 0x158c0bd85890e6a 0xbc59a869e8b13 0x104c04386b104a2 0xaa40c787cd03be)) (q (w 0x34c5c888e51112 0x162405e828f019a 0x3ac40f81c1082e 0xb2c3f6817b09fa) (w 0x9bc358402f8ac6 0x23ec51b8b350536 0x7043e688470826 0x23542c4c0bd103e))) (q (q (w 0x1e7c62e8d5a8cf7 0x269419883330ef6 0x105c33d84350e62 0x19ec2c4892a8cf7) (w 0xc5c188831511aa 0x3ac0db819d005e 0xb2c43587ed02f6 0x4bc12888ee805f)) (q (w 0x222447281a903be 0x293428c81fd06be 0xa6c2f2826d04de 0x2f43f683070952) (w 0x158c0bd881f0382 0x1dec19a83e2833b 0x1cd4398818f0dfe 0x105c5c884370552))))))) (q (q (q (q (q (q (w 0x12e436883c501d6 0x13f4183893111aa 0x120c2b188d302f6 0x234c0ce87ed08d6) (w 0x166c6b088c087c7 0x24643288901189a 0x1cac0c785cb11ee 0x2e4421a82a9054a)) (q (w 0x24c446a80eb082e 0x1fb427e83070952 0x5ec0ce803f07c6 0x235201fc56311a6) (w 0x234c01f8317033e 0xf8e2d9866e807f 0x21ac048802f007d 0x20c09b81b70596))) (q (q (w 0x133c3638858805f 0x1ee420984e9096a 0xbc25a8cb0807f 0x4dc01f88428107) (w 0xa82048c483005e 0xbc09b88430106 0x20e017884d0122 0x1d64379857b16c5)) (q (w 0x22346798741122a 0x2052048c0eb11c2 0x139c2ea82a1881a 0x24425a85650c0a) (w 0x213409b88430862 0x215404188570cee 0x311a048c483005e 0x12e425b84f51272)))) (q (q (q (w 0x2164427857b111a 0x17542f585ed0c82 0x120c04885650c0a 0x210c07581b7082e) (w 0x215c33b884d026e 0x24601788550106 0x17ac42c8cb91119 0x12a42b285898c0a)) (q (w 0x215433b80eb148a 0x1ee42548a028cf7 0x24ac25a86998fb2 0x215c33b80910cf6) (w 0x4dc42180eb0106 0x1812041c02f10aa 0x17ac33a80918aca 0x20c18b88590cf7))) (q (q (w 0xbc42a81371086 0xfe241803e8107 0x1a6e18b8ca310b1 0x19dc24180eb0b11) (w 0x20c2b0803f10ae 0xbc42a81371086 0x17ac30d8aa68b13 0x1624187831710b2)) (q (w 0x210c01f88570cee 0xfe0178855026e 0x19440238529198d 0x14a647b8919189a) (w 0x14a43ca872b078d 0x31c23a86f30552 0x12dc25c84170182 0xf1e30880eb111a))))) (q (q (q (q (w 0x104c0388bf11899 0x10d439587b911ee 0x13aa1e3c417078e 0x19dc34c44758952) (w 0x223425a83c710ae 0x3ac0db8ca310b2 0x158427e81371086 0xfc01788550106)) (q (w 0x210c04185610d36 0xbe0178855026e 0x195a01fc3711555 0x1cf44ff876b0f5a) (w 0xdb425c85a908a6 0x4de2538e2c8107 0xf1e26084cb0f31 0x1b6c21b827d0a15))) (q (q (w 0x266a13ec94111d6 0x359c3f9452982da 0x18ac47082630972 0x311c39c872b02da) (w 0x105c13e8437133e 0x9f606484f50c22 0x1e5c143850514d5 0xbd43a087390d22)) (q (w 0x12e40208d4e8b13 0x1ce408488e108ae 0x2dca020c4170d4e 0x363c0b687910632) (w 0x1e9c39a8691050e 0x18ae21b89b70df6 0x23841f48de70dc1 0x1e7447b877b08ae)))) (q (q (q (w 0x15f420b8a7b0f2a 0x195e017888705ea 0x115c47083e91bcd 0x1b7437188f70ef6) (w 0x32437086998506 0xbd444386570b96 0x195e20b802f0afa 0xa0c435825d1bc9)) (q (w 0x1e8434880c901d6 0x133c49e469b85ea 0x3ac43585f70652 0x38434d8a6b0c1e) (w 0x192c2be802f0cae 0x30c0658e168caf 0xa0c22b84f5008e 0x23dc3c0877b054e))) (q (q (w 0x1e543ce86f30d22 0x15f420b8a7b0f42 0xfa4672469b84be 0xa946fd845711c2) (w 0x1a4447b87770d3f 0x1d8c3ac88eb0de6 0x105c5d78507090e 0x184c2e3825f0afa)) (q (w 0x1a7a358c2f50d36 0x1bcc34888f70ef6 0x105c3d087950f3a 0xfa43a6469f84be) (w 0x23dc3bd845711c2 0xa0c36e86e30d73 0xd3434f83ab0862 0x105c34d86130d62)))))) (q (q (q (q (q (w 0xeae12f857d05ea 0x105c3ca86b90f39 0x29ac2e586988d3f 0x32417a84170d3e) (w 0xbc3708485090e 0xeb42d385c08d33 0x5ac3c8889b0492 0x1b9c348877b02da)) (q (w 0x169e07487a10f3a 0x1a0c12682491459 0x166c1a7877b0b82 0xa0c3378c470dc6) (w 0x36142e5860f0b8e 0xca426785a714d6 0x121434c80e501d2 0x32437085f7090e))) (q (q (w 0x221c13c8417059e 0x192c2be802f05ea 0x234c45b86790cae 0x1ac61248e128caf) (w 0x33244ba836f08a5 0xa0c13086b10f22 0x26dc13e804086df 0x121420b86110c6e)) (q (w 0x23846b386ce84fb 0x343235cc4170082 0x1b3e4ed80a701de 0x1a7a3a8c0c9005d) (w 0x12141a7836f0b4e 0x28bc31b84371b1e 0x25243bd8cbd0ea2 0x1e6c3ce869111ee)))) (q (q (q (w 0x105c53d87a10f2a 0x1a7e017857d05ea 0x1aec46283e90085 0x26bc3bd89a30e0e) (w 0xd3c43786830006 0x39407486dd0dc6 0xa0c62380e101d6 0x223c06486e10d32)) (q (w 0x1a7c2e585c70c22 0x19d40e084170afa 0x1a6a021c02f05ea 0x32c6e3825f0d9e) (w 0x6dc13c81c10186 0x1dec35887a10de6 0xbd43088a7b0f3a 0xdba34fc57d005e))) (q (q (w 0x1b9c6c7848502da 0x1dec34f868d0c6e 0x1e543ce869111ee 0x105c3088a7b0f42) (w 0x15f40db802f05ea 0x21bc07583aa8d3f 0x10c16481b70d3e 0x301a021c675005e)) (q (w 0xeae0d787df159a 0xe741d083ef0711 0x1e7e54689008d9f 0x96a3f9c9730cad) (w 0x368439548018b36 0x30da477c437133e 0x1ae2483c4b906da 0xcd421a46b991ee))))) (q (q (q (q (w 0x26444a0877b11e6 0x352c44686eb0dde 0x21b418b80eb066b 0xbc20b80c90fe6) (w 0x19d402188d71116 0x32419a47f38cae 0xb24436831701d6 0x10c44588d70fe6)) (q (w 0x195c33a802f082e 0x25d434888f08087 0x20c0ff82490f5e 0xc3c6f585ff1aa2) (w 0x121424382f5082e 0x16f453543358dc2 0x1e8432883370fe7 0x264434889190df6))) (q (q (w 0x377414189158dba 0x25cc431825f062e 0x184401782f504f2 0x352a49ec6751176) (w 0x266e18b80eb1722 0x24f416488631bba 0x10c45c88791176 0x195c33a802f04f2)) (q (w 0x5f41af851c8087 0x24f670d86578ac6 0x38444386990af6 0x441ab839a933b) (w 0x222447280550126 0xe245da872e80ab 0xe6c52e83fb0b22 0x14037835f0cae)))) (q (q (q (w 0x158c40f81c100aa 0x50c0868111028e 0x1e6202ac4cf0652 0x1542038093881a) (w 0xca426781430222 0x1fb433c864b133a 0x15646980430896 0x8637f86910041)) (q (w 0xa0c0a9828b19cd 0x23243b589ff0dae 0x12dc4c88d8d0db6 0x1bac37786f10972) (w 0x184418b82a5111a 0x54e12f82f5082e 0xa2e22b8dad11c1 0x23dc35589a51b11))) (q (q (w 0x23cc4cec6dd0dca 0x221c4dfc0c91347 0x15443580eb05ea 0x10c27e802f11a6) (w 0x10dc50f8a6a80ab 0x146428b834b0af6 0x28363538108939f 0x287e012801d136e)) (q (w 0x287c6b387051931 0x21942ce8907075a 0x98c0ae89cf09f2 0x121414182870b9e) (w 0x371c370899d090e 0x105c3088a3182a6 0xbd42b084fd04f2 0x28ce0db80e1005e)))))))) (q (q (q (q (q (q (q (w 0x6dc51989bf10dd 0x158427e80e11a0e 0x281a4dfc02f05ea 0x105c5184a339bd6) (w 0x6dc17a84fd04f2 0xd0438c4a318c22 0x29c077802119ce 0x30c6e3825f062e)) (q (w 0x6dc17a8279082e 0x1bec50c40c38c22 0x844c887a10f5e 0xc5c07780ed0506) (w 0x8630882f504be 0x8fc1208adb08a5 0x1b74558836b11ee 0x744143853f0a86))) (q (q (w 0x13e458f89cf02ba 0xbd42b084170bda 0x1e8470888be81df 0x264434889190df6) (w 0x944db43418dba 0x1c1c3b38a198d06 0x291622884b90a56 0xdb43d38a190e0d)) (q (w 0x173c5228579117e 0x16741a08283050e 0x121c24280ef10ca 0x8437080e501d2) (w 0x105c3088a310186 0xbd42b084fd0382 0x268a010c1b7005e 0x21bc061c0c901d6)))) (q (q (q (w 0x26fc59081b70042 0x10c27e802f05ea 0x1ada077c0550cea 0x266c43649a38632) (w 0x222c46b80c91642 0xbc02a867501de 0x1462021c04309fa 0x13fc31940558bae)) (q (w 0x26443cb86db0502 0xae433088fe81df 0x13fe2ad81af1966 0xa9a330c231037d) (w 0x3e43a948ff831e 0x155c644499b81e6 0x23cc34d899c9433 0x12144ba469b8192))) (q (q (w 0x15843054a31890e 0xa9407786ea94a3 0x184417a841702a6 0xdba077c31704be) (w 0x1624348877b02d6 0x9f43d0879d0dce 0xbd420b857d14f6 0x121424386110192)) (q (w 0x1e5c35c41538dc2 0x15ec1318a6b0f2a 0x22dc4ce86570506 0x21ac70d801902a6) (w 0xbd444380e101de 0x121424386110192 0x54a077c02f0dc2 0x29ec2d386e7143e))))) (q (q (q (q (w 0x184406482f50afa 0x54e3708485090e 0xb0a13ec5d7139d 0x6bc68e836f864a) (w 0x63c01f86828b13 0xcd448382c30e0e 0x9f42c488c10b3a 0x287c12e85cf04c6)) (q (w 0x2674143828302ba 0x32417a881f110e 0x235401786e10c22 0x222201fc8b7082e) (w 0xe0413989cf02fa 0x17ec67784f90b12 0x169e2b188d50c22 0x29140c78c31121d))) (q (q (w 0x9742e7827d0586 0xd04143828302ba 0x169c460859d066a 0x221c01f80e501d2) (w 0x184406482f5103e 0x1b842428487082e 0x22dc2b1802f11aa 0x21ac075869a807f)) (q (w 0x18440778153007e 0xbc17a888711aa 0x120c2678586807f 0x234c021803f0dc2) (w 0xbb4479403f805e 0xfc0218cec81df 0x3ac49d886e82a7 0x15f437086990906)))) (q (q (q (w 0xbc0db80430d3e 0x21bc4df802084fb 0x30c43185611946 0xbd40db803f04fa) (w 0x1f3a010c153005e 0xc5c44684b51bb2 0x328c46b40c381d6 0x33b443685650186)) (q (w 0x8601f80430042 0xfe1b8836d1a55 0x2002021cab10fbd 0x9421b40c386d6) (w 0x26444a082850e8e 0x9f640088c082a7 0x250421b89390869 0xd061a68e00866b))) (q (q (w 0x10dc21a802506a5 0x1bac4c88941050a 0x169e12f8417054a 0x7f2294c34f0a51) (w 0x238232bc25304a2 0x2a40014699990e 0x8a403286970d5e 0x318c39a82ef0d22)) (q (w 0xd3c48440a9886e 0x1a9c08480a9069a 0x18aa054c0c9066a 0x18ae2e785cb11de) (w 0x1ac234dc2630682 0x1a0c1d68a2d0afe 0xbbc34882290d0e 0x10dc631873505e6)))))) (q (q (q (q (q (w 0x1ddc07283418682 0x105c34d83350152 0x32401086290382 0x37240844683805e) (w 0x1a7e07486a70e72 0x18a420b8683066a 0x12e401780c9110e 0x8433988d5096e)) (q (w 0x5c435986968d07 0x76084801d00ca 0x10dc21a800106a5 0x74353894102a6) (w 0x105c1418a4305e6 0x50a000c0c9133a 0xc3c5858e1b02de 0x24042db835706be))) (q (q (w 0x104c46088fb0736 0x17c1b587cd19de 0x23dc48c810908ae 0x235439a872b0d5a) (w 0x382421a401d8ac6 0x740b8c43700cb 0x42e5825f10d6 0x18a40e084170fda)) (q (w 0xbc25a80c9110e 0x19cc46a84b70972 0xd4e34188b70042 0x1cbc2c782530441) (w 0x1f34423841311f6 0x29da110c81f0382 0x574110439b8d0a 0xbb434887ed1486)))) (q (q (q (w 0x32421b8c630e6a 0xa0c34a8a428443 0x269403245b78192 0x105c11085b70dca) (w 0x32444386290382 0x12dc25c802f096a 0x22dc010867311aa 0x21ac07280e10d06)) (q (w 0x1622032c35301d6 0x25040b842218bf6 0x167429587670b13 0x9742e782211182) (w 0x3ac228886b00ca 0x18a420b835301c2 0x12e401780c9110e 0x8433988d5096e))) (q (q (w 0x1a7a032c683116e 0x12e425b80650b12 0x18a420b867311aa 0xbc01080c9110e) (w 0x168c3908d7480cb 0x2d5a1a9ce09091a 0xccc38f8287080a 0x185c3298a770662)) (q (w 0x10dc1a683530752 0x25043bd87ad1b1e 0x1ce439e89ff0d22 0x105c470892b0e82) (w 0xbc06480210c52 0xcd43bb83408667 0x226c3a543418d36 0x105c21b8435069e))))) (q (q (q (q (w 0xcbc2e1448d8192 0x1dec14187eb1a4e 0x1cc434888f71232 0xe8c24687350e56) (w 0x39407483410b46 0x8431480c90666 0x8ba197c417005e 0x29dc1f581a30492)) (q (w 0x363c22989e70da6 0x1a14348873b0d76 0xd3c3d787a90006 0x172c130862b0c9e) (w 0xd041d185a3065e 0x8431481c1082e 0x394075802f0192 0x33ea0d1c33301d2))) (q (q (w 0x10d46c7822d14ee 0x8b621b834f0d0a 0x1b7447b846f08a5 0xd3c44d8715045a) (w 0x32420b8437086a 0x8b630b80e901ca 0x363c114839b0ca5 0x1cd439586911232)) (q (w 0x3a407280c9045a 0x10144b6422d8c2e 0x1b4c53b82490b4a 0x5ac2c08984845f) (w 0x1a14394822f1b1e 0x984315834f1136 0xea41d2822d0b9e 0xccc07280e90346)))) (q (q (q (w 0x68e01780c9082e 0xd4c2d182f314c5 0x1eb421b83c51c12 0x267439c89ff1282) (w 0x32420b88e11256 0x309c4d18b2c845b 0x114c1b58cef1182 0x1cac47b89af1232)) (q (w 0xa0c21b82f305de 0x3240e084170b6e 0x23540d188b7005e 0x221c03280210ce6) (w 0x3ac43580e901ca 0x38241b688c0845f 0x10dc21a836b19de 0x1b9447b89a508a6))) (q (q (w 0x32444384170dba 0x16243d3432f916e 0x23042bc890f06da 0x8bc12e85cb0442) (w 0x384075886b065e 0x3243148417045a 0x23540d188b7005e 0x221c03280210ce6)) (q (w 0x23046a6886a845f 0x327448789570b36 0x211c6bf43338c2e 0xd2c1b587cd0ac6) (w 0x250439d843708a6 0x8bc19987a70f52 0x19cc46a81a3116e 0x221c01081c1082e))))))) (q (q (q (q (q (q (w 0x196032802f0192 0x12dc18b83351855 0x8be12f84170972 0xcd624a84a50f31) (w 0x169a1a0c3111b5d 0x1fb21cdc4b7062e 0x163c4a843a38952 0xfae25a85868753)) (q (w 0x68c01084a900ca 0x221c01089bd11aa 0x161a237c86b0fda 0x24f4161448d8952) (w 0xc042ea8deb034e 0x192469a86410612 0x133426187990b1a 0x21ac032881f091a))) (q (q (w 0x84254846f116e 0x26dc6fc828688df 0x1fb2246c9911282 0x1934320446f88de) (w 0x38222c3c58d06ae 0x1a44479458987ce 0x1a6419887410b4f 0x16de075825f11c2)) (q (w 0xe8e2db83a307d5 0xbc032802108de 0x8be117839a80cb 0x19dc032439b81d6) (w 0x2a3c43243eb8042 0x192237c5650e06 0x1f6a315c3eb19da 0xfac25a862b08ea)))) (q (q (q (w 0x1eb464e464d8042 0x193e470822d13fe 0x318a341c88100a9 0xc642e586b705e6) (w 0x2cb4613890f0626 0x10dc39589af1232 0x172c0a987388d2b 0x1a0c1b5857908a6)) (q (w 0x39407486950696 0x159443186050c9e 0x18ac0db89290346 0x105c237859d0c9a) (w 0x194314802f0382 0x68e3a883eb0042 0x1d4401086290735 0x68c14f81b7005e))) (q (q (w 0x68e0d1802f0b6e 0x33b443785eb0121 0x68c1f580650123 0x16dc25a84748737) (w 0x1624626462b8fe2 0x27fc21b843508e6 0x352c37586f11282 0x18ac2f58b29061e)) (q (w 0x6dc06485b7096a 0x105c0d1839b053e 0x1940108629005e 0x1a44077402187d6) (w 0x115424187410c8a 0x3be06484171256 0x1b740d1c9af0035 0x97c0b28d5f050a))))) (q (q (q (q (w 0x162650984548737 0x295a326c9970869 0x14fc29e818f06d6 0xff41ff89fc8d07) (w 0x38457f46958b62 0x23dc4d7891908aa 0x1a662af88628d2f 0x1d8c3ac86c90345)) (q (w 0x68e27a81650a12 0x10dc0e285011069 0x1a444a0810912d2 0x1ce44ff871d0d5a) (w 0x23842c4860f0e82 0x105c075825f01de 0x173c4cf40ef8192 0x1041a684368a03))) (q (q (w 0x25a43728991134a 0x26440b289688083 0x3ac6a586eb1722 0x59402046af8192) (w 0x10607580c9082e 0x25a435681c50211 0x23844ce85890e82 0x32420b80eb04be)) (q (w 0x1ace6ab88e08b13 0x1b5408482270d49 0xa9c4b4815f038a 0x2e444ce831b063a) (w 0x105c075825f0d5e 0x1020e2c5890192 0x422020c0c90736 0x12dc020422794aa)))) (q (q (q (w 0x36ca020c1c501de 0x1d7c37440ef8986 0xe6e39a87310d22 0x1a44475857b0dd1) (w 0x120c3a087390c92 0x162620b892b08aa 0x1ba2357c10d11c5 0x23ac3d6843713d2)) (q (w 0x18c03086911282 0x1acc3a0873913fe 0x1ae6064841708aa 0x1d0435dc691050d) (w 0x5942c488e105da 0xc141d489ee8b13 0x28e21d4cb290656 0x29240fe46e78cda))) (q (q (w 0x1ca610b809e8e3b 0x8a23a5c503086d 0xd3c28080cb1a2a 0x369c28c40cb8196) (w 0x61428c42298a2a 0x15c2a1475186be 0x20062d7853e8fd7 0x22061af817d1b95)) (q (w 0x1bbc529876b0035 0x26ac374401b82ca 0x26444a088eb086a 0x226e11b8ab48dd3) (w 0x17ec16181b50e39 0x1e642048aec8e3b 0x4bc088810d00f6 0x34bc39548e38252)))))) (q (q (q (q (q (w 0xa1a477c4350e6a 0x1ce434889b70a06 0x74c40049098e82 0x19120e9c5f303fa) (w 0x37ac38e449d893a 0x44404087988e3b 0xa12040c129025e 0x344c0fe4801949e)) (q (w 0xc5c00d89f69273 0x25462a68dc0927b 0x190c371857b0ebe 0x52a4c2c165050e) (w 0x27dc5ff8b4d0622 0x1cd40af81630de6 0x97c20b84350c9a 0x63c061414b832e))) (q (q (w 0xc8e1918dc28187 0x37aa4cbc4a91261 0x233c6c549a380f2 0x33e24d5c8c5111e) (w 0x173c4d58bbd0af6 0x594143864d05de 0x16fc398875f0d92 0x26fe21a87350d22)) (q (w 0x98c4df85510195 0x2724dfc1650c9a 0x4142c449cf8812 0xbb435d458994ce) (w 0x59421a89bf0e6a 0x26fe3bb85c08d77 0x15445de857b0735 0x59414382ed0fe2)))) (q (q (q (w 0x13c24f3c7350d22 0x191430e89e99b72 0x160434749f78952 0x98c1308a0512a2) (w 0x183c3c08a530ebe 0xa1c4c286dd0dc6 0x267c1a789f705da 0x231444788cf09ea)) (q (w 0x105c64b855102ca 0xebc2678cc08f03 0x12a43c0861b102a 0x24ec45d4781992e) (w 0x10123c0c4a90f02 0xf042d186bf0e3e 0x28142e081a5086a 0x1a7c1cd8e1310d2))) (q (q (w 0x1ba42bd86c30eee 0x154412784170c92 0x73c2c48434834b 0x1b94529877b134a) (w 0x69417682870dc6 0x93c31484170082 0x22f443e81650aa2 0x1ba42bd89be8083)) (q (w 0xfa0d2c5510c92 0x98c3fd8c9d1702 0x32544d789190ebe 0xa1c30786dd0dc6) (w 0xd340d282ed130a 0x16744cf833b069e 0x93c0b2841709ea 0x12a402081a58aa2))))) (q (q (q (q (w 0x130c55140418f02 0x10423a8c171582 0x16e452f4041992e 0x120c49887f08b13) (w 0x9840ff89aa8b73 0x32541858a5304c6 0x183c30d861f0dc6 0x16e41768985050e)) (q (w 0xd3c0b287e709ea 0x325c35d89e7086e 0x52c6cf45b9882e 0x16220a5c8791166) (w 0x205469e83af19ea 0x17ac0a584831262 0x204445888bb0c36 0x1f9a0a5cc970b72))) (q (q (w 0x16045028c8d0d1e 0x984364875f0ad6 0x1cd4398839b04c6 0x59421a864d0196) (w 0x6943f340cb8aa2 0x1f9420b80cb0906 0x106020814b192e 0x102065cabd155d)) (q (w 0x130c6df40418192 0x12a423a8ac1128a 0x1e22020c0410fae 0x2d8406f414b9bd6) (w 0x87c09580ad0222 0x2812056c5930426 0xafc3d7818f0d92 0x1a6a0d2c5e1173e)))) (q (q (q (w 0x10d432689410d3e 0xe6e25b84b9082e 0x1b443bb88eb1711 0x12e425b839b14ce) (w 0x1a146e6439b8c52 0x72c19b85898322 0x294c37d8a090ee2 0x1b8c4c888f911ee)) (q (w 0x14a418b82850dba 0x72e0b2841704be 0x190a020c6770081 0x161c2c683d118aa) (w 0x161e2f88ca68a53 0x191c2c78deb1271 0x163425886408b1f 0x3a403086b28b73))) (q (q (w 0x11c433f87388c87 0x394495822d08aa 0x17c4166422d84c6 0x1060208ca71aba) (w 0x8b2238c6ed184d 0x162a116c629082e 0xf0e16e85c10786 0xb32020c6770081)) (q (w 0x12a43ec458b853e 0x13ac560890a8c93 0x173c66146498c92 0x193632a8b110f5e) (w 0x10633b80410c91 0x1a443bd85bf0785 0xf0e12787350e62 0x5c21b7c1b506dd))))))))) (q (q (q (q (q (q (q (q (w 0xf0e25c84b70786 0x2ad22dfcc9d02e1 0x167c6b2467f8b5e 0x1ace03d83dc8d37) (w 0x16341ab84b1081e 0x26f41d1886a8963 0x235442a83a38ce6 0x2b45bf46bb8082)) (q (w 0x6941848079025e 0xe6c35c80e10296 0x594127842f0952 0x1f343f685fb0aa2) (w 0x72c435881f05a6 0x231c443824f0aa2 0x10442a86bb107a 0x37e08680de815b))) (q (q (w 0x60c10b812f0256 0x9520d2c309149a 0x52c70d8b5f1136 0x1f342548413034a) (w 0xb4c0e2886b0fda 0x207c44388c7085e 0x13e442a883d0d76 0x10405688b70aaa)) (q (w 0x1a146e68286815b 0x1ae434b80e50dba 0x16743b281930332 0x13d44cf834f049e) (w 0xe6c0b2854f082e 0x221c0e5886b05a6 0x21541278165118e 0x2304020883d0a9e)))) (q (q (q (w 0x52e35d8041015a 0x69631484170785 0x1cac3a3806303f5 0x8b432186970d82) (w 0xb4c0e2886b034a 0x93c44388c7082e 0x167441e854f10aa 0x1aec02080ad1182)) (q (w 0x10442a80c90296 0x52e2fd836e815b 0x2e605c847f0859 0x696138875b05d6) (w 0x97c18b892d0505 0x72e2f78c1a838b 0x25da0fdc2c51c05 0x13743d242eb8a9a))) (q (q (w 0xdbe19f84188613 0x350a1cdc54b0aed 0x17f46bb43c38bee 0x11fe19e8cc68833) (w 0x2e3a27fc2c909fd 0x9a439645779b22 0xcee19d870484d3 0x1a52321c33d1a9d)) (q (w 0x15ac60c46958b5a 0x199e2b586668d2f 0x1a6a01fc33d007d 0x15343b2469b8ada) (w 0x68e2a681a28d73 0x32a300c31b0c01 0x153c0fb40cb8a96 0x1aee2eb8d3a83ef))))) (q (q (q (q (w 0x30d21d5c5fb0755 0xdbc59c46bf9702 0x144c10c8a2086df 0x178432385e7088e) (w 0x35c14e84af052e 0x307c3064513860e 0x19042ec844107a6 0x19dc30485d50942)) (q (w 0x15de16585768da3 0x1aea2c7c3010b1d 0x15741d546bb82b6 0x1ba633b8c968757) (w 0x1c165948da519e9 0xe5a396cd030081 0x261c4f4473186d6 0x1d1e33b87f10952))) (q (q (w 0x1d9625a859b16c9 0x3ac20b88d111de 0x18a46424781832e 0x2b0440a47898ce2) (w 0x1e0424186710c36 0x17ac3c48ca70a9e 0x1f5a3c0cd990ce2 0x1d1c30d8781134e)) (q (w 0x1d1e02086e90e5a 0x36ca1d4c4cf0751 0x12a44c38945029a 0x53633b87db060e) (w 0xc5c23a84b51119 0x37643d8478181d6 0x1bc44ff88e1096a 0x1e043f381970552)))) (q (q (q (w 0x1e0607583170cee 0x1e023c4c413073d 0x19320a6c14d0dd2 0x1cb40a6464d8b3a) (w 0x1f5a0a6c0410e8e 0x223425a867708ea 0x340c415831701d6 0x5363a38041029a)) (q (w 0x823a3c6c91655 0x19dc04847818a96 0x18ac42c4091829a 0x53433b85651946) (w 0x251407740918122 0x14a43ed84a908ea 0x11bc2ea854b10c6 0x219c01086770c0a))) (q (q (w 0x159420b82c91086 0x187c70c81fc81df 0x3642237c58f0bba 0x1c62077c14d01de) (w 0x8bc37985710ade 0x105c12f85b71a96 0x3ac14f81b7062e 0x14a633b8648845f)) (q (w 0xa122c7c629045e 0x1a444a081530e96 0x3ba0a9c7410e72 0x3642048c0910b1e) (w 0x53404880ef8596 0x5362af88ba8123 0x163e0d785fb18c9 0x77c095806f01bd)))))) (q (q (q (q (q (w 0x1c741098219043e 0x17742f286bb16fe 0x37e25481af0b1e 0x194c1a6861706a5) (w 0x27fc4a087ad086e 0x238449583310e72 0x9740a9421f882e 0xdac2dd84530296)) (q (w 0x152420b87df0a7e 0x1c720a9c1af0bf6 0x17742f28b7f0b26 0x130c266879902a6) (w 0x38407280e901be 0x207c443842f043e 0x2b446380650a92 0x2354314822f10d6))) (q (q (w 0x21543f682f305da 0x98c23f41538122 0x1a7c22b80a9043f 0x1cac4a0801911ee) (w 0x37c0b880e11c36 0x54c25a84b70972 0x105c21782ed0fda 0x15240e0881f110e)) (q (w 0x147c05688c700ca 0x2354314822f10d6 0x26da054c09110aa 0x195423f87a7069e) (w 0xb0c2dd830f07be 0x96c2f2859b0296 0x394074836b0fbe 0x105c470845301c2)))) (q (q (q (w 0x54e0d785fb0a3e 0x163c18085e50295 0x207c21787ed01be 0x12d446380650a92) (w 0x1a7c10f828281bf 0x5c439a89410d22 0x38470d84570032 0x54c25b84b901be)) (q (w 0x221c20b80a91212 0x2b446380650a92 0x18a4117886b0a3e 0x66048885511aa) (w 0x386c0a582730689 0x33bc4408d1d0702 0x8bc4358019116e 0x2b440f862911aa))) (q (q (w 0x21541d1809110aa 0x178416140198122 0x130c41040a98baa 0x50c04a816e81bf) (w 0x2dfc2c680df028e 0x11bc0d383250152 0x207c17687ed0952 0x172c197828282a7)) (q (w 0x12343d3890f0666 0x8b407080e902a6 0x152444384170c9e 0x231c032854b116e) (w 0x18a4117886b0b3a 0x172c000416f8122 0x3844a0801d0d3e 0x105c0a987ed02e2))))) (q (q (q (q (w 0x1942a481c1110e 0x8bc43588b7118e 0x604888d50c52 0xc940a3808b0f99) (w 0x1fb440f84a908de 0x231c032854901c2 0x18a4117886b116e 0x720a9c4b50122)) (q (w 0x1fb414181710b96 0x12e40008153133a 0x21ac0b784b5096e 0x105c31488d5045e) (w 0x1942a588b7110e 0x23041d18091118e 0x24442a80ad0032 0x96c1fa85ba8003))) (q (q (w 0x6c402e8df1073e 0x17c5f840198702 0x168c2ce847e803b 0x37c70d814880bb) (w 0x1e403d81171bd6 0x22240348087013a 0x2e74066841301a6 0x440f87ed0f9a)) (q (w 0x54e04884fd10d6 0x386c182817915bd 0x23040fd8acd0756 0x54c03282c50a96) (w 0x21ac135881f118e 0x1cba0a9c0910002 0x13a20b7cdeb15d6 0x104c258817181be)))) (q (q (q (w 0x22dc3f687cd0952 0x22320a9c09102a6 0x54c46a80eb062e 0x12a463441538122) (w 0x54c25a87ed0f9a 0x101c00541538122 0x65423f41fb881a 0x2edc297421f88ae)) (q (w 0x13742d68b0a845b 0x40cf8152845f 0x4440a140018122 0x24644c888008123) (w 0x54e0b286c30d82 0x11520cfc4cb1829 0x38344ff803f096e 0xaac15486eb0de2))) (q (q (w 0x295a01fc1970a9a 0xaae075880f0b9e 0xcbe0cb8be70fed 0xcce26e832b07c5) (w 0x303a1a7c08d139d 0xd4e27c85530b5a 0x12a41838b231715 0x1cb43ed43a38cee)) (q (w 0x405e80410746 0x1f9401f87e68757 0x31c06080eb0fd2 0xc5c3eb86e9082e) (w 0x2f41d183ab0fe2 0x329a01fc0410002 0xe8e33b89a70baa 0xeae1d18d030fb5))))))) (q (q (q (q (q (q (w 0xf8e5ae85b11819 0x35221fac40b09d9 0x1bbc127854f14a6 0x1ba43f381970552) (w 0x1fc43eb80eb062e 0x10400083ab0746 0x1d9422a403f807e 0x1bc43b589ff0a82)) (q (w 0x1f9c0cb8a610dde 0x19dc20b80eb0fca 0x269c37485eb0c36 0x1f5c57a87db0c36) (w 0xe8e30d89a70faa 0x186c4d387d50751 0xfc2f586770746 0x1b9c5bf403f8082))) (q (q (w 0xc1c254862d025e 0x2b400080bd0083 0x1e621d1c03f0fda 0x1f3425888e311d2) (w 0x43c44481fd05c6 0x207c0948111021a 0x6040c283070952 0x2f43f6830716ee)) (q (w 0x2b401f83a30002 0x2b65458900807f 0x24d2117c379045d 0x32432443a38bd6) (w 0xfc07786770002 0x4064885481df 0x92436a43a981de 0x7442a143ab849a)))) (q (q (q (w 0x17743cc85ab06f2 0x2dfc46083bd0baa 0x8ac316854b075a 0x1524443819d116e) (w 0x223425b84b900ca 0x4a4088831701d6 0x21ac46380bd0952 0xc1c4cb88d5058a)) (q (w 0x401f83a90fda 0x2f4707406581de 0x1941d4803f0002 0x13aa000c0ef0fda) (w 0x335a01fc4950986 0xe041a24065880e 0x67615083a081df 0x338c2f2827103a5))) (q (q (w 0x34720e9c1af0642 0x5b43c8422b847e 0x2ec2150cd8f050e 0x1ba445b43a99322) (w 0xe7c39d8cfe88df 0x25b432a84030f52 0x163c2d28cb48b1f 0xbcc1988153140a)) (q (w 0xbce2a8824f05de 0x11544a6841f00b9 0x1b7447b891908b2 0x41403182f3050e) (w 0x1760b2805f00c2 0x1b0c0a989911c29 0x594127805d039e 0x104c27484b50aa2))))) (q (q (q (q (w 0x227446a87cd0942 0x428f86e9118e 0x186374889c80bb 0x17623789bd00b9) (w 0x20f40a9c6770c09 0x1740a9885485e7 0x95202ec5fb05e6 0xf745668aed0b26)) (q (w 0x2d4403d85e7084a 0x13a43f680df06aa 0x22743e684130942 0x174000855905a6) (w 0x95630e881480bb 0x217c179c2cd0da1 0x176000805d10d6 0x86431e80351825))) (q (q (w 0x278430285150452 0x17b427c806106b6 0x18602e80010aa6 0x278411480351839) (w 0x8a627c855506b6 0x2272198c40b09d1 0x17403080010452 0x33c212898880bb)) (q (w 0x3e40348d9c80c3 0x112220fc1b90702 0xd9c534846f806a 0x5640ab82be8b1f) (w 0x4c466f809c8b27 0x2340a341318222 0x27822d8c4cd0b57 0x1c0a2dbc4f90aaa)))) (q (q (q (w 0x8cc0fe45e18ab6 0x178633b85e08c57 0x177c30e8b510f31 0x2d4452e830a8c93) (w 0x17942f382710fbe 0x190410e8deb0586 0x17ec4a286490c8a 0x12842f0881f035e)) (q (w 0x2204037819c84e3 0x251470d864906ba 0x227425085e104e2 0x6762ae80010bc2) (w 0x35444488e50031 0x1943248b7f0c5a 0x12842f081c114f2 0x1f7c62c80ee84e3))) (q (q (w 0x3be2f285e704e6 0x3bc11082710fd9 0x8862f0881f0942 0xe8421183790125) (w 0xd740378c59073a 0x227425082211c36 0x2eb2110c0010bc2 0xc2e670827183d6)) (q (w 0x1fb2110c6730441 0x52e40f814b0602 0x178c69e8bf70a7d 0x1bc62c80d50742) (w 0x3e470d878f06ba 0x6bc2fd80ef0296 0x8842f084a1103e 0x42f08673113a)))))) (q (q (q (q (q (w 0x191c0198d0881df 0x128406a862d025e 0x6742ae80ee8297 0x17b42ad815281df) (w 0x174077886b033b 0x13e40be8a6880bb 0x128425487e081df 0x10e021853e8443)) (q (w 0x10a2f0ca5904b5 0x6bc2fd815b03e6 0x8ae1158d4c8087 0xa82098c0770261) (w 0x133c38242a19b9a 0x18b630d85f30ce6 0x157407c806b0031 0x1906110862c8033))) (q (q (w 0x192642c80010ff2 0xd6c327c4130741 0x1a7e06787848ca7 0x2eac08787ff0b2d) (w 0x165e129825103fa 0x6c444480cf14d9 0x5740a5859703b6 0x1fb4141828505da)) (q (w 0x155c40f82cf0f9a 0x54a0a5c4a10ab6 0x2a7446a41db8bda 0x23522cbc55b0aae) (w 0x76c316c81f0c5a 0x76e00082210b2e 0x13a41d0835501bd 0x22743e6814b0826)))) (q (q (q (w 0x1bac4c886e90442 0x97c14f80011976 0x174075810900be 0x32ec0ed414b83b6) (w 0x3ac0a586a511f2 0x67442a414b80ba 0x34cc45b414b8296 0x97c37589910452)) (q (w 0x67641e8001113a 0x22742508cbb0c59 0x1ba4075819d0002 0xbca0cec14b00ba) (w 0x44248855053e 0x17602e814b033a 0x20ba0a5c671192d 0x244a0cec4a1199a))) (q (q (w 0x12bc4c484491036 0x4400a834283b7 0x8a61b383610776 0x157402180190f1d) (w 0xcf419f84528033 0x192c05e80188087 0x3334405878e8033 0x643fe82cf05e7)) (q (w 0x402e8221017a 0x6e407c89b28033 0x21ac40f878f1626 0x17405e801905a6) (w 0xbca00cc001113a 0x22743f684af103e 0x6542c442f38002 0x294c13f8107038e))))) (q (q (q (q (w 0x32ec12786ef1796 0x2f417988c7107a 0x31414f81b701d6 0x1741678855017e) (w 0xd1200cc019053e 0xd5421284230776 0x110c1bc838106ba 0x41e2ac839f0742)) (q (w 0x150c56c8157068d 0xb41c785e3084a 0x156408384430892 0xb3455b402d8bda) (w 0x71e37688e6820f 0x336200cc6e90031 0x365c1a3427f893a 0xd742f184250716))) (q (q (w 0x17b42248443005a 0x19cc0ce42cf8ab2 0x33340ed42f38fe2 0x520edc673095e) (w 0x76c46a433d9386 0x17405e801905e6 0x202432088a083b7 0x76e00c800103b6)) (q (w 0x209c3f884af059d 0x6402e80bd03b6 0x1a0c1f18bf6859f 0x10542f1842306aa) (w 0x156c01689890892 0x97c07584af0bda 0x2f40ed85ed020e 0xb3c437805d0fe2)))) (q (q (q (w 0x13745b2405d8032 0x52c02e41078b5a 0x151413f405d83b6 0x20246c981070602) (w 0x22843f086710c36 0x76c00c800100ba 0x17400c864880bb 0x12dc20e84548033)) (q (w 0x52e043809c820f 0x76e1e583f30021 0x9fe0e786df050d 0x80a167c92d1039) (w 0x98c5be4203935e 0x108c22042f3850e 0xaea1e5c499067f 0x17a21f1c5d90bce))) (q (q (w 0x5640ad83bb0846 0xd1c06d8446882b 0xeec00a800b0022 0x33c2223c58d0452) (w 0x1734116449d8be2 0x150a116ca57054e 0x1744116454591fe 0x177c220422d8556)) (q (w 0x65c075822c8b13 0x165e20384e6845b 0x139a316c0ab01b5 0x177c6544641881a) (w 0x12842878b128c93 0x187458a83ca8a1f 0x8a42238cdc8c3b 0xeec1a346838942)))))))) (q (q (q (q (q (w 0x177c2dc80110d4b 0x1a0c654806114e2 0x20522dcc4a10452 0x12842ea85d916a2) (w 0x20541ca86488d07 0xe562508ac109e2 0x1912265c4cb09dd 0x2efc3fc45898b12)) (q (w 0x123e68b848e8c8b 0x59440e82f30f19 0x167c1b6892685e7 0x1b7e5c688ce8d77) (w 0x114c22a80450c85 0x103c2048b5c808b 0x1c0e0dc825a8dcf 0x2e4a382c59d1939))) (q (q (w 0x11442a240ed81da 0x2fc343445186d6 0x113429540c5818a 0x158c4f0444d8b9a) (w 0x173600583468a8b 0x1fc238cc4231475 0x3e4161471d81ae 0x1a140768c008e5b)) (q (w 0x3b61888341145a 0xc46074837108b1 0x15123a5cc690fa1 0x36ea2a2cc410bc6) (w 0x8240f447658986 0x17642ae8a3c8f1b 0x106c14d478f8bc6 0x6e4396441b8c8e)))) (q (q (q (w 0xb142fd8d7a8e5b 0x15c08042c5835e 0x23140d188ba8f4b 0x210418b882a8347) (w 0x31fc1e9841a8fbf 0x2d2c22485df0bce 0x1ffe263845c8837 0x20061be855d0a85)) (q (w 0x156c16484ff0c0d 0x181e16389b889ff 0x2c008801517b1 0x110c63c84d108c6) (w 0x226436c86f70842 0x2472268c0bd0192 0x1c9c06488990842 0x134405e80f701fe))) (q (q (w 0x229c2fe860710a2 0x1702268c8cf10ce 0x15441d48777049e 0x328a37bc56d0ad6) (w 0x1bdc459880b8aa6 0x233c43384ff1072 0x2c7a27fc86701fa 0x13fc42886f7858e)) (q (w 0x231c453886709a2 0x3f448b44d1917a 0x13fc2f38bba89ff 0x3f443344ff90ce) (w 0x229c27f88ce901f 0x2c00a872689ff 0x29ac428481b8022 0x440058726903b))))) (q (q (q (q (w 0x34c46388cf5094a 0x2d0c30d85fd1032 0x2d0c1fc8327098e 0x131c2fe86930ce6) (w 0xb1c463432795ca 0x231c2a48ca29043 0x29ac3ca89af0a56 0xc9c465882110a2)) (q (w 0x15c42b58ae506d6 0xc9e433856f0ada 0xc9a410c42108b9 0x233c45384ff101e) (w 0xbd4428432789a2 0x229c07e846489a3 0xd7439344ff90ce 0x2a0c4108b3f1822))) (q (q (w 0x14aa407c8190842 0xdf441c88bd0a9a 0xdac2b7856d1642 0x22f243ec795135e) (w 0x226e1b5837d0ff6 0x13461768a3f09a1 0x2d9c3ca89af1135 0x75e0eb88cb09a2)) (q (w 0x1064163887d1039 0x1c9c07f8be508be 0x34c42b8856b03ae 0x246c53541d79196) (w 0x3294428830f0ca2 0xe9c20c85e7058e 0x15ac39380ff17ca 0x34c42fe856d0ae2)))) (q (q (q (w 0xf3c30184e6874f 0x57428d851907ae 0xb1c42880c9050e 0x146e2fe8aa889a3) (w 0xbd43d0869109a1 0x146c163885114d6 0x31c42f1881b06ca 0x22cc1d380fd0f6a)) (q (w 0x34c4407889903ae 0x232c2fe85710ad6 0x219c4538327118e 0x129440d41d789fe) (w 0x371440d4327892a 0x11721d3c5df084e 0x139c30283a70722 0x75c19388c70cee))) (q (w 0x229c43385fd09fe 0x25ba0ebc8a70992 0x14f2193c24f0a9e 0x1a5c31943918ab2) (w 0x3a784ca 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,1769950938648330244),(3,15503909011),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,85771705958532),(12,139103724535895),(13,11474338740137988890665),(14,127557308047369),(16,761166618121920597),(19,936845489248256133),(22,9187519001181854236820),(23,6235476935654773530676),(31,17181941979),(32,9335079421529151479956),(33,188022797295683),(34,6936846558568276579038940627583052),(42,1112516666678870180),(46,1139537711398051893),(48,139102516387987),(50,1802447),(64,74961518311344329976946836),(65,38387232159450403762200638),(72,999919526551462038),(73,136354073288910),(75,113260906021007),(83,4686036001304925888565),(84,1130507972356915350),(86,945894393560854487196821340198),(92,117661972979867),(97,1044962114592628775),(98,1842008535035191302),(101,4058770141607484588068),(111,16644825292),(113,170428463505427),(115,1787965339640979460),(118,3456759802611396243639982158753626492445540356),(119,8560329707623531487365),(131,1540300897656692758),(133,136904701313193),(138,981889732597473426),(142,121509860581523),(144,779215654804922503),(152,5792975780109901430917),(155,136354274590877),(165,936828446482432135),(166,1144051210187161700),(167,1616862093402497118),(168,96767560523909),(169,139104933036264),(183,67102135271651103778979985),(184,136354207498444),(185,1121523314164293758),(195,810742502202318980),(196,1026915284316102788),(197,1026919682362613892),(198,1026919682631049348),(206,140754468642964),(207,17181958351),(208,9408654724793481052317),(209,628943061603883831368224251945),(210,5071174397523272421231499501068471),(219,1491011),(221,819750800968704134),(222,1035923583082487942),(223,1035927981531652230),(225,886398317425758372751909134373),(226,4685743240939995267092),(227,103374632023873477340020758),(229,139104932782264),(233,631419546256306113692793381026),(235,7181353014),(237,1076480171736342663),(243,981897982156111924),(244,37480611392548597437677612),(248,1711436585126027349),(251,14056914439506230026281),(253,14631444613),(254,102266259734690),(257,1022569606016082725675769102377),(260,13134550210374361653293),(261,130870204740245898366582796),(271,465523227369562756955496924757575438843908),(272,16980353108),(275,31433842382078812067364872),(276,1031444175731146949),(277,9371986446865275478185),(278,3837386685926659776553),(279,140203236384913),(291,38387896264764402096791593),(293,10920940921525658525704),(298,9445872501804106473676),(300,11879645328),(301,1071984270166769830),(308,9076626847213997441172),(312,4706083583113257596556229586518148),(315,837771247731761301),(318,9150630004536279687270),(319,257509664014224383754369138696),(325,56827052665885706046669436494558019606),(336,8194856082979735404881305390972934),(341,31435871731117794966036518),(346,105014636109975),(348,855785096552431766),(352,828761848849604741),(354,1040435979809628329),(359,30527664611779644701933609),(366,1657385142991847465),(369,14631444615),(371,1108009767241474203),(372,1387190602873348146),(373,13134545706772720951337),(377,69292256519968721237301196279978991622),(381,1026918033095172228),(384,1139514621251829917),(386,1139514621721690274),(388,140201625510042),(389,345766600184131144211914600390511276654724),(392,1540287703718486023),(400,1148522920622260386),(401,140200551743650),(403,4058770141607283441705),(407,38387195256941311380758550),(408,122060556329105),(409,1148555360443424943),(410,139104865722574),(412,80273342496835),(413,32040223973969267557703684),(414,75566055071188231870718099),(415,120960977641668),(416,1819512527802261548),(417,887298196832829572),(418,896305396087570564),(419,950348591616016516),(420,124804368744580),(423,113809185407112),(424,940932357460450251106844975108),(425,1148554809681158351),(436,1026937276964839556),(439,462804790350093481308189430282135533568004),(441,1468220762757849094),(442,1468229558850871302),(452,1035945575865442438),(454,74357535088955371967389858),(456,9187586565073077551302),(457,1062975419496824969),(458,1153060608465993941),(461,1616862093603823717),(465,140204713124072),(467,63140865403068533716297291064681062446),(468,126034501659974902867107860),(469,224857241894961),(470,15053020595190753755202),(472,923326993851793540),(474,932334193106534532),(476,986377388634980484),(477,119860593524899),(481,77078245444448234050519202),(483,140204377366732),(485,139102919499972),(492,1035950524204638342),(497,950363987329343654),(500,1657384043480211527),(501,9482387620504831451221),(506,1153043565163176081),(522,9224480039474923405475),(524,8191322743814277611670),(525,626466576767647215480988737684),(527,127005875118215),(534,981902380739747986),(541,846844688952788766475017158663),(547,5132036482521614609740739795910812),(550,108202919607636519708975187),(552,51512574883901990418802218112551149618),(559,122060220711062),(562,14430101654),(563,631423777755100336306609701014),(567,990909029164556421),(568,1400689310013571134),(569,1531276106215890964),(570,140754468716701),(573,33249445004552116728627268),(575,3763487110841554223108),(582,69288037731723697135210547218877661190),(583,307041169708493863709275947074),(590,136905774383158),(600,1139536613564719249),(606,1030089729150913121985339998212),(613,140754602819791),(635,16913375373),(637,15436906723),(640,257522056684620191652565516308),(646,13134644787616005259300),(647,9445872513349582495892),(648,1049447026616762533),(649,1139527816062607517),(659,208915598770235),(660,139104932495412),(664,13208620918393929523270),(665,1121500773102297223),(666,131407277514926),(667,1715922041267961924),(668,267426484283635801780595769380),(672,13208364209366676987945),(674,1031445275242471588),(692,1153061709118619831),(697,117110270566547),(698,999903581418184846),(699,136904567070889),(700,38387896242240905932324934),(707,140754200338615),(708,9445872497405590012092),(709,101716906541111),(711,8560320698775479427205),(713,1107986675685154966),(714,138554371768492),(715,140752388325583),(716,138554371571884),(723,1950105371922587701),(725,999912929481638033),(728,113812205387921),(730,139654017630414),(731,127008962683044),(732,77380587539281739945459892),(733,139654017433774),(735,4259905138042371220598873056142218823457062932),(742,65894242622850079749456006),(745,101717040758837),(752,76775349875225580002484390),(767,4686036001304657494064),(768,4685968444562810036279),(771,140204444147893),(780,115463853326540416083222550),(782,77380587557302186238763221),(785,1148555905367113890),(787,1144052860663316666),(789,860289795288826018),(790,810733704968315012),(795,309521885785468468857410125844),(800,140752388325581),(801,32040297760945562395926534),(802,103366442377268),(804,139105066983620),(806,38387232159454250710523942),(807,127556503347336),(809,1044961021926711432),(811,837766848812695697),(815,9482775003198496850098),(816,1035927981732978822),(819,32946955232168386186657838),(821,10957852425724613115940),(822,125355601207437),(829,17114800297),(830,2810165),(831,9408884439714383716527),(832,1044949475913932933),(833,1153060609405518037),(834,1823994134176776196),(835,1842008532686258180),(836,7748447747163028619411),(837,126034501659974905484714052),(838,4612100396326377136148),(839,2150190453584585897409895756611588),(840,3547445),(841,1148557009711120606),(842,1076487318427582614),(843,37782953658532082238308398),(844,1121524412534521910),(845,33551491928950896100589612),(847,64381941429492603098791988),(848,1769972931565568044),(850,65894242622850078675615876),(853,3514649),(854,3547417),(855,779213455781691539),(856,1657394489109315631),(857,71334740861516989099909265),(858,136904567087273),(859,262460819745340580137078677510),(860,33249260523574189116170278),(861,13208337187768913027151),(862,13208440781555660283974),(863,59152755433121046056936128967443071012),(866,3449129),(867,572025878461734967),(868,3547433),(869,14352044320389790793794),(870,14499618272979467206722),(871,8560325195776425787526),(872,139104932765880),(873,1819512527466643500),(874,1842030525603495980),(875,14942340130748496445506),(876,1121518367436087446),(877,1878068121400131634),(879,210023767433310),(880,68725651447861),(883,1144034166146474110),(884,16980582631),(886,3137847),(889,3547447),(890,824258248953725061),(891,136904701305013),(895,3547457),(896,3187015),(897,8781695141206178586759),(898,1720444883556851799),(899,119688268305299409180672066),(900,3318085),(901,1837514832556367876),(902,3219805),(904,3252551),(905,3318087),(907,1896082519909613618),(908,1148538865957118109),(909,14610298737421724516418),(910,1144031415488389246),(911,3318097),(912,3318109),(915,80273342496875),(916,7674638263316420632718),(918,9076838520244908998791),(919,67102135280663800927461526),(920,127557309071431),(921,15385147574503101579341),(923,38388006954236044078727216),(925,3449175),(927,17181671629),(929,32039965719555534293139522),(930,756685010740740136),(931,15975632526148068778020),(932,1026900988382969956),(933,139652876697726),(934,38085074455495893286748226),(935,954843394345042004),(936,1044961022799421573),(937,1134987379439861884),(938,1143994578694602878),(939,963850593599782998),(941,9224412492627606724791),(942,3449189),(943,3481957),(944,76170886956420411942215844),(946,1035950523667808358),(948,3449191),(949,3481959),(952,1396163717401862163),(953,819735405523927094),(956,33249445004553216239992870),(957,3481969),(958,136904701681848),(960,6235476935105957257301),(961,1035908187637710950),(962,810728206269186100),(963,80274013601924),(964,127556637565064),(965,62871780360216891752513671),(966,59153161093694333277846271470600618030),(967,127007754363015),(968,51177427936563469212387987540404125700),(969,68915560935102388437680265),(971,3416445),(972,136354073264332),(975,314473646274736963223181312038),(977,1724939137671037008),(978,963870387023831186),(985,1153060607123661005),(986,136903627784342),(991,8560329705973257527462),(997,210015244632123),(1001,9224493560170953719986),(1007,1144014372185038888),(1013,74357498236005667501695111),(1017,14020088513050339352625),(1019,13208440770560342286377),(1021,1612358492500041798),(1023,1148553159339819206),(1024,9076838540038265708710),(1026,130857387729111),(1027,1878069770868924493),(1029,140204444541157),(1033,37783433336941040001228877),(1034,9445872513899271258316),(1035,77380661434351023514378446),(1040,1108007568553976006),(1042,1121514516997644423),(1047,1153060608130326676),(1053,10920940892388331913237),(1059,16644120616),(1065,17613609726801645310645872814238875652),(1069,9187519004480523124904),(1070,828761848245551251),(1076,1657384043480219689),(1081,9298203974172413362340),(1083,1035926878865449012),(1085,7859141737249454235781),(1087,824244503850303620),(1088,127008962322565),(1089,4612235513111425548336),(1090,98966516506685),(1092,136349240836228),(1094,38386863152510234679238678),(1096,1711436585126060123),(1108,96766755176584),(1114,2576140874391452949506749219659780),(1119,1720444885033345118),(1124,15385147574503235821645),(1126,175930249560109),(1132,9335178537559157022781),(1133,9076653869361651949718),(1134,6936804533563372576901),(1135,1720444885033271358),(1136,1540282755446382614),(1141,3416421),(1142,9372022477312031572104),(1144,1387155418501308469),(1145,1387155418501275701),(1146,1148536116574019782),(1147,3383639),(1148,3383607),(1149,936844941103079560),(1150,131401304367238),(1152,1720444884832018494),(1153,1153061708313116883),(1154,1265559329550417942),(1155,314470019275912684101796749334),(1157,122609238179892),(1158,262470492037476332793191866412),(1159,1720444884832018526),(1160,138003474981012),(1162,93394205601241853764010037),(1164,3383679),(1165,3137917),(1166,117112082432133),(1167,117112082702469),(1168,3121521),(1169,37783433363966486458892368),(1170,1121531562716209321),(1171,13208364209916567396422),(1172,140754199969961),(1175,12950091770787864870978),(1177,140204444549304),(1179,3121461),(1181,17181958364),(1182,4685936921012873895977),(1183,1148519072331612310),(1184,3416405),(1185,9076843046387410722982),(1186,17181671631),(1187,127008023134358),(1188,3449173),(1189,1108003719121903763),(1191,14295908557),(1193,103374594950228149008785430),(1194,14899929223),(1195,1720444884831944759),(1196,140754199945385),(1197,1153060607727673552),(1198,14647034586384019038212),(1199,4686036001307274739750),(1200,1112492474403037332),(1201,120960574922900),(1202,999903581216825479),(1203,139102919516317),(1204,1387155418165714980),(1205,136905774579798),(1207,33249445004553216240173104),(1208,136904768422071),(1209,136901547188393),(1210,262470492037476332793191841836),(1212,140754199961781),(1213,846777897163399315),(1214,38388006954236043609112624),(1215,136905707946153),(1216,120960709206164),(1217,70125040170545079710187655),(1221,3121509),(1222,127557107761288),(1223,105015844151461),(1224,3416373),(1225,1531271707766587412),(1226,1860038328989442086),(1228,25692699239112873404039188),(1229,1135007721545826428),(1232,9334881264245931221125),(1233,7047480483959836647565),(1234,3514709),(1236,1148557009912398008),(1238,17181671569),(1239,3383655),(1240,13577299093589848334373),(1242,9335052421375286984858),(1243,15384967400829514850324),(1244,17114800312),(1245,17181958352),(1248,9335097462319832539309),(1249,9224371956933029240979),(1250,15237506058024618049606),(1251,7932928714643804045462),(1252,37783433354932895502188564),(1253,1391681012522254396),(1254,1711436584656273468),(1256,9076816019291618558130),(1257,1044961022799618212),(1258,1400688211777126460),(1259,1157563659545469103),(1260,3121463),(1261,1396185707164614694),(1262,3726512548007385571366),(1263,1715941285405974590),(1264,1044961022799683748),(1265,9076816018191502762162),(1266,9445881522749001547998),(1269,9298203974172413624516),(1270,76170886956420413016080517),(1271,77380661402821424854696098),(1272,940942028867007175288410308644),(1273,1121496924677243028),(1274,886458763938104537795170590758),(1276,7674768858908179153032),(1277,1396149423549374502),(1278,9371945888628964769934),(1279,3514711),(1280,1400667318371532822),(1281,140752388325521),(1282,1333121018595975206),(1283,75262642858011976906588310),(1284,1396185707164639270),(1285,1387177410411552821),(1286,228699895136264),(1287,833265998501306502),(1288,1333122667058085896),(1290,208915598884909),(1291,1711436586065240109),(1292,69823915520293541906776200),(1293,135254628819094),(1294,1711436586065633372),(1297,846777897163571333),(1298,1531305793096949828),(1299,846777897297813668),(1300,15237573608719084118071),(1301,8449437548707872874653),(1302,1783483730447679532),(1303,37783433354950489835978772),(1304,2535563671855448907461402672087084),(1305,9187302802008508219542),(1306,940942028867007175288410374204),(1307,851279847053607069),(1309,1148538865957093533),(1311,1121499673590669445),(1312,828761849185280148),(1315,1121499673590669476),(1316,9224227824150620029085),(1317,1121500773102297238),(1320,1121531562514907305),(1321,3481897),(1325,9224480046622621188243),(1326,918843738142515350),(1330,1396146124611698710),(1332,8560320698775009263749),(1333,1711436586065690677),(1334,990895282651824275),(1335,7674638263315883761806),(1337,9224480046622218576019),(1338,7748456756011550802067),(1339,1819524075560099884),(1341,1711436586065633340),(1342,2515281262251981731508037960171586),(1343,990912327162503316),(1344,122055791108238),(1345,1108007568553975958),(1347,38388006945228844958466096),(1348,1720444885033271351),(1349,13208422760010325221414),(1352,14765711568),(1353,139652809531518),(1354,9187519006129790566568),(1355,120960574455877),(1356,1121523316177813670),(1357,8117414164280441471121),(1359,1108003719927685318),(1360,135254628819142),(1361,1026940575633997924),(1362,118210789040275),(1363,1153061709118619838),(1364,136905708314808),(1366,9261292448533922095272),(1367,1603340847884836900),(1368,139654017376430),(1369,1112492474403037348),(1370,8781695141208258961583),(1372,569516195697485668369336287366),(1373,4686036001307274641446),(1375,8560316187478397616260),(1376,17181941965),(1377,17181630672),(1378,140751448678557),(1379,140752186957981),(1380,138554371571901),(1381,9076843046387409543207),(1383,8117504253864033755205),(1384,846777897163235461),(1385,76472675441738631538253972),(1386,1035944471051493460),(1387,1035945576267300947),(1388,9076843046387410083975),(1390,37783433354957087375491120),(1392,9408979012556504359090),(1393,38388006945228844220153904),(1394,140202162569366),(1396,96766755192968),(1398,9150521906049991196817),(1399,1135011021691650204),(1400,8449437547608159715461),(1401,9076874545743393079471),(1403,9076626847213997645974),(1404,13208364209916567396390),(1405,8523251547150365401238),(1406,1044962121102721159),(1408,13577375654783514107952),(1409,68914527674210739403849766),(1410,8117414159882394960005),(1411,97318457376933),(1412,1711437685778513980),(1413,1071978770998018193),(1414,792725353370058887),(1415,9371513495230343659596),(1419,1720444885033402430),(1420,103370832305365757205299222),(1421,140754200363223),(1422,136904768676024),(1423,16711999672),(1424,16711606441),(1426,564567155771016743521914953876),(1427,126035128867289459990429732),(1429,10921224649951651635236),(1432,1130538760830238870),(1433,7859209291242790887558),(1437,968371786755506323),(1438,118209647976595),(1439,1121518367436087431),(1440,136354743525417),(1442,139102651064516),(1443,108202698242202934377373737),(1444,990909030104211613),(1446,1396163716931960851),(1447,140202162667727),(1448,139102516822221),(1449,1396185709312139317),(1450,1148555359436914863),(1452,1396183508611162150),(1453,9076843046387410321519),(1454,1144034165945630846),(1455,936845490053587077),(1458,1148557009912447198),(1460,1711437685778587708),(1461,114857251049340193007632444),(1462,1396149973036613641),(1463,208915598762076),(1466,122059751006365),(1467,9150431836806961201300),(1468,3911115112128344326210),(1469,127008492937429),(1473,126035128849273411609469005),(1474,13134568226422474448964),(1475,1026915284316102805),(1480,770030744659466993303550083092),(1482,108312969494662),(1483,1657381842846081063),(1484,10920940921525859852293),(1485,127008023158934),(1488,9076766462650871070886),(1489,1720444884026376251),(1490,8043748802220791185540),(1491,12064648055249806393410),(1492,981902380337037398),(1495,37782769240641937905057845),(1497,75264044833085625088704680),(1500,1616826354777866278),(1502,1148557009912430780),(1504,1130504673687797908),(1505,117110136283270),(1506,8560118005444689322021),(1507,564557484106178380711255556244),(1509,4685743240939995267094),(1511,77380661420849021262217422),(1512,127557107327109),(1513,135254360342735),(1514,1044949476047986823),(1515,8560316187477793636484),(1517,609136625549358428175966994566),(1518,127557309087877),(1519,8560316187478465282246),(1520,959382182505652371),(1524,1261055727171174407),(1525,122060220588167),(1526,8523395679379461947524),(1527,1720444885033402462),(1529,807226369962101599172454383657),(1530,75264192551169895716790429),(1531,139654017458350),(1533,1468220762757849127),(1534,122060220211335),(1535,1396172513025081391),(1537,13208337187768711651407),(1538,13208337187768711438383),(1539,628947897455209185316324098214),(1540,140202431144134),(1541,616568497283720817802066059390),(1544,64383048454840899364733079),(1546,17181688015),(1547,2097359),(1549,139104933036216),(1553,1544804499364626494),(1554,7342560826347343609896),(1555,1720444883556876350),(1556,1153058409375654072),(1558,1121526065091354820),(1559,9187519006128649724039),(1561,609136019573626447386241253544),(1564,1044962121573073092),(1565,38387896264764402701156432),(1566,120960709206212),(1567,126036604683378749644513372),(1568,125908847075538),(1569,1035925232349929606),(1570,1616862093402554430),(1572,8449437547608159789189),(1573,15503941847),(1574,1540278906820018231),(1575,9224480049372071608498),(1576,1387141674270367764),(1577,1044961021927227590),(1579,68726255165481),(1580,120960574963845),(1581,7268863942938726662278),(1582,1657381843852976176),(1583,572025876649533493),(1584,125908847091925),(1587,120960574529669),(1588,14899970193),(1589,1148545463832297679),(1590,113812205592726),(1591,1071984270166999255),(1592,1108007568822427798),(1593,125908377288852),(1594,70126147164355531113824388),(1595,70126147096801536703266948),(1597,140754603065534),(1598,1044962121572974728),(1600,1761415),(1601,1108003719927685270),(1605,175926021685289),(1606,13134550210372281212969),(1607,140204713124015),(1608,959381083127947397),(1609,9408875406123427233942),(1610,36875853429412795251048468),(1611,17181909223),(1613,8560050433308336906277),(1614,1720444884026613847),(1615,14899970253),(1616,140204444664037),(1617,17114800360),(1618,7932955736241568268438),(1619,140754200477925),(1620,139102516822212),(1621,1720444884832075831),(1622,1396185707164614678),(1623,140754200355045),(1627,117111747281044),(1628,17181671519),(1629,1396185707164639254),(1631,98967322140813),(1632,77380661420850670529659086),(1634,1616862088905768998),(1636,2576128491667288936085707345477676),(1637,140754602918096),(1638,125908847075476),(1639,120960574455955),(1640,209461126332464),(1641,125908376780947),(1643,14765654223),(1644,981901280825409620),(1645,923324245609709713),(1647,119860794368133),(1648,139654017433777),(1649,8523251547150365376678),(1652,71335183677961894102401192),(1653,59243416400319521383055493),(1654,140754199961769),(1655,1040457421293019305),(1658,77380587633858430155210914),(1659,15235457229),(1662,1067480668794552456),(1664,9187523484987318648886),(1666,8560320698774741164228),(1667,136904768413865),(1669,828762948495548566),(1671,120960573808661),(1672,950360688592978068),(1676,136351858475049),(1677,125908511531156),(1680,1400689311288770615),(1681,4685936921015491215398),(1682,1720497661725851751),(1684,136905774579814),(1686,13208364209916566986790),(1688,122060220588179),(1691,116558701961237),(1695,846777347407683748),(1696,8560329705974398263431),(1698,15906619597),(1699,990909029970133125),(1701,1396163717401862197),(1704,1720444885033345086),(1705,9224480046622017249461),(1706,4686036001307274756144),(1708,136904567349432),(1713,135254360342726),(1715,1012738319093439253098075930628),(1716,15385134050510213890067),(1717,819750800968704151),(1719,8560181060245908717704),(1720,9371945897975350673543),(1721,7342691439533838475398),(1724,1044949475913965713),(1726,115465033918169381509677135),(1728,1711436586065633325),(1729,6936831700869695224794506349174788),(1730,1711436585125773371),(1731,71335072983970160288530573),(1735,1387164214124453908),(1736,139104932528297),(1738,77078245480481431733387414),(1739,74357498236005667501957255),(1741,227056332455986),(1745,1107989974287311011),(1748,224308828561485),(1749,855785096552456327),(1753,981897982156128310),(1754,1135026966690889852),(1755,138553096544380),(1756,139652608172158),(1757,1035947774888738918),(1758,98967389020212),(1759,981897982156013608),(1763,819754093932625941),(1767,1135006070466060309),(1770,13134550211474074664996),(1773,14631444643),(1774,1026919677798555669),(1777,1062975419295539364),(1781,105015642783906),(1782,76472675441733133644497041),(1783,9187307307807158878372),(1785,119860593524892),(1786,136354073288849),(1787,1932095923027591238),(1791,175926021685295),(1794,1076486769678467226),(1795,1842018981268070406),(1797,1720444884831682607),(1804,9335097462319832473769),(1805,136351724003460),(1806,140204444156073),(1807,623991905946860888497117528197),(1808,101717107875892),(1809,1661896990164557884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29aa268c19110a5 0x1fcc32844ff8af6 0x1b7434889190f42 0x184412f8283038a) (w 0x130c24984e8838b 0xcc626683308a37 0x14b40ae84f30a2d 0x15ae529876b0392)) (q (w 0x203e2be85510b81 0xc7618e819b0f3d 0x14fc29e805b0375 0x205e33988168f3f) (w 0x123240dc49509d5 0xcb2246c5d104c6 0x23ac5c2432d847e 0x34c45ee8346903b))) (q (q (w 0x101c1bb8bd317d6 0x3052429c4c50bfa 0x466c487d898a 0x178c2a3489b9752) (w 0x1a4a2a3c5f908ba 0xd0c5a246938bea 0x336400880150776 0x206a468c41119be)) (q (w 0x17d43ff48e3897e 0x23962ea8b308fff 0x378a38cc49b0e31 0x3dc1a148e786b6) (w 0xbc466448e981fe 0x154c29e48ef85ee 0x142247fc5ed09f2 0x1ea447587690386)))) (q (q (q (w 0x22fc2ce8a870f4e 0x25d20e1c57d09ea 0x17140e483c1040e 0x35c4c04207849e) (w 0x176c2f3845c9213 0xd141a3845c9227 0xc5c3088882922f 0x2184000885e9107)) (q (w 0x24b62a985189257 0x17fa498c2f5066d 0x17c42b44935849e 0x13fc28e45698cea) (w 0xa1c141815d0b96 0x56c2a144ff85ea 0x125c1dd493982ae 0x25463888a2c929b))) (q (q (w 0x2c224a6c4a71299 0x24bc25d496d910a 0x1a4e26386928977 0x18e220ac6210829) (w 0xd2c28284490906 0x24be2538c9e8a0b 0x17d41fd83ff08cd 0x127c39f4467828e)) (q (w 0x25de2a681c28e7f 0x261617682f50c89 0x16640ad815513a5 0x56c0aa81ed0a2e) (w 0xedc1d98414930f 0xc6e18d8ba2882b 0x26262968bfb0a55 0x1d5a4c3c55f130d))))) (q (q (q (q (w 0x278440480011636 0x55400780090026 0x1e1a4cbc55f02b6 0x19f4626499d80e2) (w 0x267e25184488cfb 0x2a6429f8ca31561 0x203a4d3c5ed0aa6 0x26141278a7b1242)) (q (w 0x24e42ad86030e8a 0x209c55888230c22 0x4c0f986750cee 0x166c2f6800f0012) (w 0x7cc4d38749192e 0x24009815702b6 0x35c18641f3801e 0x5640f686450532))) (q (q (w 0x19163fc81f902aa 0x17b40f985590a7d 0x5a0adc15b02ae 0x376c66541f38946) (w 0x17ac33a841503e6 0x93c0cb8abb104e 0xb2c16387450ee6 0x4c0ad87830c8a)) (q (w 0x9e4411800f0012 0x13043108cc083e7 0x332c20684070776 0x183c66043bb8cea) (w 0x100c20384df15ba 0xa6a20ac4830cea 0x4c0f6830d01ba 0x7e40aa800902b2)))) (q (q (q (w 0x1054265894c81bb 0x2aec41386750776 0x1d143b9824f032e 0x1e0c2a582cb058e) (w 0x3c004801302b6 0x388c2e041598afa 0x15f42a5859d0c22 0x93c6f787f483db)) (q (w 0x26e441381ed048a 0x7cc06e8159130a 0x56c3c1815702aa 0x208c00780090026) (w 0x24641878ba281bb 0x17c41648da30d6e 0x89412680470f2a 0x7b44938a7b0ee6))) (q (q (w 0x167430880a712be 0x152c40c88030736 0x1fd417a815b0f06 0x3c004801318ae) (w 0x55433d882682ab 0x3743c28c570fea 0x3c00480131046 0x3744c3881081bb)) (q (w 0x1a0c1ca815281bb 0x55606e8677132e 0x1d5c2648475002d 0x19dc0aa88090002) (w 0x4c004800f01ba 0x3762188638802f 0x20020aac4c909d5 0x128c48441578bf2)))))) (q (q (q (q (q (w 0x2400b888882b3 0x31a200bc00f0026 0x104c548415b8946 0x7e62f7845c83e7) (w 0x5c1a383451112 0x160c31842258992 0xeee1358ae0872b 0x105606080c70d09)) (q (w 0x16ea218c6970c61 0x137e2a1853d047a 0x2f6a322c7111311 0x1e409246838ab2) (w 0x200e2af89ea9003 0xec41a183491112 0x128c2204809802e 0x202462b87489033))) (q (q (w 0x32a444d48098c52 0xd1c1a188090ea6 0xee41d883b5044a 0x26741ce4809802e) (w 0x20243a287990aca 0xed41dc83450686 0x1d3a404c0170762 0x15dc22087490f02)) (q (w 0x42c1cb84e50f06 0xd141a1872712b2 0xb2c1128ba9068e 0xec41da83b90aca) (w 0x1e064048785002e 0x2222484cbc30889 0x15642a147818f02 0xd240c781970f06)))) (q (q (q (w 0x1a6c1df88689243 0x1dec28381610a82 0x1bbc4758b270ed6 0x25362be83390dd6) (w 0x14e40b0816701d9 0x2d34151824f062a 0x8945d483390e4e 0x1a0c3c187451242)) (q (w 0xee43c0829f0bd6 0x5c1a283b1076a 0x18544a680ed8692 0x15f42e585c70c26) (w 0xd0c31488030e92 0x17ac34187830e8a 0xee43c08799053e 0x5c1a283b1076a))) (q (q (w 0x113c15342a38692 0x1a1436982651452 0xdc40b08167169a 0x1d742d0852f0a12) (w 0x1e6c0fb86f3135e 0x13d450e87a10f2a 0x248434187830546 0xd1419c87270bd6)) (q (w 0x1d242be87810e8a 0xd0c31487991006 0x8945d4829f0692 0x5c1dc83b1076a) (w 0x113e2f686828547 0x1e544d787f70f06 0xa8c3aa8611143a 0x1e043a28345053e))))) (q (q (q (q (w 0x18a43cc88030e92 0xd0c1d883b50772 0x30a2151c349002e 0x197e1c885590cbe) (w 0x8ec18681190289 0x197415d8c3303d6 0x189c32f86090cb6 0x1e041a18803155a)) (q (w 0x1e14163826b0bd2 0xec41dc85f11012 0xd2400b8345068e 0x2abc0ae89f3148e) (w 0x2ab4313865f0f06 0x183c50e879b0eba 0x17c4163826b0bd2 0x1d242be82a30ee6))) (q (q (w 0xd0c1a487991006 0xed41dc8347068a 0x20243c280170762 0x189a08cc6290f02) (w 0x24ea151caad1372 0x2aec3aa830d8cea 0x1a0c12789210f06 0x175415182c70ee6)) (q (w 0x1d244048785068a 0xd0c1a486291006 0xec41dc87810e8a 0x185436d42a3802e) (w 0x58407689750dd6 0x14e43aa85a10b3e 0xce43938abb0ef2 0x121424384170afa)))) (q (q (q (w 0x11043a787810e8a 0x2ea408c83470906 0x200c3a484f5044a 0xec41da83b90c52) (w 0x93c1a480170686 0x1a0c490825d0f06 0x1d141a283490bd2 0x5c1a382a30f02)) (q (w 0x3b63b981190906 0x1e0c3aa839b0fed 0x1dcc07685ed0bd6 0x200c3a487810e8a) (w 0xd0c1d883490c52 0x17c46a940ed802e 0xd1c1a482a301da 0x120c4048785002e))) (q (q (w 0x226a076c8890232 0xd0c07687531212 0xed41dc8225068e 0x20243c280170762) (w 0x2f6c1dd84de81db 0x2a8c3c188030bda 0x15242a8854f0f32 0x1e143c0874501da)) (q (w 0xd0c1dc83491012 0xd1c1d883b5068a 0x34144f540ed802e 0x3b2151c3970233) (w 0xb8c00a83398016 0x52a1ddc40d0773 0x19f4479460980d2 0xde45ef4615882e))))))) (q (q (q (q (q (q (w 0x143c417465b8ab2 0x1d7c3ce89cc8a1f 0x235c2a584f50a16 0xbb4241863f0696) (w 0x17644b08443088a 0x23142b2860b0c1a 0x1c7445d82cb0216 0x2164450817b02ba)) (q (w 0x267c3f8465d91aa 0x110a288c60b0a22 0x85428885d91526 0xa4e46a8293051a) (w 0x44411486e719ad 0x112409781290cda 0x1fc43e884a301ae 0x65c27a85388a23))) (q (q (w 0x197414985108cbf 0x62a149c8a110b2 0x14462248ccd0072 0x19761ad8c771881) (w 0x144401a818b0abe 0x62e13c8a93006b 0x2352288c19714c9 0xe4237418b8316)) (q (w 0x1d5406786ae88df 0x1764620466d8242 0x194a33ec5610c16 0x63433e81d90ac2) (w 0x1f44251846f0cda 0x29ea0c6c2790fe2 0x1e74140846f8b96 0x2abc3b1875f0d22)))) (q (q (q (w 0x3ec3aa42818afa 0x63446a465381ea 0x62e45082930316 0x118c23b83f70451) (w 0x6362fc842117da 0xa4e1fc83fd08bd 0x2a7a1fbc7eb17b5 0x492336c5f90706)) (q (w 0x2f8233ec0ab0166 0xf9c3214683884a 0x115c62e8bf28d0b 0x128c66646af88aa) (w 0x1c7608681268dcf 0x13fa393c4f91259 0x13a227fc6910f2e 0x34422147458946))) (q (q (w 0x302c47f4773884a 0x22b23c0c4f91a52 0x157c62947838992 0x2e941bb800a8fd7) (w 0xebc1f9865a8fef 0x213a404c39109be 0x15442a7884d0b6e 0x11745e98c10905f)) (q (w 0xd742f787f90db2 0x11dc3fb489b8842 0xe841e6889b073a 0x1fe462c835d00de) (w 0x79a44dc4210a92 0x242623b83f1079a 0xf5c2a588e71099 0xdf43fb81d9109e))))) (q (q (q (q (w 0x11dc48483970742 0x2c7421087f90882 0x9c45fb44778a92 0x89402b825b19c2) (w 0x79c2218c090156 0x36f41cf83f11212 0x152c4278b9b06fa 0x11dc1ad8355109a)) (q (w 0x2132138c4210a92 0x2ac4278d1b0a96 0x2cfc36c891716f6 0x30b223bc5ef0ff2) (w 0x213c0c3835b0432 0x15442a7882f109a 0x9c623b82711052 0x23dc4ca8acb08b1))) (q (q (w 0xd8465b445981d6 0x239e18b85fe88ef 0x65c2a78d2d13b5 0xd6c40149098b3a) (w 0x24862ec85d7129e 0x2874544846b040d 0x1e5c529877b0f5e 0xaa437586ef0de6)) (q (w 0x220c178857d0c22 0x93c39b85a30b4a 0x1502103c551062e 0xbdc518492d988a) (w 0x1cdc44185a305e2 0x24ee2a88317049e 0x1fea4a6c5a31461 0xc5c69149858736)))) (q (q (q (w 0x19163228a2c930f 0x1bcc0cb8b591259 0x215a496c5410ede 0x65c32645298a52) (w 0x2052326c54f062e 0x245a40acb511882 0x26565f680fb01ea 0x210a4cbc00501b5)) (q (w 0x1da44fa499d862e 0x2f4c0f3499f8de6 0x26ae2f78421129e 0x13f440485e31ac5) (w 0x26ac1be85590bde 0x75447649b39896 0x356454c88050356 0xdf42ac89b3109a))) (q (q (w 0x13e442984de9367 0xdf42ac85ef152a 0x138c5ee8784937b 0x117416680ff01ee) (w 0x178c3028b1f128e 0x26ac4d989bd1012 0x1fe42ac8c4b06fa 0x180c28b40f78bde)) (q (w 0x37ac48b8ab90306 0x29740f385e3070a 0x286c0c1c46108be 0x1f6407e8b7509de) (w 0x21342bd84031a62 0x70c543897d1086 0x17bc29487f90c9a 0x93c427854f10ee)))))) (q (q (q (q (q (w 0x11a40c141c39052 0x34c407e8b7509de 0x160c201884d0976 0x203c62e88430af6) (w 0x1dec48485c10b86 0x1fe43d487ab0ed2 0x112c2948851108a 0x213c2a788770bde)) (q (w 0x60e0e18829049e 0x3f422f892f14b9 0x70e18783171086 0x35443d786f30305) (w 0x1f6442785290386 0x70e2a58b848307 0x1fec42743858afa 0x2132326c36b06fa))) (q (q (w 0x99426847f9994e 0x59c3358b989213 0x181429a845c8cd7 0x1ebc4cf87a88a6b) (w 0x4440a249178ca2 0x26ce08881e6933f 0x14f429f805b141d 0x118423e85e8937b)) (q (w 0x17a24dfc0ab015e 0x111423c818d016a 0x17e421089bf0886 0x3d43c2418d89f2) (w 0x273e20381e6939b 0x23d24e9ce050cdd 0x125c3ec48f59206 0x23d2481c3cd139e)))) (q (q (q (w 0x20821f7c3f307de 0x178c40148218bde 0x79a47acc7306b6 0xcea269c4d309b2) (w 0x220407644d98046 0x155411e85429103 0x16ec2fc837d09f2 0x14a442a45b58b6a)) (q (w 0x26ea4f0c629139f 0x131c40b49e78826 0x79e04681e6902f 0x27a61ac807f07b9) (w 0x240e277890309d5 0x3da40ec81d0eed 0x152c49349f58c96 0x226c13849f78736))) (q (q (w 0x1da415285cf0a56 0x32ac3d787a90de6 0x15846838843062e 0xdac07089f7109a) (w 0x10840fc86d90306 0x213c43b85290c22 0x12fc4d5427193ea 0x35434f427184e2)) (q (w 0x1b6405583448a57 0x273234fc821167e 0x344cb489b81f6 0x11046b98480932f) (w 0x50c04689b29357 0x21c04f49cd828e 0x284e3108bce93eb 0x19a467a823f13c9))))) (q (q (q (q (w 0x1a7c4c049e58c36 0x1de234fc42118b2 0xc5c2ce89170b8e 0x23ac3cb8a34943f) (w 0x28e611f85ba9443 0x16742a5881d0b81 0x118c0598126903b 0x1c8a4a5c4291296)) (q (w 0xf8420283730e02 0x14b44fb8c3b008e 0x13d42ce854b0736 0x1c9a1b9c57d0c22) (w 0x7540ec8543071e 0x1c062f684f90abe 0x12e453b83c90dad 0x2fbc32886330c6a))) (q (q (w 0x1a4448c87a1193a 0x18aa31ac6110dba 0x1822315c2db041e 0x361c1ee440f881e) (w 0xdac2988ba08e47 0x3f4230845f0bce 0x1942618db48a63 0x28f625189ac93ef)) (q (w 0x122e24883a50915 0x12462fd83811b2d 0x278a4e8c42b13a1 0x28e429f49e38856) (w 0x69414b82af0642 0x1a22521c26b0bf6 0x1a2613582970566 0x6d455a823f0585)))) (q (q (q (w 0xb6c5214a458bf6 0x17ec3df82c307f2 0x7bc009826b09f2 0x2c421484250bbe) (w 0xabc14b4a43816e 0x21ca16dc26b05b6 0x69457d82ff051a 0x10942ef81ef09f2)) (q (w 0x14fa0d2c0b70852 0x2c40d282db1486 0x1efa0d2c4f90bf6 0x6942f48623180e) (w 0x4c2fd84f904d6 0x21ca16dc1ef03ea 0x1a240558afb0522 0x187c16f82e505b6))) (q (q (w 0x7bc0d285e905ce 0x69613584f90bf6 0xb6e1db8c6b0c4d 0x19e426f838b09cd) (w 0x5423c847d0c42 0x291c05885e905b6 0x145c1e9821d0536 0x7f40c089c10a32)) (q (w 0x9ac27c85fb036a 0x28e216dc1a50026 0x2c416185e90cc6 0x1efc1fc826b0156) (w 0x17ec27c82db0a7e 0x145c10e829a85b7 0x3cc522421d8302 0x69416d821d03fa)))))))) (q (q (q (q (q (q (q (w 0x69613584f90026 0x1d5a16dc4f90921 0x69416d874f0002 0xd1216fc4f90ea2) (w 0x12445ca42e78ea2 0xecc2cc89eb0a2e 0x17ec31185e9085a 0xb7c0d2826b09f2)) (q (w 0xdc248834285bf 0x13e40c0821d0a32 0x137a216c1a504d6 0x17ec16d8345076a) (w 0x10b416f81a509f2 0xb9a16dc4f90ea2 0x6d452287bf00b2 0x69413584f905b6))) (q (q (w 0x29a41a142db802e 0xd140c282df8a32 0x13e429f853d0372 0x17ec16d8017034a) (w 0xb7c0c280ec85cf 0x87421f851885bf 0x198c19085e90302 0x16452282c31562)) (q (w 0x13e416f81b90f7e 0xb6c00b81a504d6 0x365a16dc2e70bf6 0x1662173c5fb070e) (w 0xd9414d851705fe 0x13e41a18037172a 0x14640c28224806f 0x6d421681fd006e)))) (q (q (q (w 0x9ac2fd85431272 0x13e416d82e7034a 0xde2aa82db06fa 0x69608884c30281) (w 0x6d631383b70b75 0x1cb216dc4ab0c8d 0x284441942ff8bf6 0x33406980ec8687)) (q (w 0x20c4000883286cb 0x8a61148514870f 0x10b644e80011155 0xf6e1ed83d51859) (w 0x10fe55881f50c4d 0x1eb419b8e0b11dd 0x1ce44ff86ff1192 0x27aa23cc6110e82))) (q (q (w 0x154c3c044ab87ae 0x189e33989e48c3f 0xbdc19b82050c65 0x3ac50082a8840b) (w 0x8ec0dd4647882e 0x96c20085fb00a6 0x43c0a245fb8a7a 0x3be2ab80ee8cc7)) (q (w 0x14aa30fc51f0c3d 0x9e4017452b81ae 0x1cb624f86408d13 0x143a1c8c5ed0721) (w 0x135c1f7450f8cee 0x29e62f80a687df 0x119a30ec4990c39 0x102c468446789ba))))) (q (q (q (q (w 0x1e062fc89948e9f 0x269a2d4c5a9120d 0xebc32d47bf89f2 0x21ce1e08a7c8cb7) (w 0xbca32fc54d0cbd 0x17b440442f39322 0x23461ab83a09013 0x1362440c2731101)) (q (w 0x1366219843516de 0x296a483c9f709d1 0x14ee1c083450a76 0x13b2022c6df0089) (w 0x136236fc4970986 0x43419c44d99192 0x7ac57749398222 0x2f443018ac2932b))) (q (q (w 0xb2c4bf4603881a 0x131c31349a78bde 0x228c00088948c4f 0x12a4183812e9383) (w 0x28063088a1c93ef 0x28462aa835f0a31 0xb5e16c82d70549 0x17e427c85551285)) (q (w 0x13e4255844885b3 0xcbe18b832e8957 0xee2207c07b081d 0x1c642678745125e) (w 0xc321dcc4a300ca 0xc5c48b47198946 0x290e0678cce9287 0x3ac626868508a9)))) (q (q (q (w 0x2916165810a8d0b 0x3132526c5250041 0x148e29285231846 0x232403180c71419) (w 0x25d2292c64308fe 0x1bfc3cb88c9040a 0x149462687410e72 0x12dc0c88197032a)) (q (w 0xc5c36382a90972 0x4220cac0eb082e 0x218a084c063018e 0x1496436886f130a) (w 0x10249dc93b1401 0x2b1c3a74a0d970e 0x13aa3a7c4a909e2 0x19dc25489450eca))) (q (q (w 0x19dc3d987659182 0x229400088971182 0x2304254867709e2 0x19dc25481548f67) (w 0x24bc26487b282ab 0xf141ca47658eca 0x49431581448f67 0x1e0a527ca81021a)) (q (w 0x12d40e3478396a6 0x3ac18b86f113fe 0xb320e3c8570f06 0x1e0e65189b90aca) (w 0x22e441f893d1185 0x24f62af85650ab2 0xddc203882117bd 0x7cc3e74a55875e)))))) (q (q (q (q (q (w 0x1fbc4978db5092e 0x295649e84c914aa 0x1f3c3f7849703e5 0xe8403887ce94af) (w 0x1ac1da4a5986ae 0x2f4c5ee839f0852 0x36dc52c8db50fee 0x9e4166882314ae)) (q (w 0x24f43058a55053e 0x1e0c46b493d8bde 0x1e0e13c829f127a 0xe321f7c3ef09dd) (w 0x14a426385ef1046 0xfbc6da438d9946 0x24f62638675092e 0x17bc36c8a1b0965))) (q (q (w 0x18843fb81f88db3 0x26e415886690bbe 0x295626386750bde 0x21b425987830719) (w 0x131c49e86d914aa 0x8fc29a438d9046 0x109c31086650cd2 0x131c33a85ef071a)) (q (w 0xe36263867509d6 0xe3427583cd09dd 0x21b21c6c675098e 0x12ce41f82c90f06) (w 0x20fc075897310d9 0x2e4465d4535915a 0x22e42bb88571b9e 0x235c1f5886d0a96)))) (q (q (q (w 0x38744948d071186 0x222c4658565163e 0x14d4456889f107e 0x1bcc3d5861887d7) (w 0x186618b876f0ed6 0x574332c24503b9 0x1dec334c6bf0b82 0xa9437586ef11d6)) (q (w 0xc6c65586670b96 0x128c5a446bf862e 0x1bcc5a987ef0a52 0x1ebc64e86be8db3) (w 0x14b4602818f0db2 0x13d42a585a90c32 0x1764490886d1172 0x16742b2897f1a0e))) (q (q (w 0x42c4dc88c311ae 0x22b441f888b07d6 0x199c33443eb8a6a 0x16a647484628a6b) (w 0x20fc1f585ef12fd 0xb2c259885687d7 0x1fba259c83f07d6 0xb2c0e387cf02b6)) (q (w 0xb2443684b3115a 0x2e420e3c83f07d6 0x25a421b80210a06 0x71c44f84171b9e) (w 0x2d4c37589911282 0xb2c42b888b1196 0x21b425988ad01d6 0x8641f83eb0592))))) (q (q (q (q (w 0x20fc010867b11ad 0x287c2bd856a8043 0x153c2ce8197049e 0x110c2118db6838f) (w 0x128c3f743eb805a 0xfac06b87ee8967 0x70414f82cd0966 0x157c0e344b38042)) (q (w 0xcbc15488b90dde 0x3ac25988c3032e 0x1fba197c3170042 0xb3419788ad02b2) (w 0x56601081c1053e 0x127c6db84cb1b69 0x235c33a830d0926 0x2484554415982b2))) (q (q (w 0x230c2ce892d1172 0x235c18b8021163e 0x24b20acc1591372 0x13240fc432f8b3a) (w 0x70442d837d0bc6 0x1bba0fcc29f0042 0x172c2af89db038e 0x153c19789171172)) (q (w 0x71e18b81970b3a 0xaa40718109043d 0x105c37786a90e7a 0x2cc0a2421f81d6) (w 0x22c11f8753028e 0x150c3df853f0702 0x2ce27c85590bda 0xe4411fc3f70d29)))) (q (q (q (w 0x63c323836b09be 0x70427c87510166 0x56444f829f0042 0x732059c5590bda) (w 0x2f7a00ec647003a 0x1e321c8c39707a2 0xcdc15282d70b9e 0x31343a086ff0de6)) (q (w 0x740c8839106d6 0x1d7c05988b90aa2 0x104c274821f14a6 0x22343e784b50972) (w 0x22b413c841701d6 0x2c7c2ac81f9059a 0x192c18b81c71186 0x227c14f81c11196))) (q (q (w 0x76010824f02b2 0x235c33a89e70f9d 0x6c153401d803a 0x56616382688167) (w 0x241a0e3c5011331 0x10d42bd84830d66 0x71c1a589410752 0x104c010855102ca)) (q (w 0x17c0828b1883f3 0x7e43618739039e 0x105c0e3834b0fde 0x15443e78413049e) (w 0x279a0e3c02102ca 0x71c45641f98cea 0x241c2078752838f 0x1fbc2b984a318ce))))))) (q (q (q (q (q (q (w 0x1f3c209801d10da 0x2c020e3c1c7113e 0x319c63b421f8a9e 0xd6c3f784a31032) (w 0x157c13c80210382 0xac393838885af 0xebc20683a1072e 0x1f3a1d4c0050abe)) (q (w 0x200c27c86cf00da 0x22e42af80050752 0x24642df43a9838e 0x1ddc3ba836d1282) (w 0x222c46585c1064e 0x16742a78417049e 0xfec0348388875f 0x104c04f83a1072e))) (q (q (w 0x32fc0c3820d0f9e 0x230c1d7857b0a3a 0x840e084f309f2 0x157c65188d704f2) (w 0x22e416b889f115a 0xea463a83a9038e 0x157c13c80210382 0x1d4a16bc1c71172)) (q (w 0x1e40a08609021a 0x13846da816f011a 0x266c2098907092e 0xb5c1af83570f9e) (w 0x21b42f88ca71046 0x1fbc0e388b9003a 0x1f3c6218150838f 0x2bdc29982bb1336)))) (q (q (q (w 0x208c1818a371bd6 0xb1c58f826b0382 0x8400e886d0be2 0x5460e385290fde) (w 0x83415f8b0d0f9d 0x25ec4cd8753042e 0x54451f8a271766 0xb1c1358aa90fde)) (q (w 0x840e081c70a52 0x54600e886d0be2 0x209407e8ab90f69 0x70441182c7163e) (w 0x71e00e886d0042 0xdac279857b064d 0xd5c1cb85190a3a 0x157c0108db71b6a))) (q (q (w 0x1d4c1ab868085af 0x34c46db8db505ae 0xdfc07e84c91436 0xe3446b859d0be2) (w 0x21b4411855f10a6 0xd5c1cb42d7803a 0xb5c5508db71b6a 0x17c4411855f10a6)) (q (w 0x1f3a16bc01d10da 0x10646da87530c06 0x132450d84651a62 0x1ae40c78c8101fa) (w 0x17c42ce82d71172 0xe3446b801d10da 0x8412781c710ae 0x16a41cb41c782a2))))) (q (q (q (q (w 0x137c6db85e317ba 0x15641be8c4b10a6 0x7443685f11046 0x71c46142d7871a) (w 0xe620a8c15105ae 0x9ac4f987930072 0xe65ee855f058e 0x227c3f784a31a8d)) (q (w 0x70401c81511b9e 0x2f400e886d0042 0x128c633403982a2 0xe420987ce838f) (w 0xe600e886d1336 0xbac3b186c91075 0x93c45c834b02ca 0x1fbc2518ccd0892))) (q (q (w 0x2f442b8dcf113e 0xb5e010854f02a2 0x21b42f8803902b2 0xe60a880bd003a) (w 0x227c3f784a307d5 0x7443686f71b9e 0x230a193c151017a 0xaea16bc32705ae)) (q (w 0x249c6f5876f0e8e 0x574127859d1172 0x27cc52088d71552 0xb5c30382c704d6) (w 0x230c2a7803906d6 0x17c40a880bd064e 0x208c010801d10da 0x8649787f6803b)))) (q (q (q (w 0xe608884970901 0x54621184931881 0x274a16bc01d11a5 0x182a193c6210222) (w 0x179c48f438d858e 0x9ac4e343a990f6 0xfae2648780875f 0x35c25783070835)) (q (w 0x106e1bd839e8833 0x1972257c4cf1205 0x1ee2259c4a318ce 0x215c0f6884f083e) (w 0xe04381441f93c2 0x50a280c59b10ee 0x122425a83bd1366 0x1c845008c9d17de))) (q (q (w 0xc3c53b87971232 0x203c39b87770eea 0x213420f82f70a02 0x19441780f90966) (w 0x15cc01a8c670f0a 0x10bc42887d90946 0x215c5908829049e 0x2164138884b13c2)) (q (w 0x36a01ac8551946 0x33245f742719502 0x1e5c39989191b02 0x1ddc3ba83190626) (w 0x18442a8880f0e6e 0x33446c2441f882e 0x14fa244c2f10626 0x21542f685591656)))))) (q (q (q (q (q (w 0x142440784f30b36 0x1b243ae877b109e 0x1e843cd879d03da 0x154450a816105ee) (w 0xb32259c6110afa 0x70458f8559006a 0x140642a8849109e 0x107a281c38117a9)) (q (w 0x12d44258247129a 0xc34274885901ee 0x15f42a8884510a2 0x91e241824f139e) (w 0x1a2c2e382f105ee 0x15f42018507146a 0x154447589cf0f2e 0x15ce2ac8c388a67))) (q (q (w 0x12cc24482471401 0x47418688590c22 0xe043dc806d0f0a 0xd2c32d83970742) (w 0x10bc12784fd0a66 0x1e5c2be84030ab2 0x121c5bc4533939e 0xf944228851090a)) (q (w 0x1f642998777101e 0x273c42788550a02 0x3a420a45a9849e 0x252438a84350d5e) (w 0x1e6c36a86d3082e 0x122450086b11096 0x214442c80f70966 0x273c2be8551108a)))) (q (q (q (w 0x213c42a8501049e 0x213c42a85591946 0x1b0c39c87770b52 0x215428087d90a66) (w 0x15a41664533909e 0x216430786750c1a 0x93c0e08ae315ba 0x16a64e7857d0aa2)) (q (w 0x18442598489048d 0xc343dc88590826 0x156429985a90906 0x15f412788550a02) (w 0xd42123c84f139e 0xefc36989750e12 0x14b21dfc52706a3 0x2162280c5a10326))) (q (q (w 0x1ecc36b452d895e 0x7dc53b889107ce 0x1fec43b8d5512ee 0x211442886110966) (w 0x273c123851f0afa 0x14b629684b3849e 0x5842cf85a1077d 0x1dd45578869101e)) (q (w 0x1d9c4d788eb0f2e 0xefe127857d0aa2 0x13d4127866b0a5a 0x273c12385510afa) (w 0x216433a8851108a 0x211442883bf0966 0x91c27a824f0cd6 0xefe2a889cf0afa))))) (q (q (q (q (w 0x207442c8675095d 0x273c123857d077e 0xb4e0e082d3049e 0x15f440e839b0965) (w 0x91e1278247139e 0x216416989b910a9 0x65c48b4247848e 0x1df442788770a9e)) (q (w 0x184418b8247109a 0x14a40e082cd1086 0x2aa4123884c85a7 0xb3416988590bd6) (w 0x23dc4a942d38382 0xdac3c443bf91f2 0x105c23c854908ae 0x12d40ad8849005e))) (q (q (w 0x211442880670d8e 0xb4c414884301d6 0x19e3ec87b90a52 0x105c363847908ad) (w 0xb41ec447981d6 0x2124251852b0e8a 0x104c1cf836b08f2 0x2114428856500e2)) (q (w 0xb4c41488430896 0x19c3ec87b90a52 0x125c0f380a080cf 0x19c49784e9048a) (w 0xb4c41480710826 0x1b1c25a87d90f72 0x2162033c5291086 0x19e3dc806703f2)))) (q (q (q (w 0x11220f3c4b50d8d 0x103c295878506c6 0x1ee42518a431216 0xd8c0ad87b886c7) (w 0x91c3fc43638fb2 0x17c433a8ced1052 0x64c35044af80ce 0x10142bd87250ad6)) (q (w 0x23243bd85c30b82 0xbc417b87a70f56 0x21dc2ff8d510106 0x93c20b8851109e) (w 0x1844123884d0abe 0x212425788590a52 0x12d46a2408386c6 0x7ac2298ce90b32))) (q (q (w 0x13e454c87bf06d6 0xd5c48589cc8967 0x7240ae87b90e4e 0x12cc0c782b3055e) (w 0x14a4314873b0d8a 0x17c4554855f0382 0x168c51883948393 0x194446f82f111de)) (q (w 0x1ea446683371c16 0xe5630886fd0f36 0x213403381c90105 0xe5420b87d9048e) (w 0x212412784af10b2 0x2144422852906c6 0x297447e88fe8107 0x7264978147139a))))))))) (q (q (q (q (q (q (q (q (w 0x1334229836b09bd 0xabc295c1c9096a 0x13e425984910566 0x1cec041854f109e) (w 0x12bc42c87d9072a 0x93c426855f1552 0x211442881c1048e 0x19c2f885290c52)) (q (w 0x20e1b18849082e 0x19c0418b211051 0x20e4ce885880cf 0x20a1b1cca31a0e) (w 0x15941b140839946 0xd4041436380ce 0x23244778632806b 0x1a5c2e087770f2e))) (q (q (w 0x2bcc6194083896e 0x184425c8082895f 0x250420a84348107 0xdc41b68a771462) (w 0x243c2bc85850f4e 0x212420b8083150e 0xc4c43b855f006a 0x211442886110632)) (q (w 0x213412780670a52 0x20a4427854f048e 0x328442c408386c6 0x213416985f10106) (w 0x20e1b18829048e 0x138c27083570e45 0x18c40e48a5d0af6 0x23fc29f8a310566)))) (q (q (q (w 0x2114428859b0b46 0x154c27c84910be2 0x28544148247109a 0x10c20e4c5290c22) (w 0x32745f784b91462 0x1e6c3d48a150392 0x1844657884510a2 0x21243ec83130632)) (q (w 0x1df46518859006a 0x154c187852905a6 0x20a4123884d0106 0x14aa0e4c06706c6) (w 0x72439d84b30566 0x124442484170fb2 0x17c41878629006a 0x1df427c852905a6))) (q (q (w 0x213404185531946 0x19c1b18829048e 0x14843d78caa806b 0x148c15486470de6) (w 0x19e18b80eb082e 0xd442584c91205 0x212c26481828107 0x20c33a8859006a)) (q (w 0x212c07b8b210307 0x7260418675006a 0x134c214889b08c1 0x21341af8357044a) (w 0xe7c1d0864d06fe 0x1da43dc841300e2 0x7244218cab0f52 0x3dc43b81830aca))))) (q (q (q (q (w 0x20c33a88590c22 0x14a401a884b0bde 0x20e03783a0806b 0xf3c28e40f786be) (w 0xd5c4c6839703b2 0x286410983928307 0x155c0e9817703ba 0x1d6a0e4c1af19de)) (q (w 0x36520e9c1fd0c46 0x25b20ecc32909b6 0x7763a284e90906 0x284a123c4cf0e89) (w 0xd442a42d3876e 0x2b0401f8ba8806b 0xd8e37488aa807f 0x8242688b6d0685))) (q (q (w 0x1b2447583371732 0x1ebc3d386ff0de6 0x173c0e08875114e 0x81a1bfc26504ce) (w 0x28b40f484d101ce 0x7a6132826704be 0x283414a86e905a1 0x7a40ff88cd115a)) (q (w 0x229c37f86c91732 0x22940e0829f10ea 0xd427e825d065e 0x15441bf8e0b04be) (w 0xbb42e58317049e 0x7a42be866a8727 0xe4c3b182090f1a 0x97c2e78875114e)))) (q (q (q (w 0x15441bf8e0b04ca 0x7a62e58317049e 0x7a444183631159 0xc5c19788a5049e) (w 0x130c2668aa283d3 0x56e03d815b0413 0x1e2a04cc0990801 0x1d24008804b0816)) (q (w 0x266027809886c7 0x8221bfc49b14fd 0x48c524439380f6 0x1d2431289c304ea) (w 0x22c0438aa303fa 0x1ec03c8811011a 0x7f213ac39300ee 0x51c088810d06c6))) (q (q (w 0x204413a81450cc6 0xe4c03b807b00f2 0x26420580a084eb 0x37ac0fe832d0466) (w 0xdd204cc8110646 0x313466487110336 0x1cec10282a90e36 0x1bfc37987970e66)) (q (w 0x19443d787a70f52 0x102c25b84010b36 0x105c45c86110d8e 0x38407d88a30002) (w 0x7d416a8d7113fa 0x21e445983df0132 0x22ec6f58863061e 0x26601e88110646)))))) (q (q (q (q (q (w 0xe4c209849709d1 0x225404c807b1546 0x1e413a839302b6 0xa5c1658bc68133) (w 0x377420984e90246 0x22dc03b8749016a 0x20d42b28d78816b 0x21e445981950826)) (q (w 0x22dc00088b90c22 0x2d45c882a504ca 0x50407080f51146 0x1d240528a81021a) (w 0x225443c88b30132 0x1dc03d815b06d2 0x37ac431830f0726 0x1e413a83231176))) (q (q (w 0x47c24040999022 0x10ac17282e10176 0x4cc55181fd0e92 0x4e4046808b010e) (w 0x1dc1c982750132 0x266408807900f6 0x20440fe82e50071 0x25d2052c13d0116)) (q (w 0x237c32883ed1c16 0x12e46c188e0816b 0x22dc3da88a3121a 0x26dc39d8337004a) (w 0x1ebc3d387a90dfe 0x23c414185d1016a 0x1b8424388791166 0x183c1768915050e)))) (q (q (q (w 0xcf409588bb1172 0x7fc08e8a3b136a 0x2645518469014a 0x4f4046830f021a) (w 0x33c44a80b1017a 0x13a2052c0cd006a 0x234052811d0822 0x47409340a5827a)) (q (w 0x43404c808d014a 0x129c1048140814b 0x27c2088208816b 0x50405a812b0c56) (w 0x43404c8811014a 0x27c205811c814b 0x4ec0558a4f024e 0x26440880a50272))) (q (q (w 0x13340a240a5821a 0x2ac093811d011a 0x2d6052810d0132 0x2ee09f808d0239) (w 0x35f4022411f821a 0x105c47b8919008b 0x29ac56784368247 0x147c09187950e56)) (q (w 0xb0c15e82c9037a 0x22dc24288630be2 0x105c30886e10d8e 0x228c45d83bd0822) (w 0x225426484cf0412 0x49c05e80cf015e 0xc0401a88b9023e 0x4fc25a808b146e))))) (q (q (q (q (w 0x26440880b50286 0x2d6052810d001a 0x2d433e80bb0255 0x29604c810d014a) (w 0x824052840f0e91 0x2a8c2058608816b 0x1d2205dc497094e 0x27c527809d00da)) (q (w 0x2a8c04680990816 0x20442538209092e 0x8aa05dc0990176 0x47e0d78ce30392) (w 0x2422091c6bd121d 0x35448e412b84ce 0x97c0cb80b281ab 0x4ce64080ec8167))) (q (q (w 0x2cea01cc4c30071 0x33c0868a830bb6 0x354076413981ea 0x35621089550272) (w 0xe6209cc49f12c5 0x35a209dcb950056 0x12c15c413d84c6 0x32444b4143809a)) (q (w 0x75445487ba82b7 0x84c27b81eb0f7e 0x13e470c81770a2e 0x16620bbc77d0aa6) (w 0x13e4393851706c2 0x18d443041958aa6 0x275c3d0869f142a 0x9dc1438c4f0d22)))) (q (q (q (w 0x124c2118443017a 0x57443387fd036e 0x14fc55881f50b36 0x2a6427c85ed0aa6) (w 0xd417a8caf03a2 0x21b4308877d0596 0xa1a0cdc80b10de 0x15ec05e8a6b126e)) (q (w 0x66c6d9822908ee 0xd443682f50c22 0x574405886f0596 0x74429f8a9907f2) (w 0x13e42f685530efa 0x8a41eb84468337 0x3b40c680611b66 0x66c00c88611a82))) (q (q (w 0x74454c853f07f2 0x1ff42a984f90bda 0x186077877d0596 0x260407680af0bd1) (w 0x644308d410842 0x145c0ca863b0c7a 0x13e42f680ef00c2 0x1df41658caf0aa6)) (q (w 0x19dc2cc401982ee 0x13e4393851707a6 0x1860bb8caf0aa6 0x74400c81571255) (w 0x2be27c877d00c2 0x285431a83eb10c1 0x184414386910f42 0x166c057886d05ea))))))) (q (q (q (q (q (q (w 0x5740be81d10a7e 0x6442f8dc700c2 0x13e42f6880b10de 0x219c3fe81b70aa6) (w 0x663be82cb006a 0x18600c82cd0ef9 0x1c9c148828d025d 0x13dc2cc83d707a6)) (q (w 0x4440328db2815f 0x3be097812907b6 0x36cc1bc823f0bf5 0x1384253849709ca) (w 0x145c148828d01de 0x32bc2a984f90bda 0x1a52077c77d0032 0x1e7c3df85bb1ad6))) (q (q (w 0x3bc05781eb02af 0x642a984f90bda 0x1f6c65786750efa 0x12ac616401980c2) (w 0x154c2db835b0522 0x19dc00c40618efa 0xbbc4784019995e 0x3be4f18014815f)) (q (w 0x27b41b383d71859 0x3b42a984f90b1e 0x5de27c85ed14e6 0x636310842b0fa5) (w 0x74c0c380b7140d 0x30b439385910642 0x19fc0c6801506ae 0xdc2a984f906a6)))) (q (q (q (w 0x166467440b784e6 0x9cc21487d2831b 0x154c27c82e7172a 0x24626a8090832b) (w 0x31f20cdc67711c5 0x1c9c10c81870056 0x6be2a98037185a 0x31ba0e4c1eb0319)) (q (w 0x2ac20e8c55309f2 0x6540f588e50cb2 0x154c27c851719d2 0x2ac20caccaf006e) (w 0x328c0c684df03d6 0xa4c0ca83d30cee 0x6bc07e81d1195e 0xdc2a984f90bda))) (q (q (w 0x2e40a441958032 0xff41ff81770bd2 0x6d461782ad055e 0x7bc55887bf0b76) (w 0x19dc0c6817783d6 0x154c3be84f90bda 0x6361e98caf006e 0x19dc0c6817719d1)) (q (w 0x1df465784f90bda 0x29aa0bbc0370aa6 0x19d40bb418d8b96 0x19dc0e44177995e) (w 0xd7c1a280b71562 0xacc54c805906ae 0x5c01b84f902ee 0x1663be8caf0aa6))))) (q (q (q (q (w 0x154c27c8cfd13d5 0x30b410c81870056 0x13a205bc727006e 0x10ac4e887d308fa) (w 0xde41c58345002a 0x13e42f6835706be 0x14f40dc82ad002e 0x19dc05b80590a7e)) (q (w 0x13e42f68caf0efa 0x16600c81950aa6 0x5c08f84911101 0x154c00c80590592) (w 0x156c683401989f2 0xd14212836880b3 0xe84051803307aa 0x1e3c0388413073e))) (q (q (w 0xe7c55889bc8067 0x1c4209803311f6 0x178c0858ca30f76 0x642ad80170bda) (w 0x290c1b4403380b2 0x28c1a283d5023a 0x264a05bc41316be 0x33dc66d885f017a)) (q (w 0x43c2ee80391b66 0x140c05b8657137a 0x21841d0834b06f2 0x1c4209839f06fa) (w 0x23ec1cf8ab10fb6 0x25243dd80710826 0x17b43258b690f36 0x218c019855b002e)))) (q (q (q (w 0xb2c01a82f50032 0xce02c86e910da 0x156c0198ca310dd 0x156c28f8d0100b2) (w 0x319c52180ec8067 0xb421182e280b3 0x35c25180590886 0xcc16687db016f)) (q (w 0x43e20884f08217 0x19b422f85e307ed 0x1f6a08fc383098a 0x12c1ea82251296) (w 0x36cc1cf857317ba 0x312c08f84e109c6 0xdf4231845d0ab2 0x216c64b85e30bda))) (q (q (w 0x1d20bbc03310c2 0x1e84364820b1732 0x1a7417b8a1502c2 0x168c2d286cb12ea) (w 0x1544308841f0912 0x1214243857d049e 0x114a03ac00105ae 0x17c1b5824b1992)) (q (w 0xd2c1a683a1072e 0x1b2447b89490866 0x100c3d087950f36 0x2b8c50084890b4a) (w 0x1564651886f083e 0x105c2a88867036e 0x93c00c88630afa 0x325a02fc00105ae)))))) (q (q (q (q (q (w 0x17c03a886f0cea 0x6dc085885f02ee 0x20ac00c886310ce 0xd202fcb1f0066) (w 0x17244e4407598ae 0xa0a085c2f50ba2 0x15a44204177831a 0x15f45358b690c1e)) (q (w 0x1120c6cc5705ea 0xc342748841096a 0x1163708483090a 0x2f7455283491011) (w 0x114419837d1946 0x172c20985030c6e 0x23dc48c82830f6e 0x6343d087950d22))) (q (q (w 0x10bc064810b0ab2 0x315c2be82f50a3e 0x42e2098502808b 0x128c3db855900b2) (w 0x11662b80451062 0x33dc01c80650021 0x16424885dd0bc6 0x8220c6c4a30ab2)) (q (w 0x104c27480b517a2 0x120c37040b58ab2 0x22543e280b5032b 0xcc00c8045031a) (w 0x1bdc01a404580be 0x17a022c05f008a 0x315c3f2405f8dee 0x643eb8035016b)))) (q (q (q (w 0x6602f80450066 0xce3f080010fc5 0x6600c86e90039 0x9841778313059d) (w 0x23ac3cb89f0808b 0x178c4a3405f8afa 0x129c24b800a831b 0x1aac21d8684835f)) (q (w 0x121c24288f911ee 0x23cc37086dd0dca 0xbd420b80eb0192 0x147c0dac00105ae) (w 0xd400c81b9919e 0x17b42ad8925115e 0x4b405c87d28393 0xecc1eb87f1087e))) (q (q (w 0xa444f582a309ee 0x30b43938289051a 0x15644578001085e 0x2e630f84f9163e) (w 0xf9c228826708fd 0x11645f48109189a 0x1cd439586ad11ee 0x6dc28f8b91086e)) (q (w 0x4b60758417053e 0x113c11e804d11d9 0x13e400c829f1532 0x11f4120814483a3) (w 0x87429d832d03fa 0x2d7413780ef0226 0x7441c0837901da 0xd5c3f8812d017a))))) (q (q (q (q (w 0x187c3a880b90696 0xa7c2f684fd09f2 0x72442088cf104e 0x2e62ac8019115e) (w 0x2d6a077c24f101d 0x1dec40480ef02e6 0xb5c21785ed0e7a 0x72442088af0002)) (q (w 0x2022089c8bb0ab2 0x640898c4d06d6 0x15644578417085e 0x201c0f8874c8227) (w 0x15f407787770f2e 0x233c14f81b70b36 0x724420800105ae 0x22bc20b80eb08aa))) (q (q (w 0x7c4587412d8032 0x3ac22a8797100e 0x416b857d082e 0x2fcc389834082e7) (w 0x5cc37586c30552 0x1544127853902c2 0x416b88cf0afa 0x105c075845507ce)) (q (w 0xf9c096825b031e 0x210420b851f08aa 0x6445780eb0392 0x2fca096c36b0ab2) (w 0x93c1f481f1174e 0x201c3bd857d0aa2 0x1ce439e86c90f2e 0x6dc28f812d0e82)))) (q (q (q (w 0xb5c4678019053e 0x22bc0e488410002 0x2e408984f31176 0xc540c88646825b) (w 0x141c0b083e506a2 0x3bc28488690a4e 0x1dec084857d0aa2 0x1cf435688eb0f2e)) (q (w 0x4b422b87410e72 0x2e445d811309e6 0x233c14f81b701d6 0x416b84170032) (w 0x2e60e48841115e 0x2e401a81b9115d 0x1c3aa40b98032 0x36e45ee839f00d6))) (q (q (w 0x2e41be85591896 0x1d544a587f08227 0x2f741cf83d50096 0x13842718b5d0ae6) (w 0x325c2ac8c4b023e 0x216c2f1845d128e 0x17b400c829f0226 0x1f4205cc0b906fa)) (q (w 0x124c5ae411380e2 0x22842128379129e 0x13941cf412d8172 0x156464b812d02e7) (w 0x13941d0412d8226 0x5cc1c080ed06ba 0x22842ac8c97025a 0xe82096c1130172)))))))) (q (q (q (q (q (w 0x3b41ae833f1b72 0x2e445085590702 0x77a0b9c12d0226 0xd7407681b10bc2) (w 0x62c0b9839f073a 0x44c05c88a10ab2 0x5cc52187f082e7 0x4b605c88a1025a)) (q (w 0x5ce14f87730599 0x2e445080b70fe1 0x5cc31f88d700ea 0x16dc45d812d1082) (w 0x17b42ac860b0316 0x6405c88a1192e 0x9bc068829a80eb 0x15642c5860a816f))) (q (q (w 0x1d405b812d0bda 0x6405c88a10316 0x1b4034875480eb 0x42e2ac810a816f) (w 0x42c076835d0c9d 0x1d405c88a10ab2 0x2dc3e840b98fa2 0xe7a03ac0750172)) (q (w 0x2e61ce825b03b6 0x1641c0806b0362 0x4b618b81c48217 0x38432a86ed1975) (w 0xc5c22e8463096a 0x1e5c5b441738b36 0xdf40b9825a8323 0x5ce2f180190bda)))) (q (q (q (w 0x6414f85ed02ad 0x24ea0abc55309f2 0x6dc18b87370b4a 0x6e62a8824f053e) (w 0x6dc152812b0551 0xbb444141c9853e 0x2884282805e83a7 0x2bf20edc7970afa)) (q (w 0x63442d41ef95b2 0x27920c6c019053e 0xcac0a241f58ce2 0x28dc40041ff8116) (w 0x33408681ff0342 0x49403c81a0840b 0x4419c420983fe 0x15640e888fe8417))) (q (q (w 0x1bcc45a81c883a3 0x1224335873705ee 0x15f42a888830f42 0x202445184f30372) (w 0x156414f81b703a2 0x20cc1278893114e 0x84e00c8075062e 0x38c4ed8b9909a1)) (q (w 0x122417b86f30d92 0x154444181e90f42 0xa7c0db81b90afa 0x93c3f18317114e) (w 0x322c1768a6c8373 0x4340a441e9862e 0x8ec11c82a901c2 0x12d42cd853f031e))))) (q (q (q (q (w 0x23e448c88df0ca2 0xd1408e81e90df2 0x228c27c81570ea2 0xde41c083650372) (w 0x184418b87e30426 0x224c4198ca300ea 0x15645228019101a 0x52637482d70bda)) (q (w 0xc5c07583bf0df1 0x6bc08e834482af 0x7a64f483b08373 0x13dc49c810d081a) (w 0xbb40dc812f0252 0xe041b281571916 0xc5c00b836b06f2 0x6e60fd8bdc82af))) (q (q (w 0xb8c5ef81e7125d 0x156408881b901da 0x96a0f3c10d0032 0x13432d813f1472) (w 0x2f5c171804b0092 0x292024c5590372 0xd240398bc703a6 0x6e45eb804906ca)) (q (w 0x17942f181e70072 0x55c0e888090bba 0x52416b8a450032 0xd4374855900ea) (w 0x19ac0954049849e 0x15f42a882070e2e 0x1fa43f28417072a 0xa7c0db82f70fc2)))) (q (q (w 0x93c18b861101d6 0x29444187e4814b 0x640e8880909e6 0x1ba416b8559148a) (w 0x93c03a80350292 0x382c1d340a58092 0x23e448c8797054a 0x6dc19b86f90df6)) (q (w 0x4ae18b8611053e 0xdac3f087e908f1 0x6dc1278049014a 0x52437482d7053e) (w 0x1d400c8317006a 0x93 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,1769950938648330244),(3,15503909011),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,163),(12,16711999542),(13,11474338740137988890665),(14,16913473660),(16,8191336271656663662749),(19,936845489248256133),(22,9187519001181854236820),(23,6235476935654773530676),(25,139102583947420),(26,1474612),(27,127008962437301),(28,137453652033693),(31,1153060607190745174),(32,9335079421529151479956),(33,188022797295683),(34,4685927890723740713001),(36,76775977064526835844808745),(42,1112516666678870180),(44,120960574529670),(46,1139537711398051893),(47,15385147564608570490916),(48,9298280536465791951029),(50,1802447),(51,38387896251253052989415479),(58,139654688727166),(64,74961518311344329976946836),(65,1044949475913965701),(72,1148538314254688406),(73,136354073288910),(75,113260906021007),(76,1026907036435193956),(83,572025879065452597),(84,1130507972356915350),(86,945894393560854487196821340198),(87,169330495414325),(89,3800484172986658922518),(90,1026906485336481833),(91,1143994579432841342),(92,70126220915304127504908423),(93,1026942221612621924),(97,1044962114592628775),(98,1842008535035191302),(101,4058770141607484588068),(106,122060220833949),(110,114852565035843692616187925),(111,16644825292),(113,170428463505427),(115,1787965339640979460),(118,9798992004),(119,1657393389731881001),(123,1044961021591363717),(131,1540300897656692758),(132,1261054627659563013),(133,70126220924322325030314141),(135,140752253984913),(137,139649319247998),(138,981889732597473426),(140,9298203974172413665476),(142,121509860581523),(143,74357498235999620791976104),(144,779215654804922503),(145,115465624213968196417077318),(149,314474552231114794013781524502),(150,4686035977664687677460),(152,5792975780109901430917),(153,14429601924),(155,136354274590877),(156,14295867540),(157,7674737338108901113989),(158,15385134050510213914643),(161,855785096552194183),(164,9187518997883252023382),(165,936828446482432135),(166,1144051210187161700),(167,1616862093402497118),(168,15369724117),(169,139104933036264),(170,139104932782237),(172,9187586534833151721620),(173,1035944469373296661),(183,67102135271651103778979985),(184,136354207498444),(185,616564265785075222769763868725),(187,114859316620748507757060116),(193,8560320687229130711209),(195,810742502202318980),(196,1026915284316102788),(197,139649050722388),(198,1121523315238043798),(200,1878070871991296060),(202,121504424173621),(205,139104932815063),(206,140754468642964),(207,17181958351),(208,9408654724793481052317),(209,628943061603883831368224251945),(210,120407060562062),(215,121509860581509),(218,3911169158622877245493),(219,1491011),(220,127557980176517),(221,819750800968704134),(222,1035923583082487942),(223,1035927981531652230),(225,1603340847884836932),(226,38388006738039069622050836),(227,14295474309),(228,767554863178799545422083964932),(229,139104932782264),(232,9372067512760630034600),(235,7181353014),(236,77078245480481431263568022),(237,126038375674401963039825980),(238,114856144177139580557844605),(244,584374197137547156014759035014),(246,4686036001307274739760),(247,9076843046387410665607),(248,1711436585126027349),(249,14765711505),(250,77078356174465468966076578),(251,14056914439506230026281),(252,17114800273),(254,102266259734690),(255,1148539962515472529),(257,1022569606016082725675769102377),(258,77077212170041940461641873),(260,5172564151134810639860319990743185),(261,119860593524882),(270,70126147164347284642439316),(271,13577375654783446548521),(272,16980353108),(275,31433842382078812067364872),(278,3837386685926659776553),(279,140203236384913),(291,140202028433565),(298,9445872501804106473676),(300,11879645328),(301,1071984270166769830),(308,9076626847213997441172),(312,8191165102431874957444),(318,9150630004536279687270),(319,257509664014224383754369138696),(320,4612149944718371233828),(325,56827052665885706046669436494558019606),(336,8194856082979735404881305390972934),(337,9298203974172413575364),(341,31435871731117794966036518),(346,105014636109975),(348,855785096552431766),(352,828761848849604741),(354,1040435979809628329),(361,9445881518899636977883),(363,2064508),(364,127008962699430),(365,9335178530960543686844),(366,1657385142991847465),(367,574473397570477072627467960454),(369,14631444615),(372,1387190602873348146),(373,13134545706772720951337),(377,8458022326779394266463513256206342),(381,1026918033095172228),(383,1040435979809603719),(386,1139514621721690274),(388,140201625510042),(389,345766600184131144211914600390511276654724),(390,17114800348),(392,1540287703718486023),(397,1720444884026351671),(398,314473646274736963223181254703),(401,140200551743650),(403,77078097834466849771208861),(407,4685936921013343674409),(408,14765645969),(409,1148555360443424943),(410,139104865722574),(413,32040223973969267557703684),(417,89468406614608024390909960),(418,896305396087570564),(419,950348591616016516),(423,113809185407112),(434,99516339626118),(439,462804790350093481308189430282135533568004),(441,38388006922709196950126668),(447,986405429000249492),(450,1603350193733673028),(451,1139528367697362984),(452,1035945575865442438),(454,1121531562716225717),(456,8560316192426536075462),(461,1616862093603823717),(465,140204713124072),(468,959367887847760005),(469,224857241894961),(470,15053020595190753755202),(471,7932928714644005372054),(472,923326993851793540),(474,932334193106534532),(476,17114505373),(477,14631444686),(479,15237402456538739040278),(481,77078245444448234050519202),(483,140204377366732),(485,139102919499972),(492,1035950524204638342),(497,950363987329343654),(500,1657384043480211527),(503,1153061707239317711),(506,1153043565163176081),(519,112710479126663),(524,1139536064345972893),(525,1044949476651892871),(534,139104865665236),(550,108202919607636519708975187),(551,75264155684695099590377606),(559,122060220711062),(562,14430101654),(563,1148536116372553878),(567,1711436584656011315),(568,1400689310013571134),(569,1531276106215890964),(570,140754468716701),(573,33249445004552116728627268),(575,3763487110841554223108),(580,572025879401029680),(581,191323345494100),(582,8458012418422712550114701357514758),(583,307041169708493863709275947074),(590,136905774383158),(599,609138741132487128346504085672),(600,1139536613564719249),(605,32040039506532928642973762),(606,1030089729150913121985339998212),(613,140754602819791),(620,4650222659586080175621638772194707298239266894),(637,15436906723),(639,1072182113098154825430533054484),(640,13208337187768711372841),(646,13134644787616005259300),(647,139104932765844),(648,11437445226701668032534),(649,1139527816062607517),(653,14698586320),(658,76776087731462879719243830),(659,208915598770235),(664,7261711771709942363216522530062439),(666,2256099848174853617755014528079052105544536974698675126318),(667,1715922041267961924),(672,13208364209366676987945),(674,1031445275242471588),(675,8781690632659889864870),(692,140204511797431),(697,1121523315238371524),(698,999903581418184846),(699,136904567070889),(700,38387896242240905932324934),(707,140754200338615),(708,9445872497405590012092),(711,8560320698775479427205),(713,1107986675685154966),(714,138554371768492),(715,140752388325583),(716,138554371571884),(723,1950105371922587701),(725,999912929481638033),(728,113812205387921),(730,1144045712361316558),(732,77380587539281739945459892),(733,139654017433774),(742,65894242622850079749456006),(745,101717040758837),(767,4686036001304657494064),(768,4685968444562810036279),(771,140204444147893),(772,114358941220999),(778,3210116313280722427957),(780,1616862092596797462),(782,9445872504553489522901),(787,9408979023552291987618),(790,810733704968315012),(794,6267579042081335271672296522612780),(800,140752388325581),(801,32040297760945562395926534),(802,487302628465918862921509093492559708536876),(803,3210116313280856645670),(804,139105066983620),(807,127556503347336),(809,1144032512986611838),(813,9187519005579833639119),(815,32644797613767974040444964),(816,1035927981732978822),(818,8560118005452542083121),(822,127008023134415),(829,17114800297),(833,117111143178387),(835,1842008532686258180),(836,6678482521300979605589),(838,4612100396326377136148),(839,2150190453584585897409895756611588),(840,3547445),(841,140204713033943),(843,37782953658532082238308398),(844,1121524412534521910),(845,33551491928950896100589612),(847,9187478468785342161058),(848,1769972931565568044),(850,65894242622850078675615876),(858,136904567087273),(859,262460819745340580137078677510),(860,33249260523574189116170278),(861,13208337187768913027151),(867,572025878461734967),(868,3547433),(870,14499618272979467206722),(871,8560325195776425787526),(872,139104932765880),(875,14942340130748496445506),(877,1878068121400131634),(879,140752186900637),(880,68725651447861),(883,125908376854676),(884,16980582631),(889,3547447),(890,824258248953725061),(895,3547457),(896,9187519006127777194121),(898,1720444883556851799),(899,119688268305299409180672066),(901,1837514832556367876),(902,3219805),(904,3252551),(905,3318087),(908,140204444393629),(910,990878239617605772),(911,3318097),(916,7674638263316420632718),(918,140752388268237),(919,67102135280663800927461526),(920,127557309071431),(923,38388006954236044078727216),(925,3449175),(927,17181614285),(929,32039965719555534293139522),(933,139652876697726),(934,38085074455495893286748226),(935,9445872494653052428372),(936,1044961022799421573),(939,963850593599782998),(942,3449189),(943,3481957),(944,76170886956420411942215844),(946,139103657238630),(948,3449191),(949,3481959),(952,1396163717401862163),(953,120960574726291),(956,33249445004553216239992870),(957,3481969),(958,136904701681848),(963,80274013601924),(968,51177427936563469212387987540404125700),(969,68915560935102388437680265),(971,3416445),(972,136354073264332),(977,1724939137671037008),(978,963870387023831186),(985,1711436586065436741),(997,210015244632123),(1007,1144014372185038888),(1013,1121522215592526022),(1017,14020088513050339352625),(1019,981902929958592674),(1021,1612358492500041798),(1023,140202162667718),(1026,130857387729111),(1028,628948804149573897389529006278),(1033,37783433336941040001228877),(1034,9445872513898734330066),(1035,1148557008637190350),(1037,140754468716763),(1038,4685959440113609506864),(1040,1121518367436087494),(1042,1121514516997644423),(1059,16644120616),(1065,1044953324942975138),(1069,9187519004480523124904),(1070,828761848245551251),(1081,307041169708493863709477290050),(1086,17181630671),(1087,824244503850303620),(1089,4686036000205011607600),(1090,98966516506685),(1092,136349240836228),(1094,38386863152510234679238678),(1119,1720444885033345118),(1124,15385147574503235821645),(1128,1044961021591658632),(1132,9335178537559157022781),(1133,9076653869361651949718),(1134,6936804533563372576901),(1136,1540282755446382614),(1139,4686036001304523235376),(1141,3416421),(1143,2576175536713622981926657091674158),(1145,1387155418501275701),(1146,9298280535365206507668),(1147,3383639),(1148,3383607),(1150,131401304367238),(1152,1720444884832018494),(1154,1265559329550417942),(1159,1720444884832018526),(1160,138003474981012),(1161,122060220711091),(1162,93394205601241853764010037),(1163,314473646274736963220564008998),(1164,3383679),(1165,3137917),(1167,117112082702469),(1168,1135044011872788693),(1169,37783433363966486458892368),(1171,13208364209916567396422),(1172,140754199969961),(1173,1139528367697477686),(1175,14899847325),(1176,1441220604396478512),(1177,140204444549304),(1178,4686036001304657494057),(1183,1148519072331612310),(1184,3416405),(1185,38387896273771601955577894),(1186,17181671631),(1188,3449173),(1191,14295908557),(1192,1472735356159115308),(1195,1720444884831944759),(1196,140754199945385),(1197,1153060607727673552),(1198,14647034586384019038212),(1199,4686036001307274739750),(1200,1112492474403037332),(1202,999903581216825479),(1203,139102919516317),(1205,136905774579798),(1207,33249445004553216240173104),(1208,136904768422071),(1210,262470492037476332793191841836),(1211,4686036001307275018281),(1212,140754199961781),(1213,846777897163399315),(1214,38388006954236043609112624),(1215,136905707946153),(1216,120960709206164),(1217,70125040170545079710187655),(1218,572025879065829446),(1219,4685936921015491158054),(1220,886463599641382996314285588558),(1221,3121509),(1223,105015844151461),(1224,3416373),(1226,138551150108828),(1227,98966516703367),(1231,999919526551462030),(1232,9334881264245931221125),(1233,7047480483959836647565),(1234,3514709),(1235,136903627546793),(1236,1148557009912398008),(1237,41542878107970445532528149560772698246),(1238,17181671569),(1239,3383655),(1240,13577299093589848334373),(1243,15384967400829514850324),(1244,17114800312),(1245,17181958352),(1247,74357276821027540949966995),(1248,1139536064413335652),(1250,15237506058024618049606),(1253,1391681012522254396),(1258,1400688211777126460),(1260,3121463),(1262,3726512548007385571366),(1263,1715941285405974590),(1271,77380661402821424854696098),(1274,936845489248239751),(1275,1139510222064353420),(1276,7674768858908179153032),(1277,1396149423549374502),(1279,3514711),(1280,1711437685778587740),(1281,140752388325521),(1282,1333121018595975206),(1284,1396185707164639270),(1285,1387177410411552821),(1287,833265998501306502),(1288,1040457423171911813),(1290,208915598884909),(1291,1711436586065240109),(1293,135254628819094),(1294,1711436586065633372),(1296,126035128867289459990233148),(1297,846777897163571333),(1298,1531305793096949828),(1299,846777897297813668),(1300,15237573608719084118071),(1301,8449437548707872874653),(1302,1783483730447679532),(1303,37783433354950489835978772),(1304,2535563671855448907461402672087084),(1305,9187302802008508219542),(1307,851279847053607069),(1310,140751783829649),(1313,120960574529683),(1314,136904701288617),(1315,1121499673590669476),(1317,1121500773102297238),(1318,51081027052380305136082983),(1320,1121531562514907305),(1321,3481897),(1333,1711436586065690677),(1335,7674638263315883761806),(1338,7748456756011550802067),(1339,1819524075560099884),(1341,1711436586065633340),(1344,122055791108238),(1347,38388006945228844958466096),(1348,1720444885033271351),(1349,13208422760010325221414),(1352,14765711568),(1354,9187519006129790566568),(1355,120960574455877),(1357,8117414164280441471121),(1360,135254628819142),(1363,1153061709118619838),(1364,136905708314808),(1367,1603340847884836900),(1369,1112492474403037348),(1375,8560316187478397616260),(1377,17181630672),(1378,140751448678557),(1379,140752186957981),(1380,138554371571901),(1384,846777897163235461),(1385,76472675441738631538253972),(1386,1035944471051493460),(1387,1035945576267300947),(1394,140202162569366),(1396,96766755192968),(1398,9150521906049991196817),(1400,8449437547608159715461),(1403,9076626847213997645974),(1404,13208364209916567396390),(1405,8523251547150365401238),(1409,68914527674210739403849766),(1410,8117414159882394960005),(1411,97318457376933),(1412,1711437685778513980),(1413,1071978770998018193),(1419,1720444885033402430),(1423,16711999672),(1424,16711606441),(1426,564567155771016743521914953876),(1433,7859209291242790887558),(1438,118209647976595),(1440,136354743525417),(1443,108202698242202934377373737),(1444,990909030104211613),(1446,1396163716931960851),(1447,140202162667727),(1449,1396185709312139317),(1450,1148555359436914863),(1454,1144034165945630846),(1455,936845490053587077),(1458,1148557009912447198),(1460,1711437685778587708),(1461,114857251049340193007632444),(1467,9150431836806961201300),(1473,126035128849273411609469005),(1480,770030744659466993303550083092),(1483,1657381842846081063),(1484,10920940921525859852293),(1495,37782769240641937905057845),(1500,1616826354777866278),(1502,1148557009912430780),(1504,1130504673687797908),(1506,8560118005444689322021),(1507,564557484106178380711255556244),(1509,4685743240939995267094),(1513,135254360342735),(1515,8560316187477793636484),(1518,127557309087877),(1519,8560316187478465282246),(1524,1261055727171174407),(1527,1720444885033402462),(1530,75264192551169895716790429),(1531,139654017458350),(1534,122060220211335),(1535,1396172513025081391),(1537,13208337187768711651407),(1538,13208337187768711438383),(1540,140202431144134),(1547,2097359),(1549,139104933036216),(1554,7342560826347343609896),(1555,1720444883556876350),(1561,609136019573626447386241253544),(1566,120960709206212),(1567,126036604683378749644513372),(1568,125908847075538),(1569,1035925232349929606),(1572,8449437547608159789189),(1573,15503941847),(1574,1540278906820018231),(1576,1387141674270367764),(1579,68726255165481),(1580,120960574963845),(1581,7268863942938726662278),(1584,125908847091925),(1587,120960574529669),(1588,14899970193),(1589,1148545463832297679),(1590,113812205592726),(1592,1108007568822427798),(1593,125908377288852),(1597,140754603065534),(1600,1761415),(1601,1108003719927685270),(1605,175926021685289),(1606,13134550210372281212969),(1607,140204713124015),(1608,959381083127947397),(1609,9408875406123427233942),(1610,36875853429412795251048468),(1611,17181909223),(1613,8560050433308336906277),(1616,140204444664037),(1617,17114800360),(1618,7932955736241568268438),(1619,140754200477925),(1621,1720444884832075831),(1622,1396185707164614678),(1628,17181671519),(1629,1396185707164639254),(1634,1616862088905768998),(1636,2576128491667288936085707345477676),(1638,125908847075476),(1641,125908376780947),(1648,139654017433777),(1653,59243416400319521383055493),(1664,9187523484987318648886),(1667,136904768413865),(1669,828762948495548566),(1671,120960573808661),(1672,950360688592978068),(1676,136351858475049),(1680,1400689311288770615),(1681,4685936921015491215398),(1682,1720497661725851751),(1691,116558701961237),(1695,846777347407683748),(1701,1396163717401862197),(1704,1720444885033345086),(1706,4686036001307274756144),(1708,136904567349432),(1715,1012738319093439253098075930628),(1717,819750800968704151),(1719,8560181060245908717704),(1735,1387164214124453908),(1736,139104932528297),(1741,227056332455986),(1745,1107989974287311011),(1748,224308828561485),(1749,855785096552456327),(1753,981897982156128310),(1756,139652608172158),(1757,1035947774888738918),(1759,981897982156013608),(1770,13134550211474074664996),(1781,105015642783906),(1782,76472675441733133644497041),(1785,119860593524892),(1786,136354073288849),(1787,1932095923027591238),(1791,175926021685295),(1795,1842018981268070406),(1797,1720444884831682607),(1805,136351724003460),(1807,623991905946860888497117528197),(1808,101717107875892)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753178 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101c1bc81d10cb5 0x13a420987b6814b 0x2946df849702af 0x223425a87d7125e) (w 0xa7c02488310fbe 0xd40a480eb148a 0x2f7a024c0750032 0x722052c55903a2)) (q (w 0x19d402441098212 0x90404f4049992e 0x27a0a4cce10b76 0x96c6b58a0f0476) (w 0xf5402580730292 0x6e42b9839f014a 0x328c625811f09c6 0xdf40c685e308ba))) (q (q (w 0x6414f804910b6 0x15643058c97148a 0x42024c0350bda 0x138c3b980ed0a36) (w 0x29648f894f09c2 0x47e27484130f61 0x44249844301ae 0x325c02480a5129e)) (q (w 0x124c00a40a5806a 0x253c05280ed0ee6 0x29601a8049123e 0x1e9c3cb8a010fc9) (w 0x100404781ba8293 0x524655408f84b6 0x23c2cd81498c22 0x1dcc24184e10946)))) (q (q (q (w 0x6414f80ed00e6 0x18400e8c97148a 0xe7c65180750dd2 0x23e1bc8559080e) (w 0x166c24184a30291 0x13412d83fd09d2 0x101c1bc839f011e 0x18400e891f014a)) (q (w 0x156465180750dd2 0x18601a80490032 0x7bc01680d9068d 0x10942f185590bda) (w 0x101c17185cc805b 0xde4005408f881a 0xb41a3844f093e 0x108c212808f03de))) (q (q (w 0x17b400b80610bc6 0xd45228019053e 0x1a92016c0490ab2 0x15c05c40498016) (w 0x93c095404b8096 0x274108808480af 0x39c0e440618142 0x47424b820a810b)) (q (w 0x5410540a5894e 0x172469082a48173 0x287206cc3170ba2 0x39e243834d0a6e) (w 0x190c23f80c708e5 0x252407182a9008e 0x1e543cd86f3077e 0x122071c0eb0f42))))) (q (q (q (q (w 0x31c1b740498022 0x302405c411d8182 0x6ac1cf83f317ee 0x201416c81830e02) (w 0x6414f837d152a 0xb32095c77d0ab2 0xfc412d839f03aa 0xb413c829f07fa)) (q (w 0x11742ac860b0032 0x15ca0a4c5ed06fa 0x60e1aa8c3d079a 0x6363088d211975) (w 0x105c2b8856f1929 0x6d612f80c9036a 0x6418b8ca300e9 0x18443f9818c8377))) (q (q (w 0x1f0449881f900ea 0x1bac47c87970df2 0x3ac0da81bb1a96 0xbd42ac80190a3e) (w 0x726374801d005a 0x6ec0fc81c500e9 0x72444980c90f86 0x156400c802d05ea)) (q (w 0x16ea0ddc6e9003a 0xedc0a8825b0616 0x42c1c081b100d6 0x42e25181c700b2) (w 0x23d437581910fc9 0x1f8c05e8b530272 0xbd413c810b038a 0x15646518075062e)))) (q (q (q (w 0x6401686e9003a 0xa7c0dd8b1f059a 0x42e01682790032 0x60c21081490171) (w 0x7540b941499896 0x328c166880900ea 0x6414f85ed0c16 0x5245eb802d04f2)) (q (w 0xdf462581b90256 0x13c200cc5590216 0xb605280390776 0x184417a891511e5) (w 0x16f44ea4075862e 0xbd45e58b53031a 0x2e2085c61101d6 0x43c27589450982))) (q (q (w 0x120c3ca8a008257 0x6d452682a68293 0x185436e88f91b36 0x3ac12f82f511e6) (w 0x5ce20b800105ae 0x19d4186819f0149 0x131c1f788168307 0x6461658034831b)) (q (w 0x1f1a0dac6b50fb5 0x246c5b441bb80e2 0x22140e8c8bf0393 0x1f943f885f1071a) (w 0x640da87db0fce 0x742b284b50cf6 0x6405387e6836b 0x1e1a0e9c01d006a)))))) (q (q (q (q (q (w 0x1c403587c10ee6 0x116c1b5839f17ba 0x1f8c07580d911c2 0x255c3d4873b0b3a) (w 0x138c27087e70c22 0x640e98959134e 0x6d400e8565096a 0x1ac4c1839e81b3)) (q (w 0x62c1d4877301da 0x138445786891142 0xb2c4ac89a709c6 0x1fc20dac8cf0aca) (w 0x123206cc67b01b2 0x324470804301d2 0x74e26488a28087 0x74c35a8d5910c1))) (q (q (w 0x324021828283a7 0x217c35a8b6a8087 0x2c84490886283ab 0x74c02181d512fe) (w 0x1a443cb873b16d2 0x12d43d787a70f52 0x103c1c44043803a 0x6ec6dd87c7073e)) (q (w 0x243c26484cd0986 0x36425a80190086 0x184449484e30aca 0x7444314043803a) (w 0xd42bb8b211a02 0x159400e84b50086 0x10c4b8886e8087 0x36ca021c5650cf6)))) (q (q (q (w 0x130c209807111a2 0x2da43dd8863099a 0x21bc45f87a70f2e 0x159402182c910ca) (w 0x7433d84b50032 0xe7c1b585248087 0x1ac5908d0109c6 0xb2c2b289590aee)) (q (w 0x23744bd80ed0cf6 0xd416580d905da 0x10e00e804305ea 0x261c5578bc51aa9) (w 0x1e9c47583170afa 0x1b1c45141bb917e 0x6ec0da41d39176 0xb2c2b284b50a96))) (q (q (w 0x231436388a4836b 0x15dc4d381d3036a 0x12d433d8019006a 0x74e0e48a88836b) (w 0x1e5c51080dd0505 0xfa449340dd9322 0x7c42438a310d36 0x152c2be86390a4e)) (q (w 0x7542d387a083ab 0x1bac3b3877717fe 0x97c14f81b701ba 0x5ac2a588cf0afa) (w 0xbd400c88c50502 0xa0c68781c283ab 0x1e843cd86910eba 0x1f440298ae883cf))))) (q (q (q (q (w 0x7ee035824503be 0x17042e283c10d35 0x1a4417481da840f 0x7ec103877f0eee) (w 0x29ac31c85270c26 0x2284251805903ce 0xa040ae816b03aa 0x15f40e988c50a96)) (q (w 0x159414f81b70032 0x22ba0e9c2f504be 0x22820edc1730992 0x19ec490896b02e6) (w 0x76e33d81da83cf 0x76c450818b0a89 0x22ec0f38ca709c2 0x7402181b503a6))) (q (q (w 0x76e06c867b096a 0x2f406486e7112d 0x29c18b81c51162 0x6d417a81d303b6) (w 0x7425a867b0032 0xfa021c04301b2 0x128440a403f899a 0xc5c2388b5281b3)) (q (w 0x217c44b88a1036b 0x17bc01f800101b2 0x181401a85d50bb2 0x19dc2b28b2112b2) (w 0x12d433d80190086 0x1c4c1008a76807f 0x26246a88aaf0b82 0x300c48c875d0ef6)))) (q (q (q (w 0x248c3ca879b0f3a 0x16741cd84f51402 0x10e308854b0afa 0xf9c4c487110e0d) (w 0x74e1f384ba81b3 0x113425b86010a69 0x2be40c784f50376 0xe6c2a586bb063a)) (q (w 0x1eac3bd87a711d6 0x76e308859d1956 0x79e27a854b175d 0xbc2bb854b1175) (w 0x644628173006a 0x1f420b9c67b119e 0x15941d081fb8826 0xe2c55042018cf6))) (q (q (w 0x3dc329420b9b72 0x286c00e81d51176 0xd42f785650336 0x75400e4211934e) (w 0xf4445d84e70cee 0xd41088b5d06ae 0xddc2f7820b134e 0x15942f7820b073e)) (q (w 0x5cc45741d59142 0x19ec01f88a103aa 0x184c3a141738402 0x17145d78a6b0782) (w 0x77c1658245006a 0x14bc35d818f03c2 0x1d7c4d787770f3a 0x15f40e1875911d6))))))) (q (q (q (q (q (q (w 0x256a0e1c54b09ea 0xdac0e1801d0cee 0x644628565073e 0x10bc0c588cf111e) (w 0x75633b881a8387 0x82e34f84930fed 0x7ec1cf81c3115e 0x5cc1aa835b1176)) (q (w 0x159401f82010696 0x21720b9c67b104e 0x5ca0e1c2cb01a2 0x372089c67b0226) (w 0x3762be879708de 0x19ec0898d0710dd 0x63c33241138aca 0x218a0b9c95f03da))) (q (q (w 0x11820fdc8b1014e 0x13a2100c42901ea 0x29c3dd8413032a 0x6540968864832b) (w 0xfc17a80c90032 0x4b600e8b210226 0x18142f784750065 0x159401f812d0cee)) (q (w 0x76c4338688825b 0xba0cac1b70a96 0x654459886300ce 0x192017c611006a) (w 0x24bc6dd8a010906 0x1f9c25c803901c6 0x219407383170d8e 0x105c01788bd1162)))) (q (q (q (w 0xe6c06c402f8c22 0x10c2ce89850a96 0x229c45281bb09ea 0x176401788611146) (w 0x25fc0db801d0baa 0x15dc4d38b211b22 0x6409680350596 0xbe0898565007e)) (q (w 0x225442f81db0039 0xb2c2bb8b211b22 0x6444b88710aca 0xa040ae817280cf) (w 0x15946c8801d05ea 0x38e33b847481b3 0x217c085801d0fc2 0x225c06c82c9025b))) (q (q (w 0x5ce03380350032 0x5cc44a86b50259 0x2252033c067006a 0x217c16486b501b2) (w 0xd40a9801d014e 0x19c44985ef134e 0xfc00c802f112e 0x82a017c1130aca)) (q (w 0x1084410894f002e 0x23d407b827080cf 0x159400c88650a4a 0x2d4c3f140d99642) (w 0x7743d086f301b2 0x101c251862900ce 0x124c05c83fb06d6 0xfc33d8035093e))))) (q (q (q (q (w 0x78a06cc02f0226 0x85403081bf04ae 0x316c0e1838f132a 0xea459983b5088a) (w 0x159400c80d90596 0x128c00b86291642 0x2e41fd837b080e 0x366017849f0926)) (q (w 0x15941cf80710f61 0x10f404180ec81ef 0x3dc1bd80d9084a 0x127c24980b9080e) (w 0x20e2b2802f0946 0x31041d08425011d 0x2fd206cc35b02a2 0x229207bc5650596))) (q (q (w 0xa02085c0a70216 0x21944af81ed1936 0xd417a81fb0216 0x3b403580d901ee) (w 0x20c08f81c71486 0x2c840898019002e 0xfc2b2802f00ce 0x1cb42cb80b880cf)) (q (w 0x7433b84a103aa 0xbe01f802f00ce 0x9342c0816b0195 0x19e6518840807f) (w 0x36fa041c5ef1541 0x13c4275840d097e 0x17d416940f790fa 0x17bc2108bd28217)))) (q (q (q (w 0x47e1d982548227 0x642f584c105a5 0x5ce24c811e825b 0x16aa0caca230069) (w 0x26c428441bb89ba 0x6441e41bf8b02 0x163c61241c3906e 0x10942f183970742)) (q (w 0x1cc20e3c35b0882 0x18446df857906ae 0x13a403280670986 0x35c01a41d58abe) (w 0x76e3eb82f501af 0x19e42ce8019106d 0x17c40ac41dd9082 0x38607080eb1056))) (q (q (w 0xd20acc2f50d19 0x9bc01a41e39496 0x82e181803483f7 0xd20bfc17f0069) (w 0xa5401a417582ea 0x84e14c80348423 0xd210ac2c10069 0xa5c01a422591b6)) (q (w 0x8ae16380348453 0xd2119c29b0069 0x237401a4239853a 0x36e13c80da847b) (w 0xd2069c0d30069 0x34401a40cd819a 0x8fe147803481a3 0xd20bcc1790069)))))) (q (q (q (q (q (w 0x9b401a424184d6 0x92e17e8034848b 0xd20bdc17b0069 0x61401a41818302) (w 0x61e13c8186830b 0xd212ac28d0069 0x289c01a4257860e 0x99e523803484b7)) (q (w 0xd2134c2690069 0x28dc01a426b9342 0x9be568803484db 0xd2138c3050069) (w 0x2bc401a427395ee 0x9de59e803484eb 0xd2144c7930069 0x2c9401a428d96ee))) (q (q (w 0xa465e38034851f 0xd2149c8250069 0x312401a42959456 0xa665998034852f) (w 0xd214dcd3f0069 0x2bec01a429d9566 0x6860d08034854b 0xd2153c97b0069)) (q (w 0x144c01a42ad92c2 0x1060208034855f 0x17215ec7510069 0xb1401a405d84f2) (w 0xb0e13c85b88583 0x18b2162c9790069 0x1dcc01a42c784f2 0xb3634180348597)))) (q (q (q (w 0xd2167c6070069 0x87401a42d585be 0xb661b28034843b 0xd213cc279132d) (w 0x27dc01a4037806e 0xb861d7803485bf 0xd2171cbc10069 0x1bd401a42e59a22)) (q (w 0xba620c803485cf 0xd2177c38d0069 0x82401a4205840a 0xbf65a480348413) (w 0x225a01ac0e10069 0x2842070c89d0032 0x16744c4430189f2 0xd5c1ee430389ea))) (q (q (w 0x57c143430580f6 0x3e4079875682bf 0x126c25680b8860f 0x80e10186c08617) (w 0x15a218ac18d1255 0x2ee42a043218c36 0x4452432b832e 0x974195832d81c2)) (q (w 0x2ef42cd82190466 0x27bc1388b65061e 0x174c64784cf154e 0x6400b83871382) (w 0x17ac60d802f0cea 0x63400e861b0a1e 0x742878321062a 0x6433a85eb194e))))) (q (q (q (q (w 0x16b419a862684bb 0x10b40c686930bea 0x19cc0ce8673002e 0x22220c6c25d11a6) (w 0x1f320cec0691922 0x1fb4251825d98d2 0x2e218ac139078e 0xc5433a812d033e)) (q (w 0x101c1dd419f8272 0x19d409689bb062b 0x8e42418c3e8643 0x2e0c4ba428f851e) (w 0x15f43cb81f11462 0x9b454d81a083e3 0xdb40cb82aa8657 0xf0c0f888c110d6))) (q (q (w 0x7ac1118b55046e 0x120c0f988ab0656 0x18e40b0860f0b92 0x221c463805f14f6) (w 0x8142098aed0afa 0x5ba02fc797099e 0x4bc0f580771c36 0x1b470d416f8656)) (q (w 0x46c0dd808d013a 0xb44194816f014a 0x17c1768209051e 0x2d0400b87970a4e) (w 0x15f441e87ed18ae 0x67c44e818d116e 0xc843e68413099e 0x5be036809c80bf)))) (q (q (q (w 0x2c2c1bd888900ee 0x103c0f4419f811a 0x7fc2ca81110f32 0x67c09b832b03d6) (w 0x17c3bb80ef0b36 0x1f3426782050826 0x5c41e8c570fda 0x63419088b70c52)) (q (w 0x914125823280bf 0x63613b813281df 0x9b4118823b0141 0xc54625810a833f) (w 0x13c2085c4c709de 0x21f409b8ac70126 0xb542f18c728127 0xe5c1d0804f0532))) (q (q (w 0xad4337404f859a 0x31ac2d6855d0a8e 0x11742f185df08be 0x9b20ddc37d0bf2) (w 0xa020f4c20903fe 0x2d3a0b5c2f902d6 0x1e5c0bb41ff8842 0xa41a241779322)) (q (w 0x1094047839704f2 0x31041ad80d9199a 0x10844a7408f82a2 0x4c4d5801481b3) (w 0xb1c06d846508be 0x36421085d518b2 0x119400a84bf18e2 0x36400682cb0156)))))))) (q (q (q (q (q (q (q (w 0x108462c80ec8157 0x4ca055c0ab1902 0x110c05580cf18ce 0x3d423240ab8842) (w 0x2ac24f8493002a 0xc6c0df8950802b 0x24643ae877b0606 0x1e543cd879d135e)) (q (w 0x13d42a58a01063a 0x1ca06cc6110b3a 0x158c5fe8029033a 0xd6c63982a30732) (w 0x235446980d9116e 0x108422588c710d6 0x17f446081ff07be 0x13143368bd30bae))) (q (q (w 0x2e418a87f70226 0x12842418421002e 0x54055849f0926 0x125425287f6802b) (w 0x2ae08680ec80e7 0x84a06cc00105ad 0xc5c19740f58bb6 0xc3c4ef8a6a8227)) (q (w 0x63c15f82b90482 0x1674308839b15f2 0x7246a841338afa 0x172c6628a8a833b) (w 0x72618b8917037f 0x1bbc48b876b1515 0x7fe18b8a090b3a 0x79a104c1971285)))) (q (q (q (w 0x108c02442238696 0x12c433c4049884a 0x28f419882470172 0x1f340a884a3062a) (w 0x33c66942458fda 0x91e03680ec819f 0x92e136817f0519 0x8ca13bc31509d1)) (q (w 0x604119427982fe 0x18d43d08a168303 0x55a147c6110d22 0xbf214cc7d70946) (w 0xc5427342a38946 0x7d62f581f48557 0xad62af85f102a5 0xc5402742cb907a))) (q (q (w 0x2104165882b036a 0x157c1ad83a30796 0x20cc00c88370fea 0x20f414c84b5002a) (w 0xb3618a84f08597 0xb5625082d182e6 0xb2e165883d0cee 0xa6425a86c71081)) (q (w 0x20fc00a88331056 0xa6426782fd8596 0xc7626782988637 0xbd418e81d11081) (w 0x20dc41a831b058a 0x20fc14c84b50032 0xbf2162c83d0596 0x133c162883d0b0e))))) (q (q (q (q (w 0x157c0e342c58532 0x20f416284e109c6 0x76c54b41c78532 0x23ac27081d1070a) (w 0x21040ee8bef0f4e 0xa6425a82c50cea 0x6441b82cb107e 0x71c41a41db907a)) (q (w 0x105c0ea41c783b6 0x1edc0f984131066 0x75641e81c71062 0x329a023c0470d6d) (w 0x20f40edc5ef0cee 0x20c406c883f1066 0x32820eac1d5038e 0x109c01c41dd8bd6))) (q (q (w 0x7540e142998c42 0x75425a815683ab 0xb162fe853083ab 0xd2165ca250465) (w 0xbd44708435017a 0x25043cb873b1612 0x120c48787a70f52 0x6441b841703aa)) (q (w 0x20f42af80670c22 0xd60e3883101b2 0x105c4a0879709b1 0x32417742fd81b2) (w 0x1f7c34b85f1145e 0x1e9c48087cb0632 0x120c27e882d05fa 0x1844651841703aa)))) (q (q (q (w 0x6441b859d01b2 0x19c01a84b9096e 0x71c418883d0abe 0x10a40348346806b) (w 0x845e981b9073e 0x1edc3eb8497014a 0x17bc65384e109ca 0x7543fa883d0abe)) (q (w 0x159a01ac0351066 0x1fdc0dd83910306 0x1fd42538497014a 0x13a42638035038e) (w 0x19d441e4067898e 0x19c18a8c4b05a6 0x70a033c5f5098e 0x75601a88350a96))) (q (q (w 0x70a169c4c902ad 0x20fc16984830086 0x112c01a88351072 0x3da033c0671082) (w 0x19e03384a90cee 0x20f207bc3151521 0x120c0ab406780ce 0xdc41d68e07145e)) (q (w 0x261425b84b901ce 0x12d419088410c22 0x20dc20b882d1072 0x20d42be883d0032) (w 0x19c41980d9006a 0x7c20abc1c71062 0x1e9c124824d05e2 0x2fbc54381d10d76)))))) (q (q (q (q (q (w 0x3642be839b0b3a 0x70c19088408387 0x20d4416883902ae 0x20f400c8837006a) (w 0x19c41981c71062 0xfd201ac7d703aa 0x1a1c3854067899a 0x142c284801f0afe)) (q (w 0x53e0a787fa803f 0x9b415381951111 0x36ac120881f1a16 0x34c17341579c42) (w 0x32920abc1571c36 0x3fe07f81b3064a 0x16744d789190159 0x37617a80dc815b))) (q (q (w 0x64508001115d 0x18620e1c37d0ffd 0x1b045458343020a 0x153c2ce80ad0412) (w 0x70418b8019114a 0x71e2af89a8815b 0xad408f810f0171 0x1f0c3f184a900ce)) (q (w 0x133c0fa410f8cee 0x65c05688af101a 0x218401a8019114a 0x12a43f140ad821e) (w 0x1942056c02f015a 0x79401a410f8f46 0x5ee0bd803483a3 0x22da0eaca510069)))) (q (q (q (w 0x78401a41e5848a 0xbd40ba829a83c3 0x64452417585da 0xaec0d3826c83eb) (w 0x69e71082411b46 0x30ca124c06d0261 0xa6e1208195132a 0x24fa15ac2411925)) (q (w 0xad612082b51c42 0x9e60d0826d04f1 0x38840d3823d01d9 0x19020d3c3290bee) (w 0x9e211ec00b035e 0x133c63d823d0b66 0x96211ec0d30012 0xa4404a82430262))) (q (q (w 0x5fc01581850342 0x5fe06980090466 0x90c184824904b1 0x19640bf826d012a) (w 0x92c0d040958012 0x34c00480950666 0x2562678327047a 0xd6401d806d0f99)) (q (w 0x6bc03f812f04aa 0x8ac15980950016 0xc9c06981a70482 0x17dc07c80f301da) (w 0x2e19482b5099e 0x51414481310f99 0xa5c63d823b0cea 0x2c15d84af1866))))) (q (q (q (q (w 0x3cc0d380ed01a6 0x904267832901f2 0x1fb2005c2b50bee 0x2e00587b103f2) (w 0xee00580190fd9 0xb64160803700bd 0xec120832905fe 0x17c4134400b8016)) (q (w 0x45c208814a806f 0x1342d8813f0022 0x17642ea8039056e 0x104c3044011810e) (w 0x9bc09881248077 0x104c013405f80ee 0x8c407680278116 0x27203fc0f301f2))) (q (q (w 0x34c13a80770512 0xe470d8df502ae 0xaec1f185d50be2 0x904192808b00fe) (w 0x3b4069805e80ff 0x5c07980f904da 0x63c4af405f80fe 0x746f582ed0576)) (q (w 0x9ac10a81950f8a 0x1f1c00480d304ea 0x3cc00c85f10f0e 0x17c3e687d101f2) (w 0x362004c00b0482 0xa4c2a687c30266 0x1e1c3e281ad006a 0x35c06682950f82)))) (q (q (q (w 0x164c15f8deb01a6 0x17c40f180370f8e 0x9043e687d10032 0x26a02fc0090016) (w 0x14c0d68b071346 0x33406980ed009a 0xafc139826d04ce 0x17c40f180370b26)) (q (w 0xde02f80090482 0x9b410a82a71111 0x14e40f83251bd6 0x310c53a80271111) (w 0xae40ab85d9037a 0xb640298225054a 0x440cf82ac804f 0x4611282b90286))) (q (q (w 0x48453782fb0421 0xc946f5826d052a 0x21c0d28df50022 0xdc40f8027000a) (w 0x26120800900be 0x1f404f898f04b5 0x4540a084cd1be6 0x3c6f580f9001a)) (q (w 0x1ca2006c087063e 0x13415f829d041a 0x90400683b300c2 0x3c6f580f9000a) (w 0x86c04f4005810e 0x21c2098005041e 0x240078deb0f62 0x140f187ec800b))))))) (q (q (q (q (q (q (w 0x24d2002c00901f2 0x65414d82ed061e 0x3601a87e70482 0x90415f82730379) (w 0x64006801c801f 0x1b44019400d8be2 0x3c006887e8023 0x4401785f10032)) (q (w 0x63c0ba8b02801b 0x3c519801d0d6a 0x3407e81cb05c2 0x17c43ea87f10fce) (w 0x2400287ed0032 0x8ac3f640058016 0xec16c4009800a 0x8ac3e68ded00f2))) (q (q (w 0x240f584a9000a 0x2a42c682da801b 0x2b4c63681b30172 0x95c21680d706fe) (w 0x3e6f580f90952 0x21c09f81170075 0x3e400780410f9a 0xc4055400f9bd6)) (q (w 0xb6416f828d0252 0x1cba013c4a904ae 0x3e400784c901fe 0x38840068241004e) (w 0x5c00480050456 0x5141588140801b 0x182403683b4801f 0x3c086811b013a)))) (q (q (q (w 0x104c266808d00ce 0x4d40b783b0801f 0x103c16c8127021a 0x29405c84ed00f6) (w 0x2420986df001e 0x141158679002e 0x8ac3e6800b001a 0x19d40964005800a)) (q (w 0x2e07e83068013 0x6ea006c54b0d75 0x72c008400f89ae 0x9e46480d88023) (w 0x26fa017c54f0a01 0x4c10240318162 0xde17a81768027 0xc9a01dc2f50389))) (q (q (w 0x152c181404189aa 0x14e1298034809b 0xd202fc5610069 0x158c01a40618aca) (w 0x1f62ae803480cf 0xd203fc2c90069 0x1c401a409584a2 0x1ae035803480e3)) (q (w 0xd204dc1790069 0x6ac01a409d8352 0x2ae0d88034813f 0xd2058c17d0069) (w 0x64401a406f80de 0xd60ef803481ff 0x622086c1c10379 0x7040c341158382))))) (q (q (q (q (w 0x46e0e085d2822f 0x145428c8219022d 0xb8c19981a0822f 0x22f2090c0d3042a) (w 0x48a092c8c70032 0x387a091c7ad0eda 0x224a093c0b106be 0x21c08641298992)) (q (w 0x7bc5ee80ec810f 0x155427c85b507e6 0x4361be85f9100a 0x2fe05f82630509) (w 0x4b603080ff0c15 0x1fc098c0610c15 0x45e2f181168267 0x4d60e8866103c1))) (q (q (w 0x4ca09fc59d051d 0x24145f441418be2 0x9fa074c0e906e2 0x7fa0a1c06302c6) (w 0x11020a2c54f032e 0x45e2af835b022e 0xc52043c08b010d 0x55e27784eb0926)) (q (w 0xeb20b1c5f703b1 0xfcc276416f8756 0x19cc40b86930952 0x1d943f34175898e) (w 0x1ec04480b882ef 0x33aa03dc9f50142 0x19c093408986be 0xe7c24b80208143)))) (q (q (q (w 0x5c209807118d2 0x12143178206824f 0xd2c2f282ca82f3 0x4d20bec51d0a2e) (w 0xc0202dc1e100b6 0x12c1a340b18162 0x70c57281b90852 0x12e03e8c4b06fa)) (q (w 0x1ae035806f01d9 0x28e03c80530145 0x12a055c0ab01d9 0x21c04b404b802e) (w 0x58c23381470152 0x8ca043c32901fa 0x602054c0d3160a 0x1b404440d38416))) (q (q (w 0x24bc05c406d830a 0x3b40fd80d28113 0x16bc1c081a105b2 0xaf42f9853f0a86) (w 0x7a2069c4f90aaa 0xcea0b1c4d50222 0x26dc1438d8f004a 0x152c0f2417f9322)) (q (w 0x13ec01841819182 0x1a3c35c40318172 0x16741278045007e 0x19dc3a787c0830f) (w 0x132434f4189802a 0x286c13b4191802e 0x29c42f812901fa 0xaaa094c5ef0896)))))) (q (q (q (q (q (w 0x65633a8009098e 0x64407081291142 0x4a62418189003a 0x17bc07e8a1b0629) (w 0x2e20c4c4c909d2 0x2aa20c8c40b0822 0x17bc0cfc1890236 0x1dd44d782c4834b)) (q (w 0x239c16e830f10c6 0x153c127859d126a 0xbd400c81a51162 0x69626484e90806) (w 0x315c0d2819f1175 0x1eea0cfc5ef061a 0x62426480a718d2 0x69403a8864834b))) (q (q (w 0x1d2a0d2c0190312 0x740d2830d0992 0x4a6241812902aa 0x320c63083550061) (w 0x260462c82c701b6 0x17bc00c8421187a 0x132415540318fc2 0x740d2c19b0cee)) (q (w 0x6243ed41a78906 0x69c3f8848300ea 0x120c0188483032a 0x259c13b40318252) (w 0x4a624180758992 0x4a432586790125 0x4140e641298062 0x1b8c47c8a530a22)))) (q (q (q (w 0x234c0cb8a0b0dba 0x21c0ba854f10d6 0x21e12784c71182 0x2354241829901ed) (w 0xc43f680310252 0x3de2ce810e8063 0x1832082c2f902bd 0x13cc4b7410f80c2)) (q (w 0xac28e85190af6 0xd7c5ee83a106d6 0x1dd41b589c48057 0x4642e1808309e6) (w 0xd7c0158403062a 0x301432240838abe 0x57e4e58c508253 0x5d62328a1b0171))) (q (q (w 0x7f2037c06f0141 0x5c13640a1802e 0x65600b82708313 0x214a0d0c0170341) (w 0x5c19141a7802e 0x8600b80208353 0x1ca047c017011d 0x5c0274073802e)) (q (w 0x48600b8120809f 0x58a069c01701a5 0xe405c4017802e 0x1d6254807482c7) (w 0x88c1cc41ab8fda 0x4dc0338377116e 0x12c63481271182 0x104c0498679098e))))) (q (q (q (q (w 0x6ac46987cd108e 0x4da025c7ed0062 0x19e46348087001e 0x227404984c90f9a) (w 0x1d43f6804b002a 0x1fc0ea400f8fda 0x29c0ad803a8097 0x1c4327403b862e)) (q (w 0x49e3e8834b010f 0x57c4d285c90872 0x228447980c90dca 0x225209bc2f50076) (w 0x217c021807f1552 0x56e0eb8019112e 0x1fc0218aa90f89 0xd2c04387bb0f8e))) (q (q (w 0x32414185d10872 0x1e8434881d70032 0xbd4584879b1292 0x56c0308153003a) (w 0x10e0308153003a 0x2aa445d812703cd 0x10c462886f00fe 0x540a9801d026e)) (q (w 0x17bc00c80310896 0x328a00ac00f00c2 0x56007801500c2 0x28144ee89fb0405) (w 0x68c00d81970b02 0x6e12f88c51176 0x21e60d8c570039 0x6c00c81451162)))) (q (q (q (w 0x6414f811b1ab2 0x3494162401b8bde 0x49e2ce89af1232 0x643f380a5033d) (w 0x4dc2a78126826f 0x1e5437f8c8b061e 0x18440d38b090f42 0x46c0ed801d05ea)) (q (w 0x218a09bcd590abe 0x1f92043c11b010e 0xb720aac00f02aa 0x1d9c3bb804d1806) (w 0x13627a859d0a9e 0x8c03180f1044d 0x2fc64682eb030e 0x1c3c026899111d6))) (q (q (w 0x64c0cc86a10d46 0x594022803f0d72 0x5dc2a7859d02aa 0x112c00d81d70032) (w 0x3c00a8137049e 0xc3c09340238062 0x2c2449a854f0f2a 0x315c17a86111162)) (q (w 0x4dc0438023003a 0x6c2f780190062 0x117a011c00f002a 0x13240d280fd00e6) (w 0x1fc405281f28063 0x1162af81a70fa2 0x22ec62b80310039 0x6c011886f008a))))))))) (q (q (q (q (q (q (q (q (w 0x42a00ac015001e 0xc8400a401b8cea 0xf1423d400f801e 0x5624788730792) (w 0x8e1b684b90af1 0xc61e283c108f5 0x18441b684b9029d 0xc61e48030808b)) (q (w 0x13606c846b091d 0x1014245870d0e49 0x98457c86b7172e 0xdc436d87690ef6) (w 0x53c3d387a90f56 0x5430b846d0e0a 0xfc06c804d036a 0xc62ce84f50062))) (q (q (w 0x53c09185c91bed 0x73a026c36d0972 0x1b24475813d003e 0x1ae43d787a70332) (w 0x93c0b286170e0a 0x13d40268031002a 0x6042ce8245116e 0x36402e842d1182)) (q (w 0x22ac463888711a6 0x1f3200ac8d5001e 0x12f200fc483135a 0x17fc53b817f02d2) (w 0xa0c143816f04c6 0x32417a813f015e 0xc61d686d7082e 0x543148679003d)))) (q (q (q (w 0x12d42508c68802b 0x2e5c06282a0803f 0x1cec3bd84050622 0x1ebc3d487ab0d22) (w 0x1f3400f8c271a46 0x1b5c1d6872514ee 0xfc46388870d9a 0x16742168245116e)) (q (w 0x13400788ab11aa 0x23542168245116e 0x5c200fc00f1156 0xef425087cd0826) (w 0x23042168181003e 0x234c00788ab00ba 0x1adc18c8dfe803f 0x192446c404d85e6))) (q (q (w 0x2abc6ea857b0696 0xdc4130804d04f6 0xfc0a78af90db6 0x1da412288b709ea) (w 0x1e9c3d486ff11d6 0x107438281b50f5e 0x7c1d28617096e 0x10b446081810b3a)) (q (w 0x231c46980d900ba 0x7e00788ab11aa 0x227439f80df02ad 0x7c31486790dc2) (w 0xee43f64015802a 0x1d34470401f802a 0x185436e836d11ee 0xfe06c82f51416))))) (q (q (q (q (w 0x1b84267848304b9 0x5400788ab01b2 0x23f200ac01f113a 0x25c29f85430702) (w 0x17cc2aa84f918d6 0x2da44ec8cac803f 0x121c242828a809b 0x105c01b81590e72)) (q (w 0x294040403781b2 0x17542ec881480bb 0x12e434b40638c0a 0x12e2f8804a80e7) (w 0x17c433b8ca705a9 0x24846534087802a 0x218c05388ba812f 0xa454080da815f))) (q (q (w 0xe8447a80b907f6 0xc54270849f0fd6 0x5441ad8097011e 0x18403140298abe) (w 0x364110867700c7 0x23e00e80330fc6 0x4404780870235 0x54007801d0066)) (q (w 0x1f6c05387f08023 0x1f9c03081411946 0xce00880150032 0x4405a86290051) (w 0x1e42014c0150066 0x34dc0a180e9020a 0x1fc409f89350632 0x1f8420b855f1946)))) (q (q (q (w 0x2d4127854f0052 0x1fa400882f50066 0x3c3f187e70fba 0x22b2008c0150032) (w 0x178c08c4029815a 0xce1ad83a10882 0x2702043cc67022d 0xa7c059811b038e)) (q (w 0x3c00a8019065a 0x25e65c81b4811f 0x18e33b84a900c5 0x12a430e89450585) (w 0x17c40a982d10cee 0x1b4433b84a90236 0x54008801d00c6 0x17c404b885e80c7))) (q (q (w 0x1841d186050002 0x4400c87650952 0x364031801d0cee 0x25e00780150052) (w 0x3ac0a2808f0001 0x47c166408f801e 0x23c49585f1194e 0x3c0148063012e)) (q (w 0x4400c87650952 0x18e00a801d0cee 0xe74367837b0615 0xd6c067806b0066) (w 0x106a019c0610032 0x23e20780b90812 0x88a04bc0f901d9 0x23c02c86cf0906)))))) (q (q (q (q (q (w 0x4400c800f00e2 0x2b600a806100c6 0x22940538719115d 0x4400a8019001e) (w 0xc4c02340b380c6 0x6744af80478632 0x22ea05ac16b130a 0x231205fc86f0096)) (q (w 0x2b2062c8b1009a 0x2bc3e884130a36 0x2cc07580c5014e 0x328c17a801904be) (w 0x3c314803300c2 0x18c00a80110282 0x257c0b58046815b 0x218c4378525033a))) (q (q (w 0xbd4056886510ce 0x1840a080331946 0x18a40088019001e 0x52a019c01500c6) (w 0x1f1420980690132 0xc8445d404798ae 0xcc04380468133 0x128c00a805900c6)) (q (w 0x8c01840338022 0x121424384170c22 0x341d640318dc2 0x1d9c0b680e51ace) (w 0x37414080370e72 0x105c17a857d0a96 0x363708485090e 0xb201bc35709fd)))) (q (q (q (w 0x329c60b85d50bb2 0x440c188ae805b 0xdca023c015001e 0x121c242898503a6) (w 0x17c402580431146 0x224c02380a710c2 0x3c43a88a7114a 0x18c01980150032)) (q (w 0x12c05a88948087 0x225c17a80a710be 0x2282023c8990032 0x4ca023c0470306) (w 0x12e00c8865093a 0x5040db88670061 0x12e00c803b0096 0x120c00c830d1189))) (q (q (w 0x366c01f40598dc2 0x282c07581b70dba 0x121c20b829f04be 0x21ba01fc6e1090a) (w 0xfc3708483061a 0x3405f408780b2 0x1fc3068675111e 0x16401f80c9010e)) (q (w 0x233c03f8932801b 0x16401f800d10ce 0x10c03080470096 0x18c0198011002a) (w 0x64426580a4801b 0x31a43e1403f8256 0x1ebc01b87a68087 0x12d426188bf0172))))) (q (q (q (q (w 0x315c45180650086 0x2c2d887c2806f 0xdc05284e50056 0x157c2f8830f0c0a) (w 0x153c2ce85ff0192 0x229444988a310c2 0x93c17a8011001e 0x18c01d800d18ae)) (q (w 0x2e00a80190066 0xd5c20783d9072d 0x104c63484c30172 0x120c03287c7006f) (w 0x225c45886e10abe 0xcc0088019001e 0x18c006801518ae 0x2e42bd83048087))) (q (q (w 0x31a425a84c3150e 0x25a023c41300ca 0x11c05285b101e6 0x157c3e084130056) (w 0xec62b889510be 0xc3c2ce854f0032 0xae17a824f0bfe 0xee43c80470f79)) (q (w 0xc445980470f91 0xac37084830076 0x4400580430a9e 0x3462b824f0066) (w 0x2282005c01500c6 0x1f42015c89503ba 0x19445d814d006e 0x120c018c019061a)))) (q (q (q (w 0x3c005802b0dc2 0x3462b80330022 0x87a005c01500c6 0x1dec45f870500e6) (w 0x363ca879d1232 0x1ea007cc170171 0x465af80ed00d2 0x43200ac4c901a9)) (q (w 0x1240b14007800e 0x128c09c80651222 0x3f449781748057 0x64400840338bfa) (w 0xde2ec80388023 0xee00580ff03a9 0x10e0a88315009d 0x84a023c59d0411))) (q (q (w 0x12600581fb01a2 0x3b2002c00b0009 0x2c151404b8402 0xd6c2af8042809f) (w 0x11a021c00b048a 0x153c0df40478a9e 0x1662ce8047032e 0x1b2031c0b10155)) (q (w 0x36401440658016 0x1a6034824680db 0xdec58582370341 0x103c0a580b900f2) (w 0x1ce005801300d2 0x1cc16c806501d9 0x64400580130022 0x196005820a8023))))))) (q (q (q (q (q (q (w 0x8ca03dc00b0451 0x2c11c407f8016 0x25e00580d6810f 0x7ea053c00b047d) (w 0x2c0c240ab8016 0x2be0058188815b 0xa72058c00b0329 0x2c0d040b38016)) (q (w 0x2fe00582a6816b 0xb3a062c00b0579 0x2c10e40c98016 0x34600582e4819f) (w 0xaba06ac00b05d1 0x2c06640d78016 0x4e0058012819b 0x3ba06dc00b05b1))) (q (q (w 0x2c0c640dd8016 0x39600580f481bf 0x5ea074c00b01fd 0x2c04d40ef8016) (w 0x3c6005812c8137 0x5f2079c00b0241 0x2c05440f58016 0x5e00580168153)) (q (w 0x152005c00b01a5 0x34e2eb80b30ec2 0x381c4708da906dd 0x25044ff80c70182) (w 0x1bc45c8836d06e2 0x3ac15486470dd6 0x9c08e40c1832e 0xdc43758b911282)))) (q (q (q (w 0x9e07586470552 0x18c05080cd01b9 0x1fa04fc0ef013e 0x31428e85e51592) (w 0x24bc06d80ad06be 0x132464080a181be 0x31e2f7803a818b 0x234a007c6df001d)) (q (w 0x24c3f640dd8356 0x374314864b0cf2 0x230a06ec0c70127 0x37402c88c103b6) (w 0x31207cc64b000e 0x18a446087e70abe 0x37407c8611008e 0x1d82062c64b000e))) (q (q (w 0x175c02a80b30cee 0x19c074803b0c1a 0x1560778043113a 0x3bc07480d30075) (w 0x1b4216403b80ce 0x354413e40d385ae 0xdac30883171956 0x37618b8919077e)) (q (w 0x129c057859901e9 0x280c04a80530906 0x1cac42387cd006a 0x19e403380ef01ba) (w 0x12d43f6864b0c52 0x10c06980eb0d8e 0x2ac06740359156 0x13e4031809f017a))))) (q (q (q (q (w 0x9c15488c11722 0x1fb425c8035031e 0x3ac03383170d8e 0x6dc27e88ab118e) (w 0x10c06280d30c22 0x34c314803b00aa 0x9e062804300aa 0xd6021805901c1)) (q (w 0x422029c1f51155 0xbdc17e86eb0d4e 0x280c02ac0570906 0x12d425b84b90f9a) (w 0x13f433c80eb0d8e 0x49418b86290c96 0x34c308804700a6 0x31401380350086))) (q (q (w 0x1f1c02a8c6880af 0x1b1c25a84b70972 0x13f402b801901d6 0x11c0298125062e) (w 0x9c01a80d30c22 0x267a013c0c50086 0x2bb405a81a9046a 0x133c00980a30022)) (q (w 0x235442387cd0826 0xea01ac0270fda 0x3a406389330002 0x9c021803500be) (w 0xa640798088806b 0x17d4263820101da 0x2b43f680539902 0x32041008d1901da)))) (q (q (q (w 0xd446a85f5098e 0xdc0204055804e 0xc3c3e680110c42 0x6dc27e80c10fda) (w 0x227445580d3118e 0x10c46088d5099e 0xde02a8035004e 0x267c04880510201)) (q (w 0x1e92008c0110026 0x4400f81470aea 0x2f45c84011899e 0x6a415480650102) (w 0x63c0528011061e 0x13f42aa800b18d6 0x227446a88c7036e 0x13e402a88ab01d6))) (q (q (w 0x1fb40218027006e 0x32042af80a08017 0x1fc400584c901c6 0x7740054011804e) (w 0x2342ba40118022 0xe7c27080a5016e 0xc3c209802d0062 0xdac3f880c10fa2)) (q (w 0x742a7822d0abe 0x445088cf118a 0x6dc02184fd115e 0x440058019004e) (w 0x600581dd006a 0x37c06d807500dd 0x2e00087db1902 0x443781dd10d5)))))) (q (q (q (q (q (w 0x1f6c562800e8023 0x76c041804a801f 0x1324640886b0bde 0x1674005854f049e) (w 0x4325800710ca 0x24ac01d40078022 0x4021800710d6 0x10d408181068017)) (q (w 0x1cec3bd817905fa 0x1eac17b82f11282 0x240449a87a70f52 0x1844011824f0a9e) (w 0x10144be4011882e 0x1c7c31885831992 0x3450a8a771462 0x8c00883190626))) (q (q (w 0x328c437859d0c22 0x219c0db84fd0d32 0x21942a780d3082e 0x21ac42f88610032) (w 0x93c0008043000e 0x21a000c0050016 0x1e06d80ed0136 0x1fa005c5ef01e1)) (q (w 0x117c48980fb01b6 0x16740cb81c8801b 0x7e04b802a8023 0x2c5a011c4c90065) (w 0x24641df82a90186 0x85c08a402791f2 0x25c09780a900fe 0x22c2015c5e70002)))) (q (q (q (w 0xb600088630022 0x1f92018c0110fcd 0x8c3f640338002 0x217c00880e08047) (w 0x66c18a8ac2806b 0x24a00ec01d0cee 0x11c45840378016 0x21201dc00110c6)) (q (w 0x7c437586c31732 0x16942d18ad5145a 0x1cdc09282f7002a 0xc5c00888830062) (w 0x93c2be84890aa2 0xbb40ae800c8023 0x132406587db06d6 0x21942ce898503da))) (q (q (w 0x93c01d857d0022 0x184400c81b7006e 0x360028093003a 0x4600680291155) (w 0x4a200ac00d1155 0x3dc12682f107c2 0x26141cd8d55033a 0x22942ce854b09ea)) (q (w 0x18442be80150032 0x3445388a30022 0x344308001062e 0x153c016400d800a) (w 0x445b80191162 0x176402787e48023 0x22dc00880e90262 0x3543f640158002))))) (q (q (q (q (w 0x1fb200ec00101d2 0x74014c6d101ae 0x1c940128002803b 0x10143b883850a12) (w 0x1e9c40986f311d6 0xc5c65580f70f5e 0x1674022857d0c22 0x344c2837109ea)) (q (w 0x9600f87ec8007 0x262c5b4402d81d2 0x5742a482ed0a1a 0x3441a5860b00f6) (w 0x13c22485d90bce 0xa01bc4a3012e 0xb5c3f380038a96 0x6401b803b8fb6))) (q (q (w 0x7416b802d004a 0x2e200ec015036e 0x5cc2c48355128a 0x34642878677014e) (w 0x7401480010942 0x13c176802a8053 0x154401888830946 0xae00c82d7049e)) (q (w 0x7dc01787b311dd 0xe6c40e897703da 0x219c432859d09ea 0x6dc00c802b005b) (w 0xb5c00a857d0c22 0x74006824f0052 0x5245014015804a 0x1f425a87cd004e)))) (q (q (q (w 0x3ac00188c10d8e 0x22dc33c82d7062e 0x112c325842d10d6 0x400a81b7001a) (w 0xb5c33b810e803b 0x2ec634402781d2 0x3436387c5096a 0x190c62640298002)) (q (w 0x382c01e87a90e76 0xbb447780bf000e 0xc09283170c22 0x3436384b70972) (w 0x134132816e800f 0x12e425b80071106 0x225c56b86c701ce 0x3ac0148003024a))) (q (q (w 0x3a400c800d0896 0x33438e40038c22 0xe445ef806b07aa 0xe418a8397073e) (w 0x18407885d50bb2 0x218c432898506d6 0x9c00c81b70006 0xe0008015003a)) (q (w 0x18a4001803b0065 0x6dc00e8019004e 0x2a240738cc88007 0x16942d181f10f4e) (w 0x220c39b800785ee 0x6dc463886b062e 0x93c2448611082e 0x154401a80d90afa)))))))) (q (q (q (q (q (w 0xc008800d002a 0x93c0db802c803b 0xd406c857d0c22 0x4400680150aa2) (w 0x7600e80190006 0x220c39b8125000d 0x122400e83170226 0x36420b86110afa)) (q (w 0x93c0088551006a 0x6dc00680150006 0x130c4b2899e8007 0x1400140078222) (w 0x28c04a80b48007 0x211c209801315da 0xc46a84cf0f9a 0x7c3f8400d8fda))) (q (q (w 0x2bc02e40118006 0x5600188d5016a 0x784059809d0161 0x184098806b026a) (w 0x235c07480490032 0x35ba00ec003001a 0x74404b820f132a 0x1ac07280b300b6)) (q (w 0x12400c80610262 0x74314800d01d2 0x26e400188a10316 0x2afa00ec00d01d2) (w 0xe7c09a83890136 0x1c42098039011e 0x1fc43e885d50bb2 0x74217801901e2)))) (q (q (q (w 0x3407480610016 0x18449980030002 0x2e002800d01d2 0x15442a780191161) (w 0x36000800b1682 0x4200ec321115d 0x2282008c0250642 0xc008889d0642)) (q (w 0x9600188d4803f 0x37c18a80210275 0xa64640820100a6 0x131c2fa8d190fda) (w 0x86011800b004a 0x2d340e6895d168d 0x28b437586c30ece 0x197c0b0816703e2))) (q (q (w 0x65c3bc85a10b3e 0x2c006857d09ea 0x28a43ca400d803e 0x105c27a800d0a4e) (w 0x7c005857d049e 0x22c4fc80b8801b 0x6a200ac015002e 0x1cc0a5800700f2)) (q (w 0x1a4576801501b6 0x1f342098013045e 0x3446087ed099e 0x22dc44388c710d6) (w 0x7c00880d31156 0x9401080050002 0x1dc1a780a4800f 0x3b43e881f3016e))))) (q (q (w 0x17bc64082010fe2 0x6c2648003000e 0x1c00e8011800e 0x26400340138006) (w 0x1de2000c0030002 0x6dc009800d0ada 0x13d42a68197053e 0x44036857d049e)) (q (w 0x2c00f8001000e 0x2401f87c68003 0x446286750fce 0x600180070032) (w 0xc000800510dd 0x32418a800e8007 0x1c00186750012 0x2))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h32 h44 h56 h58 h59 h64 h79 h100 h108 h112 h120 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753178 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3990,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1077 21),Z2009,Z3085⟩,⟨⟨Z293,Z4091,Z293,Z293⟩,(R (R Z1310 u28 28) u58 58),Z2325,Z3321⟩,⟨(R Z562 u76 76),Z1536,Z2551,Z3620⟩,⟨Z927,(R u100 Z1801 100),(R u56 Z2766 56),Z3833⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4013,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1128,(R u121 Z2093 121),(R u121 Z3143 121)⟩,⟨⟨(R Z404 u80 80),Z4123,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1352,(R u112 Z2367 112),Z3410⟩,⟨Z716,Z1592,Z2600,Z3670⟩,⟨Z959,(R (R u100 Z1870 100) u108 108),(R u56 Z2813 56),Z3879⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4033,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1171 85),(R (R Z2164 u108 108) u122 122),(R Z3205 u122 122)⟩,⟨⟨(R u12 Z463 12),(R Z4151 u60 60),(R u12 Z463 12),(R u12 Z463 12)⟩,Z1392,(R u112 Z2411 112),Z3508⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 (R u1 Z1678 1) 37),Z2643,Z3724⟩,⟨Z989,(R u37 Z1907 37),(R (R u56 Z2881 56) u64 64),(R Z3907 u8 8)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4055,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u57 Z1242 57),(R Z2219 u108 108),Z3246⟩,⟨Z512,(R u85 Z1484 85),(R u112 Z2464 112),Z3566⟩,⟨Z896,Z1755,Z2688,Z3782⟩,⟨Z1039,(R u37 Z1959 37),(R u121 Z2941 121),(R Z3950 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3996,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1085 21),(R u100 Z2044 100),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨Z333,(R Z4098 u60 60),Z333,Z333⟩,Z1316,(R (R Z2351 u14 14) u48 48),Z3328⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1546,(R Z2563 u58 58),Z3639⟩,⟨Z932,Z1817,Z2771,Z3840⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4017,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1133 21),(R u121 Z2106 121),Z3158⟩,⟨⟨Z429,Z4128,Z429,Z429⟩,(R (R Z1366 u28 28) u59 59),(R u112 Z2371 112),Z3436⟩,⟨(R Z720 u80 80),(R u79 Z1598 79),Z2613,Z3696⟩,⟨Z968,(R u37 Z1879 37),Z2823,Z3883⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4039,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u56 (R u32 Z1191 32) 56),(R (R Z2169 u108 108) u122 122),(R Z3210 u122 122)⟩,⟨⟨(R u12 Z475 12),(R Z4157 u60 60),(R u12 Z475 12),(R u12 Z475 12)⟩,Z1429,(R u112 (R u79 Z2415 79) 112),Z3515⟩,⟨(R u79 Z776 79),(R u101 (R u65 Z1704 65) 101),Z2647,Z3747⟩,⟨(R Z1011 u28 28),(R u37 Z1913 37),(R u57 Z2924 57),(R Z3912 u8 8)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4060,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1256,Z2276,Z3260⟩,⟨(R u12 Z521 12),(R u85 Z1493 85),(R u112 (R (R Z2483 u80 80) u108 108) 112),Z3572⟩,⟨Z900,Z1763,Z2700,Z3787⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),(R (R u121 Z2945 121) u122 122),(R Z3955 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4002,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1105 85),(R u112 Z2052 112),(R u57 Z3106 57)⟩,⟨⟨(R u79 Z343 79),Z4102,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1328,(R (R Z2355 u14 14) u48 48),Z3339⟩,⟨(R u79 Z648 79),(R u32 Z1554 32),Z2583,Z3645⟩,⟨Z941,(R u100 Z1850 100),Z2798,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4023,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1156 85),Z2135,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4141,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1373,Z2375,Z3488⟩,⟨(R u79 Z761 79),(R u32 (R u16 Z1609 16) 32),(R Z2619 u59 59),Z3712⟩,⟨Z972,(R u101 Z1890 101),Z2851,(R (R Z3896 u8 8) u14 14)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4044,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1214,Z2188,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z495,Z4161,Z495,Z495⟩,(R (R Z1445 u76 76) u96 96),Z2420,Z3522⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1734 u36 36),(R u56 Z2660 56),Z3757⟩,⟨Z1017,(R u101 Z1936 101),(R u57 Z2928 57),(R Z3917 u8 8)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4081,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u121 Z1274 121),(R u37 Z2285 37),Z3291⟩,⟨(R Z538 u15 15),(R u32 Z1504 32),(R u112 (R (R Z2487 u80 80) u108 108) 112),Z3578⟩,⟨Z906,Z1785,(R u37 (R u21 Z2720 21) 37),Z3816⟩,⟨(R u85 Z1064 85),(R u101 Z1986 101),(R u121 Z3029 121),(R Z3960 u14 14)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4007,Z35,Z35⟩,(R u85 Z1109 85),(R u57 Z2070 57),(R u57 Z3118 57)⟩,⟨⟨Z392,Z4118,Z392,Z392⟩,(R Z1338 u122 122),Z2361,Z3353⟩,⟨Z703,(R u32 Z1562 32),(R Z2591 u122 122),Z3663⟩,⟨Z946,(R (R u100 Z1866 100) u108 108),(R Z2803 u120 120),Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4028,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1166 85),(R Z2142 u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4146,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1388,Z2399,Z3496⟩,⟨(R u79 Z767 79),Z1659,Z2636,Z3718⟩,⟨Z982,(R u101 Z1898 101),(R Z2855 u120 120),(R Z3901 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4049,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1233 u96 96) u120 120),(R (R Z2195 u44 44) u59 59),Z3239⟩,⟨Z505,(R u21 Z1452 21),(R u79 Z2426 79),Z3543⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1751 100),(R u100 Z2681 100),Z3775⟩,⟨Z1029,(R u101 Z1940 101),(R u121 Z2937 121),(R Z3944 u14 14)⟩⟩,⟨⟨⟨Z287,Z4087,Z287,Z287⟩,Z1288,(R u101 Z2310 101),(R (R Z3312 u96 96) u120 120)⟩,⟨(R u79 Z555 79),Z1518,(R u121 Z2516 121),Z3614⟩,⟨Z923,(R u100 Z1797 100),(R u101 (R u85 Z2746 85) 101),Z3828⟩,⟨(R u85 Z1069 85),(R u101 Z1996 101),(R u121 Z3039 121),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3991,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1078 21),Z2011,Z3096⟩,⟨⟨(R Z296 u69 69),Z4092,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1311 u28 28) u58 58),Z2329,Z3322⟩,⟨(R u16 (R u12 Z566 12) 16),Z1543,Z2557,Z3632⟩,⟨Z928,Z1808,(R u56 Z2767 56),Z3835⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4014,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1129,(R u121 Z2096 121),(R u121 Z3144 121)⟩,⟨⟨(R Z405 u80 80),Z4125,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1363 u28 28) u59 59),(R u112 Z2368 112),Z3424⟩,⟨Z717,(R u79 Z1595 79),Z2601,Z3689⟩,⟨Z960,(R u37 Z1873 37),(R u56 Z2814 56),Z3880⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4034,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1180,(R (R Z2166 u108 108) u122 122),(R Z3206 u122 122)⟩,⟨⟨Z469,Z4152,Z469,Z469⟩,Z1393,(R u112 (R u79 Z2412 79) 112),Z3509⟩,⟨(R (R u79 Z773 79) u80 80),(R u101 (R u65 Z1692 65) 101),Z2644,Z3742⟩,⟨Z990,(R u37 Z1908 37),(R (R u56 Z2884 56) u64 64),(R Z3908 u8 8)⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4057,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u57 Z1245 57),(R Z2220 u108 108),Z3252⟩,⟨(R u12 Z515 12),(R u85 Z1487 85),(R u112 Z2469 112),Z3568⟩,⟨Z897,Z1756,(R u100 Z2689 100),Z3783⟩,⟨Z1040,(R u37 Z1960 37),(R u121 Z2942 121),(R Z3951 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3997,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1102,(R u112 Z2046 112),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨(R u79 Z334 79),Z4099,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1317,(R (R Z2352 u14 14) u48 48),Z3331⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1547 u96 96),(R Z2565 u58 58),Z3641⟩,⟨Z933,(R u100 Z1845 100),Z2778,Z3841⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4018,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1142 21),(R u121 Z2109 121),Z3166⟩,⟨⟨(R u65 Z434 65),(R Z4130 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1367 u59 59),Z2372,Z3437⟩,⟨(R Z721 u80 80),(R u79 Z1599 79),(R Z2615 u59 59),Z3707⟩,⟨Z969,(R u37 Z1882 37),Z2824,Z3884⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4040,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1193 32),Z2170,Z3211⟩,⟨⟨Z479,Z4158,Z479,Z479⟩,Z1435,(R u112 Z2416 112),Z3517⟩,⟨Z830,Z1712,(R u56 Z2648 56),Z3749⟩,⟨(R Z1013 u28 28),(R u101 Z1932 101),(R u57 Z2925 57),(R Z3913 u8 8)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4062 u60 60),(R u100 Z177 100),(R u100 Z177 100)⟩,(R u121 Z1265 121),(R u37 Z2278 37),Z3261⟩,⟨(R u12 Z522 12),Z1496,(R u112 (R (R Z2484 u80 80) u108 108) 112),Z3574⟩,⟨Z901,Z1765,(R u37 (R u21 Z2710 21) 37),Z3789⟩,⟨(R u85 Z1060 85),(R u37 Z1971 37),(R u121 Z3026 121),(R Z3956 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4003,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1106 85),(R u112 (R u100 Z2055 100) 112),(R u57 Z3111 57)⟩,⟨⟨(R u79 Z344 79),Z4114,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1331,(R u112 Z2356 112),Z3341⟩,⟨Z651,(R u32 Z1557 32),Z2586,Z3649⟩,⟨Z943,(R u100 Z1854 100),Z2799,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4024,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1157 85),(R (R Z2138 u44 44) u58 58),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4142,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1375,Z2380,Z3489⟩,⟨(R u79 Z764 79),(R u32 (R u16 Z1614 16) 32),(R Z2620 u59 59),Z3713⟩,⟨Z979,(R u101 Z1891 101),Z2852,(R Z3898 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4045,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1220,(R (R Z2191 u44 44) u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z502,(R Z4165 u60 60),Z502,Z502⟩,(R (R Z1446 u76 76) u96 96),(R u79 Z2421 79),Z3524⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1735 u36 36),Z2675,Z3763⟩,⟨Z1020,(R u101 Z1937 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3941 u14 14)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4082,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u121 Z1277 121),(R u37 Z2287 37),(R u112 Z3293 112)⟩,⟨(R u79 Z550 79),(R u32 Z1511 32),Z2488,Z3579⟩,⟨Z908,(R Z1787 u36 36),(R u101 (R u85 Z2736 85) 101),Z3823⟩,⟨(R u85 Z1065 85),(R u101 Z1987 101),(R u121 Z3036 121),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4008,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1110 85),(R u57 Z2074 57),(R u121 Z3132 121)⟩,⟨⟨(R Z400 u80 80),Z4119,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1339 u122 122),Z2362,Z3359⟩,⟨Z706,Z1566,(R Z2592 u122 122),Z3665⟩,⟨Z954,(R u100 Z1867 100),Z2806,Z3876⟩⟩,⟨⟨⟨Z87,Z4029,Z87,Z87⟩,(R u85 Z1167 85),(R (R Z2143 u44 44) u58 58),Z3186⟩,⟨⟨Z455,Z4147,Z455,Z455⟩,Z1389,(R (R Z2404 u15 15) u48 48),Z3500⟩,⟨(R u79 Z769 79),(R u37 (R u1 Z1666 1) 37),Z2637,Z3719⟩,⟨Z983,(R u101 (R Z1904 u69 69) 101),(R Z2856 u120 120),(R Z3902 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4051,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1234 u96 96) u120 120),(R Z2196 u59 59),Z3240⟩,⟨(R Z506 u76 76),(R u85 Z1475 85),(R u79 Z2427 79),Z3560⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1752 100),Z2682,Z3776⟩,⟨Z1036,(R u101 Z1941 101),(R u121 Z2938 121),(R Z3945 u14 14)⟩⟩,⟨⟨⟨Z288,Z4088,Z288,Z288⟩,Z1293,(R u101 Z2311 101),Z3317⟩,⟨(R u79 Z556 79),(R Z1525 u14 14),Z2537,Z3615⟩,⟨Z924,(R u100 Z1798 100),Z2753,Z3829⟩,⟨(R u85 Z1073 85),(R u101 Z1997 101),(R u121 Z3040 121),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3992,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),(R (R (R Z2033 u8 8) u36 36) u48 48),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨(R Z298 u69 69),Z4093,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1312 u28 28) u58 58),Z2335,Z3325⟩,⟨(R u16 (R u12 Z570 12) 16),Z1544,Z2560,Z3635⟩,⟨Z929,Z1809,(R u56 Z2768 56),Z3837⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4015,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1130 21),(R u121 Z2100 121),(R u121 Z3150 121)⟩,⟨⟨Z406,Z4126,Z406,Z406⟩,(R (R Z1364 u28 28) u59 59),(R u112 Z2369 112),Z3432⟩,⟨(R Z718 u80 80),(R u79 Z1596 79),Z2604,Z3690⟩,⟨Z962,(R u37 Z1875 37),(R u56 Z2815 56),Z3881⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4036,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,(R (R Z2167 u108 108) u122 122),(R Z3207 u122 122)⟩,⟨⟨(R u12 Z473 12),Z4153,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1422,(R u112 Z2413 112),Z3510⟩,⟨(R (R u79 Z774 79) u80 80),(R u101 (R u65 Z1698 65) 101),Z2645,Z3743⟩,⟨Z992,(R u37 Z1910 37),(R (R u56 Z2885 56) u64 64),(R Z3910 u8 8)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4058,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R u57 Z1248 57),(R Z2221 u108 108),Z3258⟩,⟨(R u12 Z516 12),(R u85 Z1488 85),(R u112 Z2475 112),Z3569⟩,⟨Z898,Z1757,(R u100 Z2693 100),Z3784⟩,⟨Z1041,(R u37 Z1961 37),(R u121 Z2943 121),(R Z3953 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3998,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1103 85),(R u112 (R u100 Z2048 100) 112),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u79 Z335 79),Z4100,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1325,(R (R Z2353 u14 14) u48 48),Z3333⟩,⟨(R u79 Z645 79),(R Z1550 u96 96),(R Z2567 u58 58),Z3642⟩,⟨Z934,(R u100 Z1847 100),Z2796,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4020,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1144 21),Z2112,Z3168⟩,⟨⟨(R u65 Z437 65),Z4131,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1369,Z2373,Z3439⟩,⟨Z722,(R Z1601 u96 96),(R Z2616 u59 59),Z3708⟩,⟨Z970,(R u37 (R Z1888 u5 5) 37),Z2849,Z3885⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4042,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u56 (R u32 Z1197 32) 56),Z2181,Z3227⟩,⟨⟨Z491,Z4159,Z491,Z491⟩,(R (R Z1441 u76 76) u96 96),(R u112 (R u79 Z2417 79) 112),Z3519⟩,⟨(R u21 (R u1 Z836 1) 21),Z1729,Z2651,Z3752⟩,⟨(R Z1014 u28 28),(R u101 Z1933 101),(R u57 Z2926 57),(R (R Z3915 u8 8) u60 60)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4063,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u121 Z1268 121),(R u37 Z2281 37),Z3262⟩,⟨Z528,Z1500,(R u112 (R Z2485 u80 80) 112),Z3575⟩,⟨Z903,Z1782,(R u37 (R u21 Z2716 21) 37),Z3791⟩,⟨(R u85 Z1061 85),(R u37 Z1972 37),(R u121 Z3027 121),(R (R Z3958 u14 14) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4004,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),Z2064,(R u57 Z3112 57)⟩,⟨⟨(R u79 Z346 79),Z4116,(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1336 u122 122),(R u112 Z2358 112),Z3351⟩,⟨(R Z669 u69 69),(R u32 Z1558 32),(R Z2588 u122 122),Z3651⟩,⟨Z944,(R u100 Z1856 100),(R Z2801 u120 120),Z3873⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4026,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1158 85),(R (R Z2140 u44 44) u58 58),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4143,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1384,Z2382,Z3491⟩,⟨(R u79 Z765 79),(R u32 (R u16 Z1620 16) 32),Z2626,Z3715⟩,⟨Z980,(R u101 Z1894 101),(R Z2853 u120 120),(R Z3899 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4047 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1230 u96 96) u120 120),(R (R Z2193 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z503,(R Z4166 u60 60),Z503,Z503⟩,Z1447,(R u79 Z2424 79),Z3525⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1749 100),(R u100 Z2676 100),Z3773⟩,⟨Z1023,(R u101 Z1938 101),(R u121 Z2935 121),(R Z3942 u14 14)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u14 14),Z4083,(R (R (R Z269 u5 5) u8 8) u14 14),(R (R (R Z269 u5 5) u8 8) u14 14)⟩,(R u121 Z1280 121),(R u37 Z2290 37),(R u112 Z3296 112)⟩,⟨(R u79 Z551 79),(R u32 Z1513 32),(R u57 Z2490 57),Z3602⟩,⟨Z920,(R Z1788 u36 36),(R u101 (R u85 Z2742 85) 101),Z3826⟩,⟨(R u85 Z1066 85),(R u101 Z1988 101),(R u121 Z3037 121),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4011 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1111 85),(R u57 Z2076 57),(R u121 Z3137 121)⟩,⟨⟨(R Z401 u80 80),(R Z4121 u60 60),(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1340 u122 122),Z2365,Z3372⟩,⟨Z714,Z1571,(R Z2593 u122 122),Z3666⟩,⟨Z956,(R (R u100 Z1868 100) u108 108),(R u56 Z2811 56),Z3877⟩⟩,⟨⟨⟨Z88,(R Z4031 u60 60),Z88,Z88⟩,(R u85 Z1168 85),Z2148,Z3198⟩,⟨⟨Z459,Z4148,Z459,Z459⟩,Z1390,(R (R Z2406 u15 15) u48 48),Z3501⟩,⟨(R u79 Z770 79),(R u37 (R u1 Z1672 1) 37),Z2641,Z3721⟩,⟨Z985,Z1905,(R u56 Z2863 56),(R Z3904 u8 8)⟩⟩,⟨⟨⟨Z139,Z4052,Z139,Z139⟩,Z1235,(R Z2217 u108 108),Z3241⟩,⟨(R Z507 u76 76),(R u85 Z1481 85),(R u79 Z2428 79),Z3563⟩,⟨Z883,(R u100 Z1753 100),(R u100 Z2683 100),Z3778⟩,⟨Z1037,Z1957,(R u121 Z2939 121),(R Z3947 u14 14)⟩⟩,⟨⟨⟨Z289,Z4089,Z289,Z289⟩,Z1296,(R u101 Z2316 101),Z3318⟩,⟨(R u79 Z557 79),Z1532,Z2541,Z3616⟩,⟨Z925,(R u100 Z1799 100),(R u56 Z2764 56),Z3830⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1998 101),(R u121 Z3041 121),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3995,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1081 21),(R u112 (R u100 Z2042 100) 112),(R Z3100 u122 122)⟩,⟨⟨(R u79 Z331 79),(R Z4097 u60 60),(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1314 u28 28) u58 58),Z2346,Z3327⟩,⟨(R u16 (R u12 Z576 12) 16),Z1545,(R Z2562 u58 58),Z3637⟩,⟨Z930,Z1811,Z2770,Z3839⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4016,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1131 21),(R u121 Z2102 121),Z3155⟩,⟨⟨(R u1 Z408 1),Z4127,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1365 u28 28) u59 59),(R u112 Z2370 112),Z3433⟩,⟨(R Z719 u80 80),Z1597,Z2606,Z3694⟩,⟨Z967,(R u37 Z1878 37),(R u56 Z2816 56),Z3882⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4037,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u56 Z1189 56),(R Z2168 u122 122),(R Z3209 u122 122)⟩,⟨⟨(R u12 Z474 12),(R Z4156 u60 60),(R u12 Z474 12),(R u12 Z474 12)⟩,Z1424,(R u112 Z2414 112),Z3512⟩,⟨(R (R u79 Z775 79) u80 80),(R u101 (R u65 Z1703 65) 101),Z2646,Z3746⟩,⟨(R Z1010 u28 28),(R u37 Z1911 37),(R u57 Z2923 57),(R Z3911 u8 8)⟩⟩,⟨⟨⟨Z173,Z4059,Z173,Z173⟩,(R u57 Z1251 57),Z2222,Z3259⟩,⟨(R u12 Z520 12),(R u85 Z1490 85),(R u112 (R Z2482 u108 108) 112),Z3570⟩,⟨Z899,Z1758,(R Z2695 u120 120),Z3786⟩,⟨(R u21 Z1050 21),(R u37 Z1969 37),(R u121 Z2944 121),(R Z3954 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4001,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1104 85),(R u100 Z2050 100),Z3105⟩,⟨⟨Z336,Z4101,Z336,Z336⟩,Z1326,(R Z2354 u14 14),Z3337⟩,⟨(R u79 Z647 79),Z1553,Z2579,Z3644⟩,⟨Z936,(R u100 Z1848 100),Z2797,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4021,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1154,Z2117,Z3178⟩,⟨⟨(R u65 Z440 65),Z4132,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1372,Z2374,Z3443⟩,⟨(R Z723 u80 80),(R u32 Z1608 32),(R Z2618 u59 59),Z3710⟩,⟨Z971,(R u101 Z1889 101),Z2850,Z3886⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4043,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u56 (R u32 Z1200 32) 56),Z2185,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z492,Z4160,Z492,Z492⟩,(R (R Z1443 u76 76) u96 96),(R u112 (R u79 Z2418 79) 112),Z3521⟩,⟨(R u21 (R u1 Z842 1) 21),Z1732,(R u56 Z2654 56),Z3756⟩,⟨(R Z1015 u28 28),(R u101 Z1934 101),(R u57 Z2927 57),(R Z3916 u8 8)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4064,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u121 Z1271 121),(R u37 Z2284 37),Z3263⟩,⟨Z532,(R u32 Z1501 32),(R u112 (R (R Z2486 u80 80) u108 108) 112),Z3577⟩,⟨Z904,Z1783,(R u37 (R u21 Z2719 21) 37),Z3792⟩,⟨(R u85 Z1062 85),(R u101 Z1985 101),(R u121 Z3028 121),(R Z3959 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4006,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1108 85),(R u57 Z2067 57),(R u57 Z3117 57)⟩,⟨⟨(R Z349 u69 69),Z4117,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1337 u122 122),(R u112 Z2359 112),Z3352⟩,⟨Z702,(R u32 Z1560 32),(R Z2589 u122 122),Z3661⟩,⟨Z945,(R (R u100 Z1865 100) u108 108),(R Z2802 u120 120),Z3874⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4027,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1159 85),(R (R Z2141 u44 44) u58 58),(R Z3183 u58 58)⟩,⟨⟨(R u65 Z447 65),(R Z4145 u60 60),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1385,Z2394,Z3495⟩,⟨(R u79 Z766 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2630,Z3716⟩,⟨Z981,(R u101 Z1895 101),(R Z2854 u120 120),(R Z3900 u8 8)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4048,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1232 u96 96) u120 120),(R (R Z2194 u44 44) u59 59),(R Z3237 u59 59)⟩,⟨⟨Z504,Z4167,Z504,Z504⟩,(R u21 Z1449 21),Z2425,Z3534⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1750 100),Z2677,Z3774⟩,⟨Z1026,(R u101 Z1939 101),(R u121 Z2936 121),(R Z3943 u14 14)⟩⟩,⟨⟨⟨Z284,Z4084,Z284,Z284⟩,Z1282,(R u101 Z2304 101),(R u112 Z3302 112)⟩,⟨Z554,(R u32 Z1515 32),Z2511,Z3613⟩,⟨Z922,(R u100 Z1796 100),(R u101 (R u85 Z2745 85) 101),Z3827⟩,⟨(R u85 Z1068 85),(R u101 Z1995 101),(R u121 Z3038 121),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4012 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1112 85),(R u57 Z2080 57),(R u121 Z3138 121)⟩,⟨⟨(R Z403 u80 80),Z4122,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1341,(R u112 Z2366 112),Z3403⟩,⟨Z715,(R u79 Z1591 79),Z2594,Z3668⟩,⟨Z957,(R (R u100 Z1869 100) u108 108),(R u56 Z2812 56),Z3878⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4032,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1170 85),Z2152,Z3200⟩,⟨⟨(R u12 Z462 12),Z4149,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1391,(R u112 Z2409 112),Z3505⟩,⟨(R (R u79 Z771 79) u80 80),(R u37 (R u1 Z1677 1) 37),Z2642,Z3722⟩,⟨Z988,(R u37 Z1906 37),(R (R u56 Z2880 56) u64 64),(R Z3905 u8 8)⟩⟩,⟨⟨⟨Z141,Z4054,Z141,Z141⟩,(R u57 Z1239 57),(R Z2218 u108 108),Z3242⟩,⟨(R Z509 u76 76),(R u85 Z1482 85),(R u112 Z2463 112),Z3564⟩,⟨Z894,(R u100 Z1754 100),(R u100 Z2687 100),Z3780⟩,⟨Z1038,Z1958,(R u121 Z2940 121),(R Z3948 u14 14)⟩⟩,⟨⟨⟨Z291,Z4090,Z291,Z291⟩,Z1305,(R u101 Z2320 101),Z3319⟩,⟨Z558,Z1533,Z2548,Z3619⟩,⟨Z926,(R u100 Z1800 100),(R u56 Z2765 56),Z3832⟩,⟨Z1076,(R u101 Z2000 101),Z3083,Z3989⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
